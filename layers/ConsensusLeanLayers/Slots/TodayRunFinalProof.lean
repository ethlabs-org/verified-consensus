module
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
public import ConsensusLeanLayers.Slots.TodayRunFinal
public import ConsensusLeanLayers.Slots.TodayRunQuorum
public import ConsensusLeanLayers.Slots.TodayRunRecoveryLiveProof
public import ConsensusLeanLayers.Combined.TodayFinality
import ConsensusLeanLayers.Check.NodesSign
import ConsensusLeanLayers.Check.QuickFinality
import ConsensusLeanLayers.Check.TodayCallsRun
import ConsensusLeanLayers.Check.TodayCallsStep
import ConsensusLeanLayers.Check.TodayFinalityProof
import ConsensusLeanLayers.Check.TodayRecovery
import ConsensusLeanLayers.Combined.TodayCallsRecoveryProof
import ConsensusLeanLayers.Optimistic.NodesStep
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunCorrect
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunGrows
import ConsensusLeanLayers.Slots.TodayRunHealthyProof
import ConsensusLeanLayers.Slots.TodayRunLedger
import ConsensusLeanLayers.Slots.TodayRunReadSafe
import ConsensusLeanLayers.Slots.TodayRunRecoveryEarly
import ConsensusLeanLayers.Slots.TodayRunRecoveryProof
import ConsensusLeanLayers.Slots.TodayRunShownRead
import ConsensusLeanLayers.Slots.TodayRunSleepyProof
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Lemmas.Shape.Payload
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLeanLayers.Slots.TodayRunCatchUp

public section

/-! # The final ledger of today's engine grows: the proof

Both settings of optimistic confirmation differ only in what a healthy run gives for finality
(`ripe`).

* **The run on paper grows** (`growing`), and it is renewed before the heal point (`renews`).
* **The leaders are there**: one after the renewal, and from the submission on those of a window
  that are in time (`LedTimely.come`). So the block of the first of these is final at every node
  that has the block of a late one (`Today.finalityGrows`, `Optimistic.Setting.finalizes`).
* **Every honest node has that block** a delay later (`gets_block`): the root of the node does not
  speak against it, since the leader built on what all voted for (`After.leads`, `root_leads`).
* **The user reads it** at the root of the node (`mem_final`). -/

namespace Consensus.Layers.TodayCalls

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run P}

/-- **A node gets the block of the only leader** when it votes, early or not, if its root does not
speak against it. -/
theorem gets_block (h : r.Follows) {s : Nat} {p : V} {Q : Proposal V B} (hg : r.outcome.good s)
    (hQ : r.outcome.onlyLeader s p Q) {v : V} (hv : v ∈ r.paper.up s 5)
    (hr : (r.knows v (4 * s + 5)).root ≤ Q.block) : Q ∈ r.paper.received (s + 1) v := by
  by_cases he : v ∈ r.early (s + 1)
  · obtain ⟨i, hi, h1, h2, e, -⟩ := (voting_cases (r := r) v s).resolve_right fun h' => h'.2.2 he
    obtain ⟨-, -, c, -, hgo, e'⟩ := early_ok h hi h1 h2
    obtain ⟨Q', ⟨hQ', -⟩, -⟩ := hgo.goal
    have : Q' ∈ (r.voting v s).offers (s + 1) := by
      rw [e, e']
      exact hQ'
    exact (hQ.2 v hv this : Q' = Q) ▸ this
  · exact hg.proposal (p, Q) (hQ.1 ▸ rfl) v hv he hr

end Consensus.Layers.TodayCalls

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

omit [DecidableEq V] in
/-- The heal point in delays after the first slot that is ready. -/
private theorem in_time {A : HealthyAssumptions S} {cap : Capability}
    {X : (healthyAdvert A).Idx} {gst : Time} {s₀ n : Nat}
    (h : time E (4 * s₀) < readyFrom (healthyAdvert A) rho gst + 4 * E.ΔAC)
    (hn : n ≤ 24 * S.k + 36 * (X.1 : Nat) + 20 * S.δt + 5 * A.signGap + 52) :
    time E (4 * s₀ + n) ≤ healFrom (healthyAdvert A) rho cap X gst := by
  rw [time_add]
  exact heal_after h (by unfold healthyMargin; omega)

omit [DecidableEq V] in
/-- A progress condition of today's advert, with its slots. -/
private theorem led_iff {A : HealthyAssumptions S} {cap : Capability}
    {X : (healthyAdvert A).Idx} {a b : Time} :
    LedOn (shapeLeaders S) (healthyAdvert A) rho cap X a b ↔
      PatternRecurrence rho.point rho.key (fun s => rho.sel (.proposer s))
        (goldilocks S (pubOf E)).skel.grid ((healthyAdvert A).progress cap X)
          (delays rho (healthyAdvert A).params.catchUp) a b := by
  classical
  change (Sys (goldilocks S) V).prog ((shapeLeaders S).progress V) (Obligations.K S A)
    cap X a b ⟨E, rho⟩ ↔ _
  rw [shapeLeaders_progress]
  exact Iff.rfl

omit [DecidableEq V] in
/-- **A pattern of leaders that comes again and again** is one way to be led in time. -/
theorem led_timely {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst : Time}
    (h : LedOn (shapeLeaders S) (healthyAdvert A) rho .final X
      (readyFrom (healthyAdvert A) rho gst) rho.horizon) : LedTimely S rho A X gst := by
  have h := (led_iff.1 h).ledInTime (c := A.finalSlots) (δ := S.δt) (by
    change ProtocolBlocks.TimelyLeaders {j | j ∈ A.leaders.offsets ∧ j + 1 ≠ A.leaders.span} _ _
    rw [A.span_eq]
    exact A.timely)
  change LedInTime _ _ _ _ _ _ A.leaders.span _ _ _ _ _ at h
  rw [A.span_eq] at h
  exact h

omit [DecidableEq V] in
/-- The leaders for the final ledger serve the available one too, until the heal point. -/
theorem LedTimely.available {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst : Time}
    (h : LedTimely S rho A X gst) (hz : healFrom (healthyAdvert A) rho .final X gst +
      delays rho ((healthyAdvert A).params.latency .final X) ≤ rho.horizon) :
    LedOn (shapeLeaders S) (healthyAdvert A) rho .available X (readyFrom (healthyAdvert A) rho gst)
      (healFrom (healthyAdvert A) rho .available X gst) := by
  refine led_iff.2 fun t h0 h1 h2 => LedInTime.single h t h0 (h1.trans ?_) h2
  have e : delays rho ((healthyAdvert A).params.latency .final X) =
      ((X.1 : Nat) : Time) * (4 * E.ΔAC) + (A.span : Time) * (4 * E.ΔAC) + E.ΔAC := by
    change ((4 * ((X.1 : Nat) + A.span) + 1 : Nat) : Time) * E.ΔAC = _
    push_cast
    ring
  have p1 : 0 ≤ ((X.1 : Nat) : Time) * (4 * E.ΔAC) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (by linarith [E.ΔAC_pos])
  change healFrom (healthyAdvert A) rho .final X gst ≤
    min rho.horizon rho.horizon - (A.span : Time) * (4 * E.ΔAC)
  rw [min_self]
  rw [e] at hz
  linarith [E.ΔAC_pos]

omit [DecidableEq V] in
/-- Users are ready before the heal point. -/
theorem ready_heal {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst : Time} :
    max (readyFrom (healthyAdvert A) rho gst) 0 ≤ healFrom (healthyAdvert A) rho .final X gst := by
  have hΔ := E.ΔAC_pos
  have := le_max_right gst 0
  have h1 := Int.mul_le_mul_of_nonneg_right
    (Int.ofNat_le.2 (show 1 ≤ healthyMargin S A X.1 by unfold healthyMargin; omega)) hΔ.le
  rw [ready_eq, heal_eq]
  generalize healthyMargin S A X.1 = m at h1 ⊢
  rw [Nat.cast_one, one_mul] at h1
  exact max_le (by linarith [Int.add_one_le_iff.2 hΔ]) (by linarith [catchUp_ge (rho := rho)])

omit [DecidableEq V] in
/-- **Leaders in time come after every time** at which users are ready, in slots. -/
theorem LedTimely.come {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst : Time}
    (h : LedTimely S rho A X gst) {q : Time} (h0 : max (readyFrom (healthyAdvert A) rho gst) 0 ≤ q)
    (hz : q + (((X.1 : Nat) + A.span : Nat) : Time) * (4 * E.ΔAC) ≤ rho.horizon) :
    ∃ n O, q < time E (4 * (n + 1)) ∧
      time E (4 * (n + 1)) ≤ q + ((X.1 : Nat) : Time) * (4 * E.ΔAC) ∧
        Today.Timely O A.finalSlots S.δt ∧ (∀ j ∈ O, j ≤ A.span) ∧
          ∀ j ∈ O, Led S rho (delays rho (healthyAdvert A).params.catchUp) (n + j) := by
  obtain ⟨u, h1, h2, hT⟩ := h q h0 hz hz
  rw [slotTime_time] at h1 h2
  obtain ⟨n, rfl⟩ : ∃ n, u = n + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    have := (le_max_right _ 0).trans_lt (h0.trans_lt h1)
    simp [time] at this)
  refine ⟨n, _, h1, h2, ⟨hT.first, hT.served⟩, fun j hj => hj.1.1, fun j hj => ?_⟩
  have h3 := hj.2
  rw [slotTime_time, show n + 1 + j = n + j + 1 from Nat.add_right_comm n 1 j] at h3
  exact led_iff_ready.2 h3

/-- **What a healthy run gives for finality**, with either setting: from a slot `a` on that comes in
time, leaders' blocks become final, and a sole leader's block extends the root of every node. -/
private theorem ripe {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst : Time}
    {s₀ : Nat} (hc : Faithful S rho on) (hQ : Counted S rho hn)
    (L : ServiceRun S rho A X gst s₀ (4 * E.ΔAC) rho.horizon) :
    ∃ _ : Ordered S rho hn, ∃ a ≥ s₀, InTime S rho A X gst s₀ a on ∧
      (text S rho hn).Valid (counts S rho hn) ∧
      let r := healthyRun S rho hn A (4 * E.ΔAC) on
      r.Follows ∧ (∀ z, time E z ≤ rho.horizon → Today.Finalizes (outcomeOf on r) r.paper
        (text S rho hn).record r.knows (votes S rho hn A (4 * E.ΔAC) on) s₀ a z) ∧
          ∀ s > a, time E (4 * s + 2) ≤ rho.horizon → ∀ p Q, (p, Q) ∈ r.leaders (s + 1) →
            (∀ v, (r.knows v (4 * s + 5)).root ≤ Q.parent) ∧ ∀ n ≥ a, n < s → ∀ p₁ Q₁,
              r.outcome.onlyLeader n p₁ Q₁ → Q₁.block ≤ Q.parent := by
  have o := ordered (hn := hn) hc
  have hV := textValid (hn := hn) hc
  have hf := engineFollows (hn := hn) hc (c := delays rho (healthyAdvert A).params.catchUp)
    (W := 4 * E.ΔAC) le_rfl (.inl le_rfl)
  have good : ∀ {s}, time E (4 * s + 2) ≤ rho.horizon → (outcomeOf on (healthyRun S rho hn A
      (4 * E.ΔAC) on)).GoodFrom s₀ s := fun hz i h1 h2 =>
    serviceGood hc le_rfl L h1 ((time_le (by omega)).trans hz)
  have hk := (params (E := E) S hn).two_le_k
  have hc2 := (params (E := E) S hn).two_le_c
  cases on with
  | false =>
    obtain ⟨H, a, ha₀, ha, hren⟩ := renews (hn := hn) hc hQ le_rfl L
    have one := binds hc hQ
    have hb := backed hc hQ.faulty (c := delays rho (healthyAdvert A).params.catchUp)
      (W := 4 * E.ΔAC) (η := 0)
    obtain ⟨a', hg', ha', hP⟩ := TodayCalls.renewed_paper hk hc2 hV hf hb
      (members_in (on := false)) one hren
    obtain ⟨runs, ref, -⟩ := TodayCalls.nodesRun V (Name S rho hn) S.k S.c _ (text S rho hn) _ _ _
      hk hc2 hV hf hb
    obtain ⟨rec, -, after⟩ := Today.recovers_after _ _ _ _ _ _ _ s₀ H a' runs
      (members_in (on := false)) one hP
    have hcount := hQ
    refine ⟨o, a, ha₀, ha, hV, hf, fun z hz n₁ n m l O p₁ Q₁ p Q h1 h2 h3 h4 h5 h6 h7 h8 =>
      Today.backedFinalityGrows _ _ _ _ _ _ _ _ _ _ s₀ H a' z runs
        (growing hc hQ le_rfl L hz) hP n₁ n m l O p₁ Q₁
        p Q h1 h2 h3 h4 h5 (ha'.trans h6) h7 (ref.goodFrom h8), fun s hs hz p Q hQ => ?_⟩
    have F := after s ⟨ref.goodFrom fun i h1 h2 => good hz i (by omega) h2, by omega,
      .inr (by omega)⟩
    refine ⟨fun v => F.leads p Q hQ _ (Chain.followed_at runs.chain F.roots (v := v)
      (t := 4 * s + 5) (by omega)), fun n hle hns p₁ Q₁ h₁ => F.leads p Q hQ _ ?_⟩
    -- all vote for the block in the next slot, and in all later ones
    have good : ∀ i, a' ≤ i → i ≤ s → _ := fun i h1 h2 => ref.goodFrom (fun i h1 h2 =>
      good hz i (by omega) h2) i h1 h2
    have F₁ := (after n ⟨fun i h1 h2 => good i h1 (by omega), by omega,
      .inr (by omega)⟩).exact p₁ Q₁ h₁
    rcases (Nat.succ_le_of_lt hns).eq_or_lt with rfl | hlt
    · exact F₁
    have hs1 : ((healthyRun S rho hn A (4 * E.ΔAC) false).paper.outcome _).Settled 1 a' (n + 1) :=
      ⟨fun i h1 h2 => good i h1 (by omega), by omega, .inr (by omega)⟩
    obtain ⟨u, hu⟩ := (growing hc hcount le_rfl L hz).counted (n + 1) (by omega) (by omega)
    have := (rec.safe (n + 1) u _ hs1 ((after (n + 1) hs1).confirms _ F₁ u hu)).1 (s - 1)
      (by omega) ⟨fun i h1 h2 => good i h1 (by omega), by omega, .inr (by omega)⟩
    rwa [Nat.sub_add_cancel (by omega)] at this
  | true =>
    obtain ⟨_, H, a, ha, F⟩ := fresh (hn := hn) hc hQ le_rfl L
    obtain ⟨_, hb⟩ := F.backed
    obtain ⟨T, j, N, hN⟩ := Optimistic.Link.renewed_paper hk hc2 F.valid F.follows F.assumed
      hb F.few F.sole F.renewed
    obtain ⟨runs, -⟩ := Optimistic.quickNodesRun _ _ _ _ _ _ _ _ _ _ hk hc2 F.valid F.follows
      F.assumed hb
    -- the others that reach nobody make no difference
    have ek : (trimmed S rho hn (delays rho (healthyAdvert A).params.catchUp) (4 * E.ΔAC)
        0).knows = (healthyRun S rho hn A (4 * E.ΔAC) true).knows := Optimistic.Link.trim_knows
    have ep : (trimmed S rho hn (delays rho (healthyAdvert A).params.catchUp) (4 * E.ΔAC)
        0).paper = _ := Optimistic.Link.trim_paper
    have only : ∀ {s p Q}, (healthyRun S rho hn A (4 * E.ΔAC) true).paper.OnlyLeader s p Q →
        (trimmed S rho hn (delays rho (healthyAdvert A).params.catchUp) (4 * E.ΔAC)
          0).paper.OnlyLeader s p Q := fun h => by
      rw [ep]
      exact h
    refine ⟨o, a, F.start, ha, hV, hf,
      fun z hz n₁ n m l O p₁ Q₁ p Q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => ?_,
      fun s hs hz p Q hQ => ⟨fun v => ?_, fun n hle hns p₁ Q₁ h₁ => ?_⟩⟩
    · obtain ⟨up, M, hM, fin⟩ := T.finalizes_backed hN runs
        (Optimistic.Link.trim_backedGrowing F.assumed.members (growing hc hQ le_rfl L hz))
          n₁ n m l O p₁ Q₁ p Q h1 h2 h3 h4 h5 h6 h7
            (fun i a b => Optimistic.Link.trim_good (h8 i a b)) (only h9)
              (fun j hj => only (h10 j hj))
      rw [← ek]
      exact ⟨up, M, hM, fun j hj h => ⟨(fin j hj h).1, fun v t h' =>
        (fin j hj h).2 v t (by rw [ep]; exact h')⟩⟩
    · rw [← ek]
      exact T.root_leads hN hs.le (fun i a b => Optimistic.Link.trim_good (good hz i a b))
        (p := p) (by rw [ep]; exact hQ) v (by omega)
    · exact T.leaders_chain hN hle hns (fun i a b => Optimistic.Link.trim_good (good hz i a b))
        (only h₁) (by rw [ep]; exact hQ)

/-- A healthy run that is led until the heal point, in slots. -/
private theorem service_run {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst : Time}
    (h : Dynamic.HealthyService (healthyAdvert A) rho gst)
    (hled : LedOn (shapeLeaders S) (healthyAdvert A) rho .available X
      (readyFrom (healthyAdvert A) rho gst) (healFrom (healthyAdvert A) rho .available X gst))
    (hz : healFrom (healthyAdvert A) rho .final X gst ≤ rho.horizon) :
    ∃ s₀, ServiceRun S rho A X gst s₀ (4 * E.ΔAC) rho.horizon := by
  have h0 : 0 ≤ readyFrom (healthyAdvert A) rho gst := by
    have := le_max_right gst 0
    rw [ready_eq]
    linarith [catchUp_ge (rho := rho), E.ΔAC_pos]
  obtain ⟨s₀, h1, h2⟩ := first_slot (E := E) h0
  exact ⟨s₀, whole h, hled, hz, h1, h2⟩

/-- **Honest leaders are on one chain** from the heal point on. -/
theorem leaders_above {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst : Time}
    (hc : Faithful S rho on) (hQ : Counted S rho hn)
    (h : Dynamic.HealthyService (healthyAdvert A) rho gst)
    (hled : LedOn (shapeLeaders S) (healthyAdvert A) rho .available X
      (readyFrom (healthyAdvert A) rho gst) (healFrom (healthyAdvert A) rho .available X gst))
    (hz : healFrom (healthyAdvert A) rho .final X gst ≤ rho.horizon) {n n' k k' : Nat}
    {P P' : Blk (params (E := E) S hn)} (L : Leads S rho hn (n + 1) k P)
    (L' : Leads S rho hn (n' + 1) k' P')
    (h1 : healFrom (healthyAdvert A) rho .final X gst ≤ time E (4 * (n + 1))) (h2 : n < n')
    (h3 : time E (4 * (n' + 1)) ≤ rho.horizon) :
    ∃ _ : Ordered S rho hn, (⟨P.root⟩ : Name S rho hn) ≤ ⟨P'.root⟩ := by
  obtain ⟨s₀, R⟩ := service_run h hled hz
  obtain ⟨o, a, ha₀, ha, hV, hf, -, roots⟩ := ripe (hn := hn) hc hQ R
  have han : a ≤ n := by
    have h4 : time E (4 * a + 6) ≤ time E (4 * (n + 1)) := ha.2.trans h1
    have := time_lt (h4.trans_lt (time_lt_succ _))
    omega
  obtain ⟨only, hP⟩ := L.only (W := 4 * E.ΔAC) (η := 0) (on := on) hc hV
    ((time_le (by omega)).trans h3)
  obtain ⟨only', hP'⟩ := L'.only (W := 4 * E.ΔAC) (η := 0) (on := on) hc hV h3
  have hmem : (rho.key (runProposer S rho hn (n' + 1)), proposal S rho hn ⟨P'.root⟩) ∈
      (healthyRun S rho hn A (4 * E.ΔAC) on).leaders (n' + 1) := by
    have h1 : (healthyRun S rho hn A (4 * E.ΔAC) on).leaders _ = _ := only'.1
    rw [h1]
    rfl
  have := ((roots n' (by omega) ((time_le (by omega)).trans h3) _ _ hmem).2 n han h2 _ _ only).trans
    (hf.proposes _ _ _ hmem).2.1.2.2.1.le
  rw [(proposal_eq hc hP).2.1, (proposal_eq hc hP').2.1] at this
  exact ⟨o, this⟩

/-- **A window of finality.** The run is healthy, and leaders come until the heal point. After it,
let honest leaders come in time (`Today.Timely`), from slot `n + 1` on, at the distances in `O`.
Their blocks are on one chain, and it gains a height from each of them to every one that comes a
round later. From some leader `M` on, each is three heights above the first. And whoever is honest a
delay after its slot has begun, has its block then, and has finalized the first. -/
theorem window {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst : Time}
    (hc : Faithful S rho on) (hQ : Counted S rho hn)
    (h : Dynamic.HealthyService (healthyAdvert A) rho gst)
    (hled : LedOn (shapeLeaders S) (healthyAdvert A) rho .available X
      (readyFrom (healthyAdvert A) rho gst) (healFrom (healthyAdvert A) rho .available X gst))
    {n l : Nat} {O : Set Nat} (hT : Today.Timely O A.finalSlots S.δt) (hO : ∀ j ∈ O, j ≤ l)
    (h1 : healFrom (healthyAdvert A) rho .final X gst < time E (4 * (n + 1)))
    (hz : time E (4 * (n + l) + 5) ≤ rho.horizon)
    (led : ∀ j ∈ O, Led S rho (delays rho (healthyAdvert A).params.catchUp) (n + j)) :
    ∃ _ : Ordered S rho hn, let r := healthyRun S rho hn A (4 * E.ΔAC) on
      ∃ k : Nat → Nat, ∃ P : Nat → Blk (params (E := E) S hn),
        (∀ j ∈ O, Leads S rho hn (n + j + 1) (k j) (P j) ∧ P j ∈ held S rho hn) ∧
        (∀ i ∈ O, ∀ j ∈ O, i ≤ j → (⟨(P i).root⟩ : Name S rho hn) ≤ ⟨(P j).root⟩) ∧
        (∀ i ∈ O, ∀ j ∈ O, i + A.finalSlots ≤ j → (text S rho hn).record.height ⟨(P i).root⟩ <
          (text S rho hn).record.height ⟨(P j).root⟩) ∧
        ∃ M ∈ O, ∀ j ∈ O, M ≤ j → (text S rho hn).record.height ⟨(P 0).root⟩ + 3 ≤
            (text S rho hn).record.height ⟨(P j).root⟩ ∧
          ∀ v, rho.point.HonestAt v (time E (4 * (n + j) + 5)) →
            (⟨(P j).root⟩ : Name S rho hn) ∈ r.paper.has v (4 * (n + j) + 5) ∧
              ⟨(P 0).root⟩ ≤ (r.knows v (4 * (n + j) + 5)).root := by
  have hΔ := E.ΔAC_pos
  have hX : 1 ≤ (X.1 : Nat) := X.1.pos
  have hmdef : A.finalSlots = (6 + (A.fgDelay : Nat) + A.releaseGap + A.signGap + 3) / 4 := by
    have := A.two_le_fgSlots
    change A.fgSlots + (A.releaseGap + A.signGap + 3) / 4 =
      (6 + (4 * A.fgSlots - 6) + _ + _ + 3) / 4
    omega
  have hfg := A.fgDelay.pos
  have h6 := A.six_le_δt
  have o0 := hT.first
  have within : ∀ j ∈ O, time E (4 * (n + j) + 5) ≤ rho.horizon := fun j hj =>
    (time_le (by have := hO j hj; omega)).trans hz
  set m := A.finalSlots with hm
  set heal := healFrom (healthyAdvert A) rho .final X gst with hheal
  -- the run is renewed before the heal point
  obtain ⟨s₀, L⟩ := service_run h hled (h1.le.trans ((time_le (by omega)).trans hz))
  obtain ⟨o, a, ha₀, ha, hV, hf, fin, roots⟩ := ripe (hn := hn) hc hQ L
  have ha1 : 4 * a ≤ 4 * s₀ + 20 * S.k + 32 * (X.1 : Nat) + 16 * S.δt + 5 * A.signGap + 52 :=
    ha.1.trans (Nat.add_le_add_left (by cases on <;> decide) _)
  have hgst : gst + E.ΔAC ≤ time E (4 * s₀) := by
    have h1 := ready_le L.ready
    have := le_max_left gst 0
    linarith [catchUp_ge (rho := rho)]
  -- a leader after the renewal
  obtain ⟨n₁, p₁, Q₁, b1, b2, b3⟩ : ∃ n₁ p₁ Q₁, a ≤ n₁ ∧ n₁ + 1 ≤ a + (X.1 : Nat) ∧
      (healthyRun S rho hn A (4 * E.ΔAC) on).outcome.onlyLeader n₁ p₁ Q₁ := by
    have e : time E (4 * a) + ((X.1 : Nat) : Time) * (4 * E.ΔAC) =
        time E (4 * (a + (X.1 : Nat))) := by
      unfold time
      push_cast
      ring
    have hle : time E (4 * (a + (X.1 : Nat))) ≤ heal := by
      rw [show 4 * (a + (X.1 : Nat)) = 4 * s₀ + (4 * (a + (X.1 : Nat)) - 4 * s₀) by omega]
      exact in_time L.first (by omega)
    obtain ⟨n₁, b1, b2, b3⟩ := leaders_come (X := (X.1 : Nat)) L.led L.reached (t := time E (4 * a))
      (max_le (L.ready.trans (time_le (by omega))) (time_nonneg _)) (e.trans_le hle)
    rw [e] at b2
    have b1 := time_lt b1
    have b4 := time_lt (b2.trans_lt (time_lt_succ _))
    obtain ⟨p₁, Q₁, q, -⟩ := leads_at (hn := hn) (W := 4 * E.ΔAC) (η := 0) hc hV h.1
      (hgst.trans (time_le (by omega))) ((b2.trans hle).trans L.reached)
      (b3 0 (List.mem_singleton_self 0))
    exact ⟨n₁, p₁, Q₁, by omega, by omega, q⟩
  have hsep : n₁ + S.δt ≤ n := by
    have h2 : time E (4 * s₀ + (4 * (n₁ + S.δt) - 4 * s₀)) ≤ heal := in_time L.first (by omega)
    rw [show 4 * s₀ + (4 * (n₁ + S.δt) - 4 * s₀) = 4 * (n₁ + S.δt) by omega] at h2
    have := time_lt (h2.trans_lt h1)
    omega
  -- the leaders of the window
  have lead : ∀ j ∈ O, ∃ k P, Leads S rho hn (n + j + 1) k P := fun j hj =>
    leads_block (hn := hn) hc ((time_le (by omega)).trans (within j hj)) (led j hj)
  have lead : ∀ j, ∃ k P, j ∈ O → Leads S rho hn (n + j + 1) k P := fun j => by
    by_cases hj : j ∈ O
    · obtain ⟨k, P, h⟩ := lead j hj
      exact ⟨k, P, fun _ => h⟩
    · obtain ⟨k, P, -⟩ := lead 0 o0
      exact ⟨k, P, fun h => absurd h hj⟩
  choose k P lead using lead
  have only : ∀ j ∈ O, _ := fun j hj => (lead j hj).only (W := 4 * E.ΔAC) (η := 0) (on := on) hc hV
    ((time_le (E := E) (by omega)).trans (within j hj))
  have good : ∀ i, s₀ ≤ i → i ≤ n + l →
      (outcomeOf on (healthyRun S rho hn A (4 * E.ΔAC) on)).good i := fun i h1 h2 =>
    serviceGood hc le_rfl L h1 ((time_le (by omega)).trans hz)
  -- the outcome of either setting is about the same leaders and slots
  have honly : ∀ {s p Q}, (healthyRun S rho hn A (4 * E.ΔAC) on).outcome.onlyLeader s p Q →
      (outcomeOf on (healthyRun S rho hn A (4 * E.ΔAC) on)).onlyLeader s p Q := by
    cases on <;> exact fun h => h
  have hgood : ∀ s, (outcomeOf on (healthyRun S rho hn A (4 * E.ΔAC) on)).good s →
      (healthyRun S rho hn A (4 * E.ΔAC) on).outcome.good s := by
    cases on
    exacts [fun _ h => h, fun _ h => h.1]
  have own : ∀ j ∈ O, (proposal S rho hn ⟨(P j).root⟩).block = ⟨(P j).root⟩ := fun j hj =>
    (proposal_eq hc (only j hj).2).2.1
  obtain ⟨up, M, hM, key⟩ := fin (4 * (n + l + 1)) ((time_le (by omega)).trans hz) n₁ n m l O p₁ Q₁
    (fun j => rho.key (runProposer S rho hn (n + j + 1)))
    (fun j => proposal S rho hn ⟨(P j).root⟩) le_rfl hT hO
    (by change 6 + A.signGap + (A.fgDelay + A.releaseGap) ≤ _; omega)
    (by change 7 + A.signGap ≤ _; omega) (by omega) hsep (fun i h1 h2 => good i h1 h2)
    (honly b3) (fun j hj => honly (only j hj).1)
  have hmem : ∀ j ∈ O, (rho.key (runProposer S rho hn (n + j + 1)),
      proposal S rho hn ⟨(P j).root⟩) ∈
      (healthyRun S rho hn A (4 * E.ΔAC) on).leaders (n + j + 1) := fun j hj => by
    have h1 : (healthyRun S rho hn A (4 * E.ΔAC) on).leaders (n + j + 1) = _ := (only j hj).1.1
    rw [h1]
    rfl
  have hroots := fun j hj => roots (n + j) (by omega) ((time_le (by omega)).trans (within j hj)) _ _
    (hmem j hj)
  have above := fun j hj => (hf.proposes _ _ _ (hmem j hj)).2.1.2.2.1.le
  refine ⟨o, k, P, fun j hj => ⟨lead j hj, (only j hj).2⟩, fun i hi j hj hij => ?_,
    fun i hi j hj hij => ?_, M, hM, fun j hj hMj => ⟨?_, fun v hv => ?_⟩⟩
  · rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    have := ((hroots j hj).2 (n + i) (by omega) (by omega) _ _ (only i hi).1).trans (above j hj)
    rwa [own i hi, own j hj] at this
  · have := up i hi j hj hij
    dsimp only at this
    rwa [own i hi, own j hj] at this
  · have := (key j hj hMj).1
    dsimp only at this
    rwa [own 0 o0, own j hj] at this
  -- the block reaches everybody
  have hzj := within j hj
  have hup : v ∈ (healthyRun S rho hn A (4 * E.ΔAC) on).upTo (n + j) 5 :=
    all_up hc L.service (since_ready L.ready (by omega)) hzj hv
  have hin : (⟨(P j).root⟩ : Name S rho hn) ∈ (healthyRun S rho hn A (4 * E.ΔAC) on).paper.has v
      (4 * (n + j) + 5) := by
    have h1 := TodayCalls.gets_block hf (hgood _ (good _ (by omega) (by have := hO j hj; omega)))
      (only j hj).1 (.inl hup) (((hroots j hj).1 v).trans (above j hj))
    obtain ⟨b, ⟨hb, -, hs⟩, e⟩ := h1
    have hb0 : b ≠ ⊥ := by
      rintro rfl
      exact absurd (hV.genesis.2.symm.trans hs) (Nat.succ_ne_zero _).symm
    rw [← own j hj]
    change (proposal S rho hn ⟨(P j).root⟩).block ∈
      ((healthyRun S rho hn A (4 * E.ΔAC) on).at v _).known.chains
    rw [TodayCalls.at_vote, ← e, (hV.proposes b hb0).1]
    exact hb
  have := (key j hj hMj).2 v _ (by dsimp only; rw [own j hj]; exact hin)
  dsimp only at this
  rw [own 0 o0] at this
  exact ⟨hin, this⟩

/-- **What a node has at a vote it has at the end of a time after it**: the blocks, and what is
finalized. -/
theorem read_later [Ordered S rho hn] (hc : Faithful S rho on) {c W : Time}
    (hf : (run S rho hn c W 0 on).Follows) {v : V} {s : Nat} {τ c' : Time}
    (hs : time E (4 * s + 5) ≤ τ) (hv : rho.point.Ready c' v τ) (hc' : 11 * E.ΔAC ≤ c')
    (hz : τ ≤ rho.horizon) :
    let st := ((simTraceAt S rho hn).state (rho.ownKey v)
      (cutMap S rho hn ((Consensus.reads rho).endCut τ))).fg
    (∀ a ∈ (run S rho hn c W 0 on).paper.has v (4 * s + 5), ∃ B ∈ st.tree, B.root = a.root) ∧
      ((run S rho hn c W 0 on).knows v (4 * s + 5)).root ≤ ⟨st.F.root⟩ := by
  have ht0 := (time_nonneg _).trans hs
  obtain ⟨T, hT⟩ := exists_within (E := E) ht0
  have h7 := time_lt (hs.trans_lt hT.2)
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  obtain ⟨i, R⟩ := asks_end (hn := hn) hc c W 0 (by omega) (time_step (E := E) T ▸ hT.1) hT.2 hv
    hc' hz
  have grows := ((TodayCalls.voting_later hf v s).2.1.grows.trans
    (TodayCalls.later_state v (by omega : 4 * s + 5 ≤ T)).1.grows).trans
      (TodayCalls.later_within v T (Nat.zero_le i)).1.grows
  have e : (run S rho hn c W 0 on).at v (4 * s + 5) = _ := TodayCalls.at_vote v s
  constructor
  · intro a ha
    change a ∈ ((run S rho hn c W 0 on).at v _).known.chains at ha
    rw [e] at ha
    exact (R.read.agree.known.chains a).1 (grows.1 ha)
  · rw [← R.read.agree.known.root]
    change ((run S rho hn c W 0 on).at v _).known.root ≤ _
    rw [e]
    exact grows.2

/-- **The final ledger of today's engine grows**, with optimistic confirmation on or off, for any
quorum rule and wherever the leaders' slots are. -/
theorem serviceFinal {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst : Time}
    (hc : Faithful S rho on) (hQ : ∀ hn, Counted S rho hn)
    (h : Dynamic.HealthyService (healthyAdvert A) rho gst) (led : LedTimely S rho A X gst) :
    (reads rho).TxLive (delays rho (healthyAdvert A).params.catchUp) .finalized
      (healFrom (healthyAdvert A) rho .final X gst)
      (delays rho ((healthyAdvert A).params.latency .final X)) := by
  intro x t t' hx ht hz v hv
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have hΔ := E.ΔAC_pos
  have t1 := le_max_left t (healFrom (healthyAdvert A) rho .final X gst)
  have t2 := le_max_right t (healFrom (healthyAdvert A) rho .final X gst)
  change max t (healFrom (healthyAdvert A) rho .final X gst) + E.ΔAC +
    delays rho ((healthyAdvert A).params.latency .final X) ≤ t' at ht
  change t' ≤ rho.horizon at hz
  have e : delays rho ((healthyAdvert A).params.latency .final X) =
      ((X.1 : Nat) : Time) * (4 * E.ΔAC) + (A.span : Time) * (4 * E.ΔAC) + E.ΔAC := by
    change ((4 * ((X.1 : Nat) + A.span) + 1 : Nat) : Time) * E.ΔAC = _
    push_cast
    ring
  have hled := led.available (by linarith)
  -- the leaders of the next window
  obtain ⟨n, O, c1, c2, hT, hO, come⟩ := led.come
    (q := max t (healFrom (healthyAdvert A) rho .final X gst) + E.ΔAC - 1)
    (ready_heal.trans (by linarith [Int.add_one_le_iff.2 hΔ])) (by
      push_cast
      linarith)
  have hend : time E (4 * (n + A.span) + 5) ≤ t' := by
    have e : time E (4 * (n + A.span) + 5) =
        time E (4 * (n + 1)) + (A.span : Time) * (4 * E.ΔAC) + E.ΔAC := by
      unfold time
      push_cast
      ring
    rw [e]
    linarith
  obtain ⟨o, k, P, lead, -, -, M, hM, key⟩ := window (hn := hn) hc (hQ hn) h hled hT hO
    (by linarith [Int.add_one_le_iff.2 hΔ]) (hend.trans hz) come
  have hend : time E (4 * (n + M) + 5) ≤ t' :=
    (time_le (by have := hO M hM; omega)).trans hend
  have key := ((key M hM le_rfl).2 v fun hf => hv.1 (rho.point.faultyAt_mono hend hf)).2
  have hst : gst + E.ΔAC ≤ time E (4 * (n + 0 + 1)) := by
    have h1 : gst ≤ healFrom (healthyAdvert A) rho .final X gst :=
      (le_max_left gst 0).trans (Int.le_add_of_nonneg_right
        (Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le))
    linarith [Int.sub_one_lt_iff.1 (show _ + E.ΔAC - 1 < _ from c1)]
  have q2 := (lead 0 hT.first).1.holds hc (lead 0 hT.first).2 h.1 (t := t)
    (by linarith [Int.sub_one_lt_iff.1 (show _ + E.ΔAC - 1 < _ from c1)]) hst
    (((time_le (E := E) (by omega)).trans hend).trans hz)
  -- the user reads it
  have ht0 := (time_nonneg _).trans hend
  have hfin := key.trans (read_later (hn := hn) hc (engineFollows hc le_rfl (.inl le_rfl)) hend hv
    catch_up hz).2
  have hI : (Consensus.reads rho).endCut t' ≤ rho.events.length := Nat.findGreatest_le _
  obtain ⟨a₁, D, h5, h6⟩ := q2 x hx
  refine mem_final (hn := hn) hc hI (fun hf' => hv.1 (rho.point.faultyAt_mono
    (cutTime_endCut_le S rho ht0) hf')) ⟨a₁, D, ?_, h6⟩
  rw [simTraceAt_state_all S rho hn hc.valid v _ hI]
  exact (show (a₁ : Name S rho hn) ≤ ⟨(P 0).root⟩ from h5).trans hfin

/-- **The final ledger of today's engine grows when leaders come in time**, wherever their slots
are, with optimistic confirmation on or off. -/
theorem engineFinalTimely : EngineFinalTimely S rho on := fun _ _ _ hc h led =>
  serviceFinal hc.toFaithful (fun _ => quorate hc h) (healthy_service h) led

/-- **So it does with the leaders of a pattern.** -/
theorem engineFinalLive : EngineFinalLive S rho on := fun A X gst hc h hled =>
  engineFinalTimely A X gst hc h (led_timely hled)

/-- **All healthy guarantees**, in any situation that gives what they need. -/
theorem healthyRun_of (A : HealthyAssumptions S) (hc : Faithful S rho on) {healthy : Time → Prop}
    (hs : ∀ gst, healthy gst → Dynamic.HealthyService (healthyAdvert A) rho gst ∧
      ∀ hn, Counted S rho hn) :
    HealthyRun (shapeLeaders S) (healthyAdvert A) rho healthy where
  healthyLive := fun cap g hg i gst hh hled => by
    obtain ⟨h1, h2⟩ := hs gst hh
    by_cases hcap : cap = .final
    · subst hcap
      obtain rfl : g = .finalized := (Option.some.inj hg).symm
      exact serviceFinal hc h2 h1 (led_timely hled)
    · rw [one_output hcap hg]
      exact serviceLive hcap hc h2 le_rfl (whole h1) id hled
  healedSafe := fun cap g hcap hg i gst hh hled => by
    obtain ⟨h1, h2⟩ := hs gst hh
    rw [one_output hcap hg]
    exact serviceSafe hcap hc h2 le_rfl (whole h1) id hled

/-- **Every clean run of today's engine has all certified guarantees** of the sleepy, the outage and
the healthy situation, for all ledgers. -/
theorem engineComplete (A : HealthyAssumptions S) (hc : Clean S rho on) :
    EngineComplete S rho A where
  sleepy := (engineCorrect A hc).sleepy
  healthy := healthyRun_of A hc.toFaithful fun _ h => ⟨healthy_service h, fun _ => quorate hc h⟩

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineFinalLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineFinalLive

/-- info: 'Consensus.Layers.Slots.TodayRun.engineFinalTimely' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineFinalTimely

/-- info: 'Consensus.Layers.Slots.TodayRun.engineComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineComplete
end
