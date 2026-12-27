module
public import ConsensusLeanTest.Layers.Slots.TodayRunFinal
import ConsensusLeanTest.Layers.Check.NodesSign
import ConsensusLeanTest.Layers.Check.QuickFinality
import ConsensusLeanTest.Layers.Check.TodayCallsRun
import ConsensusLeanTest.Layers.Check.TodayCallsStep
import ConsensusLeanTest.Layers.Check.TodayFinalityProof
import ConsensusLeanTest.Layers.Check.TodayRecovery
import ConsensusLeanTest.Layers.Combined.TodayCallsRecoveryProof
import ConsensusLeanTest.Layers.Slots.TodayRunCorrect
import ConsensusLeanTest.Layers.Slots.TodayRunEngine
import ConsensusLeanTest.Layers.Slots.TodayRunGood
import ConsensusLeanTest.Layers.Slots.TodayRunGrows
import ConsensusLeanTest.Layers.Slots.TodayRunHealthyProof
import ConsensusLeanTest.Layers.Slots.TodayRunLedger
import ConsensusLeanTest.Layers.Slots.TodayRunReadSafe
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryEarly
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryLiveProof
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryProof
import ConsensusLeanTest.Layers.Slots.TodayRunShownRead
import ConsensusLeanTest.Layers.Slots.TodayRunSleepyProof
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Lemmas.Shape.Payload
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The final ledger of today's engine grows: the proof

Both settings of optimistic confirmation differ only in what a healthy run gives for finality
(`ripe`).

* **The run on paper grows** (`growing`), and it is renewed before the heal point (`renews`).
* **The leaders are there**: one after the renewal, and four from the submission on, `finalSlots`
  slots apart (`leads_at`). So the block of the first of the four is final at every node that has
  the block of the last (`Today.finalityGrows`, `Optimistic.Setting.finalizes`).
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

omit [Fintype V] [DecidableEq V] in
private theorem time_add (m n : Nat) : time E (m + n) = time E m + (n : Time) * E.ΔAC := by
  unfold time
  push_cast
  ring

omit [DecidableEq V] in
/-- The heal point in delays after the first slot that is ready. -/
private theorem in_time {A : ContractAssumptions S} {cap : Capability}
    {X : (goldilocksAdvert A).Idx} {gst : Time} {s₀ n : Nat}
    (h : time E (4 * s₀) < readyFrom (goldilocksAdvert A) rho gst + 4 * E.ΔAC)
    (hn : n ≤ 32 * S.k + 44 * (X.1 : Nat) + 28 * S.δt + 5 * A.signGap + 52) :
    time E (4 * s₀ + n) ≤ healFrom (goldilocksAdvert A) rho cap X gst := by
  have hΔ := E.ΔAC_pos
  have h1 : time E (4 * s₀) < max gst 0 + ((19 : Nat) : Time) * E.ΔAC + 1 + 4 * E.ΔAC := h
  have h2 : healFrom (goldilocksAdvert A) rho cap X gst = max gst 0 + ((19 + (16 * (2 * S.k +
      (X.1 : Nat)) + 8 * S.k + 28 * S.δt + 28 * (X.1 : Nat) + 56 + 5 * A.signGap) : Nat) : Time) *
        E.ΔAC := rfl
  have h3 : ((23 + n : Nat) : Time) * E.ΔAC ≤ ((19 + (16 * (2 * S.k + (X.1 : Nat)) + 8 * S.k +
      28 * S.δt + 28 * (X.1 : Nat) + 56 + 5 * A.signGap) : Nat) : Time) * E.ΔAC :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (by omega)) hΔ.le
  rw [h2, time_add]
  refine le_trans ?_ (Int.add_le_add_left h3 _)
  push_cast at h1 ⊢
  linarith [Int.lt_add_one_iff.1 (show time E (4 * s₀) < max gst 0 + 23 * E.ΔAC + 1 by linarith)]

omit [DecidableEq V] in
/-- A progress condition of today's advert, with its slots. -/
private theorem led_iff {A : ContractAssumptions S} {cap : Capability}
    {X : (goldilocksAdvert A).Idx} {a b : Time} :
    LedOn (shapeLeaders S) (goldilocksAdvert A) rho cap X a b ↔
      PatternRecurrence rho.point rho.key (fun s => rho.sel (.proposer s))
        (goldilocks S (pubOf E)).skel.grid ((goldilocksAdvert A).progress cap X)
          (delays rho (goldilocksAdvert A).params.catchUp) a b := by
  classical
  change (Sys (goldilocks S) V).prog ((shapeLeaders S).progress V) (Obligations.K S A)
    cap X a b ⟨E, rho⟩ ↔ _
  rw [shapeLeaders_progress]
  exact Iff.rfl

omit [DecidableEq V] in
/-- The leaders for the final ledger serve the available one too. -/
private theorem led_available {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx}
    {a b z : Time} (h : LedOn (shapeLeaders S) (goldilocksAdvert A) rho .final X a z)
    (hb : b + ((3 * A.finalSlots : Nat) : Time) * (4 * E.ΔAC) ≤ z) (hz : z ≤ rho.horizon) :
    LedOn (shapeLeaders S) (goldilocksAdvert A) rho .available X a b := by
  refine led_iff.2 fun t h0 h1 _ => ?_
  have h1 : t + ((X.1 : Nat) : Time) * (4 * E.ΔAC) ≤ b := h1
  have h2 : t + (((X.1 : Nat) + 3 * A.finalSlots : Nat) : Time) * (4 * E.ΔAC) ≤ z := by
    push_cast at hb ⊢
    linarith
  have e : ((goldilocksAdvert A).progress .final X).len = (X.1 : Nat) + 3 * A.finalSlots := by
    change (X.1 : Nat) + max 0 (max A.finalSlots (max (2 * A.finalSlots)
      (max (3 * A.finalSlots) 0))) = _
    omega
  rw [← e] at h2
  obtain ⟨u, h3, h4, h5⟩ := led_iff.1 h t h0 h2 (h2.trans hz)
  refine ⟨u, h3, h4, fun j hj => ?_⟩
  obtain rfl := List.mem_singleton.1 hj
  exact h5 0 (.head _)

/-- **What a healthy run gives for finality**, with either setting: from a slot `a` on that comes in
time, leaders' blocks become final, and a sole leader's block extends the root of every node. -/
private theorem ripe {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx} {gst : Time}
    {s₀ : Nat} (hc : Clean S rho on) (L : LedRun S rho A X gst s₀) :
    ∃ _ : Ordered S rho hn, ∃ a ≥ s₀, InTime S rho A X gst s₀ a on ∧ (text S rho hn).Valid ∧
      let r := healthyRun S rho hn A (4 * E.ΔAC) on
      r.Follows ∧ (∀ z, time E z ≤ rho.horizon → Today.Finalizes (outcomeOf on r) r.paper r.knows
        (votes S rho hn A (4 * E.ΔAC) on) s₀ a z) ∧
          ∀ s > a, time E (4 * s + 2) ≤ rho.horizon → ∀ p Q, (p, Q) ∈ r.leaders (s + 1) →
            ∀ v, (r.knows v (4 * s + 5)).root ≤ Q.parent := by
  obtain ⟨o, hV, hf, -⟩ := engineRuns (S := S) (rho := rho) (hn := hn)
    (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC) 0 hc le_rfl (.inl le_rfl)
  have good : ∀ {s}, time E (4 * s + 2) ≤ rho.horizon → (outcomeOf on (healthyRun S rho hn A
      (4 * E.ΔAC) on)).GoodFrom s₀ s := fun hz i h1 h2 =>
    healthyGood A X gst _ s₀ hc le_rfl L i h1 ((time_le (by omega)).trans hz)
  have hk := (params (E := E) S hn).two_le_k
  have hc2 := (params (E := E) S hn).two_le_c
  cases on with
  | false =>
    obtain ⟨H, a, ha₀, ha, hren⟩ := renews (hn := hn) hc le_rfl L
    obtain ⟨few, half⟩ := fewOffend (hn := hn) A gst (4 * E.ΔAC) hc L.healthy
    obtain ⟨a', hg', ha', hP⟩ := TodayCalls.renewed_paper hk hc2 hV hf half
      (members_in (on := false)) few hren
    obtain ⟨runs, ref, -⟩ := TodayCalls.nodesRun V (Name S rho hn) S.k S.c _ (text S rho hn) _
      hk hc2 hV hf half
    obtain ⟨-, -, after⟩ := Today.recovers_after _ _ _ _ _ _ _ s₀ H a' runs
      (members_in (on := false)) few hP
    refine ⟨o, a, ha₀, ha, hV, hf, fun z hz n₁ n m p₁ Q₁ p Q h1 h2 h3 h4 h5 h6 h7 =>
      Today.finalityGrows _ _ _ _ _ _ _ _ s₀ H a' z runs (growing hc le_rfl L hz) hP n₁ n m p₁ Q₁
        p Q h1 h2 h3 h4 (ha'.trans h5) h6 (ref.goodFrom h7), fun s hs hz p Q hQ v => ?_⟩
    have F := after s ⟨ref.goodFrom fun i h1 h2 => good hz i (by omega) h2, by omega,
      .inr (by omega)⟩
    exact F.leads p Q hQ _ (Chain.followed_at runs.chain F.roots (v := v) (t := 4 * s + 5)
      (by omega))
  | true =>
    obtain ⟨_, H, a, ha, F⟩ := fresh (hn := hn) hc le_rfl L
    obtain ⟨T, j, N, hN⟩ := Optimistic.Link.renewed_paper hk hc2 F.valid F.follows F.assumed
      F.honest F.few F.offend F.renewed
    -- the others that reach nobody make no difference
    have ek : (trimmed S rho hn (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC)
        0).knows = (healthyRun S rho hn A (4 * E.ΔAC) true).knows := Optimistic.Link.trim_knows
    have ep : (trimmed S rho hn (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC)
        0).paper = _ := Optimistic.Link.trim_paper
    have only : ∀ {s p Q}, (healthyRun S rho hn A (4 * E.ΔAC) true).paper.OnlyLeader s p Q →
        (trimmed S rho hn (delays rho (goldilocksAdvert A).params.catchUp) (4 * E.ΔAC)
          0).paper.OnlyLeader s p Q := fun h => by
      rw [ep]
      exact h
    refine ⟨o, a, F.start, ha, hV, hf, fun z hz n₁ n m p₁ Q₁ p Q h1 h2 h3 h4 h5 h6 h7 h8 h9 v t h =>
      ?_, fun s hs hz p Q hQ v => ?_⟩
    · rw [← ek]
      exact T.finalizes hN (Optimistic.Link.trim_growing F.assumed.members (growing hc le_rfl L hz))
        n₁ n m p₁ Q₁ p Q h1 h2 h3 h4 h5 h6 (fun i a b => Optimistic.Link.trim_good (h7 i a b))
          (only h8) (fun i => only (h9 i)) v t (by rw [ep]; exact h)
    · rw [← ek]
      exact T.root_leads hN hs.le (fun i a b => Optimistic.Link.trim_good (good hz i a b))
        (p := p) (by rw [ep]; exact hQ) v (by omega)

/-- **The final ledger of today's engine grows**, with optimistic confirmation on or off. -/
theorem engineFinalLive : EngineFinalLive S rho on := by
  intro A X gst hc h hled x t t' hx ht hz v hv
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have hΔ := E.ΔAC_pos
  have hX : 1 ≤ (X.1 : Nat) := X.1.pos
  have hmdef : A.finalSlots = (6 + (A.fgDelay : Nat) + A.releaseGap + A.signGap + 3) / 4 := by
    have := A.two_le_fgSlots
    change A.fgSlots + (A.releaseGap + A.signGap + 3) / 4 =
      (6 + (4 * A.fgSlots - 6) + _ + _ + 3) / 4
    omega
  have hfg := A.fgDelay.pos
  have hmt : 3 * A.finalSlots ≤ S.δt := A.finalSlots_eq ▸ A.timeout_releaseFinalSlots
  set m := A.finalSlots with hm
  set heal := healFrom (goldilocksAdvert A) rho .final X gst with hheal
  change max t heal + E.ΔAC + ((4 * ((X.1 : Nat) + 3 * m) + 4 : Nat) : Time) * E.ΔAC ≤ t' at ht
  change t' ≤ rho.horizon at hz
  have t1 := le_max_left t heal
  have t2 := le_max_right t heal
  have e1 : ((4 * ((X.1 : Nat) + 3 * m) + 4 : Nat) : Time) * E.ΔAC =
      ((X.1 : Nat) : Time) * (4 * E.ΔAC) + ((3 * m : Nat) : Time) * (4 * E.ΔAC) + 4 * E.ΔAC := by
    push_cast
    ring
  have p1 : 0 ≤ ((X.1 : Nat) : Time) * (4 * E.ΔAC) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (by linarith)
  have p2 : 0 ≤ ((3 * m : Nat) : Time) * (4 * E.ΔAC) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (by linarith)
  rw [e1] at ht
  -- the run is renewed before the heal point
  obtain ⟨s₀, L⟩ : ∃ s₀, LedRun S rho A X gst s₀ := by
    have h0 : 0 ≤ readyFrom (goldilocksAdvert A) rho gst := by
      have h1 : readyFrom (goldilocksAdvert A) rho gst =
        max gst 0 + ((19 : Nat) : Time) * E.ΔAC + 1 := rfl
      have := le_max_right gst 0
      rw [h1]
      push_cast
      linarith
    obtain ⟨s₀, h1, h2⟩ := first_slot (E := E) h0
    exact ⟨s₀, h, led_available (b := heal) hled (by linarith) le_rfl, by
      change heal ≤ _
      linarith, h1, h2⟩
  obtain ⟨o, a, ha₀, ha, hV, hf, fin, roots⟩ := ripe (hn := hn) hc L
  have ha1 : 4 * a ≤ 4 * s₀ + 32 * S.k + 40 * (X.1 : Nat) + 24 * S.δt + 5 * A.signGap + 52 :=
    ha.1.trans (Nat.add_le_add_left (by cases on <;> decide) _)
  have hgst : gst + E.ΔAC ≤ time E (4 * s₀) := by
    have h1 : max gst 0 + ((19 : Nat) : Time) * E.ΔAC + 1 ≤ time E (4 * s₀) := L.ready
    have := le_max_left gst 0
    push_cast at h1
    linarith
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
  -- the four leaders
  have e2 : ((goldilocksAdvert A).progress .final X).len = (X.1 : Nat) + 3 * m := by
    change (X.1 : Nat) + max 0 (max m (max (2 * m) (max (3 * m) 0))) = _
    omega
  have hs₀ : time E (4 * s₀) ≤ heal := in_time (n := 0) L.first (Nat.zero_le _)
  have h0 := (time_nonneg (E := E) (4 * s₀)).trans hs₀
  have hΔ1 : 1 ≤ E.ΔAC := hΔ
  obtain ⟨n, c1, c2, c3⟩ := leaders_come (X := (X.1 : Nat)) hled le_rfl
    (t := max t heal + E.ΔAC - 1)
    (max_le (by linarith [L.ready]) (by linarith)) (by
      rw [e2]
      push_cast at p2 ht ⊢
      linarith)
  have c1 : max t heal + E.ΔAC ≤ time E (4 * (n + 1)) := Int.sub_one_lt_iff.1 c1
  have hsep : n₁ + S.δt ≤ n := by
    have h1 : time E (4 * s₀ + (4 * (n₁ + S.δt) - 4 * s₀)) ≤ heal := in_time L.first (by omega)
    rw [show 4 * s₀ + (4 * (n₁ + S.δt) - 4 * s₀) = 4 * (n₁ + S.δt) by omega] at h1
    have := time_lt (h1.trans_lt ((by linarith : heal < time E (4 * (n + 1)))))
    omega
  have hend : time E (4 * (n + 3 * m) + 6) ≤ t' - 2 * E.ΔAC := by
    have e : time E (4 * (n + 3 * m) + 6) =
        time E (4 * (n + 1)) + ((3 * m : Nat) : Time) * (4 * E.ΔAC) + 2 * E.ΔAC := by
      unfold time
      push_cast
      ring
    rw [e]
    linarith
  have lead : ∀ j ≤ 3 * m, j ∈ [0, m, 2 * m, 3 * m] → ∃ p Q,
      (healthyRun S rho hn A (4 * E.ΔAC) on).outcome.onlyLeader (n + j) p Q ∧
        ∀ x, rho.point.SubmittedToSome x t → HoldsTx S rho hn Q.block x := by
    intro j hj hjm
    have hle : time E (4 * (n + 1)) ≤ time E (4 * (n + j + 1)) := time_le (by omega)
    obtain ⟨p, Q, q1, -, q2⟩ := leads_at (hn := hn) (W := 4 * E.ΔAC) (η := 0) hc hV h.1
      (hgst.trans (time_le (by omega))) (((time_le (E := E) (by omega)).trans hend).trans
        (by linarith)) (c3 j hjm)
    exact ⟨p, Q, q1, fun x => q2 x t (by linarith)⟩
  have good : ∀ i, s₀ ≤ i → i ≤ n + 3 * m →
      (outcomeOf on (healthyRun S rho hn A (4 * E.ΔAC) on)).good i := fun i h1 h2 =>
    healthyGood A X gst _ s₀ hc le_rfl L i h1
      ((time_le (by omega)).trans (hend.trans (by linarith)))
  have hfour : ∀ i : Fin 4, ∃ p Q,
      (healthyRun S rho hn A (4 * E.ΔAC) on).outcome.onlyLeader (n + i * m) p Q ∧
        ∀ x, rho.point.SubmittedToSome x t → HoldsTx S rho hn Q.block x := by
    rintro ⟨i, hi⟩
    refine lead _ (Nat.mul_le_mul_right m (Nat.le_of_lt_succ hi)) ?_
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals simp
  choose p Q q1 q2 using hfour
  -- the outcome of either setting is about the same leaders and slots
  have honly : ∀ {s p Q}, (healthyRun S rho hn A (4 * E.ΔAC) on).outcome.onlyLeader s p Q →
      (outcomeOf on (healthyRun S rho hn A (4 * E.ΔAC) on)).onlyLeader s p Q := by
    cases on <;> exact fun h => h
  have hgood : ∀ s, (outcomeOf on (healthyRun S rho hn A (4 * E.ΔAC) on)).good s →
      (healthyRun S rho hn A (4 * E.ΔAC) on).outcome.good s := by
    cases on
    exacts [fun _ h => h, fun _ h => h.1]
  -- the last block reaches the user
  have hq3 : (healthyRun S rho hn A (4 * E.ΔAC) on).outcome.onlyLeader (n + 3 * m) (p 3)
      (Q 3) := q1 3
  have hzend : time E (4 * (n + 3 * m) + 6) ≤ rho.horizon := hend.trans (by linarith)
  have hup : v ∈ (healthyRun S rho hn A (4 * E.ΔAC) on).upTo (n + 3 * m) 5 :=
    (upTo_eq _ _ _ hc (s := n + 3 * m) (d := 5) ((time_le (by omega)).trans hzend)).ge (by
      have h1 : time E (4 * (n + 3 * m) + 5) ≤ t' :=
        ((time_le (by omega)).trans hend).trans (by linarith)
      have h2 : max gst 0 ≤ time E (4 * (n + 3 * m)) := since_ready L.ready (by omega)
      have hh : ∀ τ ≤ t', rho.point.HonestAt v τ := fun τ hτ hf =>
        hv.1 (rho.point.faultyAt_mono hτ hf)
      exact ⟨hh _ h1, fun τ h3 h4 => h.2.1.2 v τ (h2.trans h3) ((le_trans h4 h1).trans hz)
        (hh _ (le_trans h4 h1))⟩)
  have hmem : (p 3, Q 3) ∈ (healthyRun S rho hn A (4 * E.ΔAC) on).leaders (n + 3 * m + 1) := by
    have h1 : (healthyRun S rho hn A (4 * E.ΔAC) on).leaders _ = _ := hq3.1
    rw [h1]
    rfl
  have hlast := (hf.proposes _ _ _ hmem).2.1
  have hin : (Q 3).block ∈ (healthyRun S rho hn A (4 * E.ΔAC) on).paper.has v
      (4 * (n + 3 * m) + 5) := by
    have h1 := TodayCalls.gets_block hf (hgood _ (good _ (by omega) le_rfl)) hq3 (.inl hup)
      ((roots _ (by omega) ((time_le (by omega)).trans hzend) _ _ hmem v).trans hlast.2.2.1.le)
    obtain ⟨b, ⟨hb, -, hs⟩, e⟩ := h1
    have hb0 : b ≠ ⊥ := by
      rintro rfl
      exact absurd (hV.genesis.2.symm.trans hs) (Nat.succ_ne_zero _).symm
    change (Q 3).block ∈ ((healthyRun S rho hn A (4 * E.ΔAC) on).at v _).known.chains
    rw [TodayCalls.at_vote, ← e, (hV.proposes b hb0).1]
    exact hb
  have key := fin (4 * (n + 3 * m + 1)) ((time_le (by omega)).trans hzend) n₁ n m p₁ Q₁ p Q le_rfl
    hmt (by change 6 + A.signGap + (A.fgDelay + A.releaseGap) ≤ _; omega)
    (by change 7 + A.signGap ≤ _; omega) (by omega) hsep (fun i h1 h2 => good i h1 h2)
    (honly b3) (fun i => honly (q1 i)) v (4 * (n + 3 * m) + 5) hin
  -- the user reads it
  have hlow : time E (4 * (n + 3 * m) + 6) ≤ t' := hend.trans (by linarith)
  have ht0 := (time_nonneg _).trans hlow
  obtain ⟨T, hT⟩ := exists_within (E := E) ht0
  have h7 := time_lt (hlow.trans_lt hT.2)
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  obtain ⟨i, R⟩ := asks_end (hn := hn) hc (delays rho (goldilocksAdvert A).params.catchUp)
    (4 * E.ΔAC) 0 (by omega) (time_step (E := E) T ▸ hT.1) hT.2 hv catch_up hz
  have hfin : (Q 0).block ≤ ((healthyRun S rho hn A (4 * E.ΔAC) on).within v T i).known.root := by
    refine key.trans ((TodayCalls.at_later hf v (Nat.le_succ (4 * (n + 3 * m) + 5))).2.2.trans ?_)
    rw [TodayCalls.at_id (by omega)]
    exact ((TodayCalls.later_state v (by omega)).1.grows.2).trans
      (TodayCalls.later_within v T (Nat.zero_le i)).1.grows.2
  rw [R.read.agree.known.root] at hfin
  have hI : (Consensus.reads rho).endCut t' ≤ rho.events.length := Nat.findGreatest_le _
  obtain ⟨a₁, D, h5, h6⟩ := q2 0 x hx
  refine mem_final (hn := hn) hc hI (fun hf' => hv.1 (rho.point.faultyAt_mono
    (cutTime_endCut_le S rho ht0) hf')) ⟨a₁, D, ?_, h6⟩
  rw [simTraceAt_state_all S rho hn hc.valid v _ hI]
  exact (show (a₁ : Name S rho hn) ≤ (Q 0).block from h5).trans hfin

/-- **Every clean run of today's engine has all certified guarantees** of the sleepy, the outage and
the healthy situation, for all ledgers, with our latency. -/
theorem engineComplete (A : ContractAssumptions S) (hc : Clean S rho on) :
    EngineComplete S rho A where
  sleepy := (engineCorrect A hc).sleepy
  healthy :=
    { healthyLive := fun cap g hg i gst hh hled => by
        by_cases hcap : cap = .final
        · subst hcap
          obtain rfl : g = .finalized := (Option.some.inj hg).symm
          exact engineFinalLive A i gst hc hh hled
        · exact (engineCorrect A hc).healthyLive cap g hcap hg i gst hh hled
      healedSafe := (engineCorrect A hc).healedSafe }

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineFinalLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineFinalLive

/-- info: 'Consensus.Layers.Slots.TodayRun.engineComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineComplete
end
