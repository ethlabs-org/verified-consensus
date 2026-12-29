module
public import ConsensusLeanLayers.Slots.TodayRunSigns
public import ConsensusLeanLayers.Slots.TodayRunRecovery
import ConsensusLeanLayers.Check.NodesSign
import ConsensusLeanLayers.Check.TodayCallsRun
import ConsensusLeanLayers.Check.TodayCallsSign
import ConsensusLeanLayers.Slots.TodayRunCalls
import ConsensusLeanLayers.Slots.TodayRunCatchUp
import ConsensusLeanLayers.Slots.TodayRunCount
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunHeads
import ConsensusLeanLayers.Slots.TodayRunHealthySlots
import ConsensusLeanLayers.Slots.TodayRunVote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SignedTick
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLeanLayers.Check.TodayFinalityProof
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.SignTick
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.SignCalendar
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # In a healthy run everybody gets a turn to sign

The rules of `Today.Signing` that need a healthy run: who is honest is awake (`all_up`), has a turn
within the gap of today's calendar (`turns`), and signs then for the block that the last fast lock
holds (`highest`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Finality Layers.Today

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {A : HealthyAssumptions S}
  {gst ahead till : Time} {s₀ : Nat} {on : Bool}

omit [DecidableEq V] in
/-- Before readers are ready, nobody has slept for four slots. -/
theorem since_ready (h : readyFrom (healthyAdvert A) rho gst ≤ time E (4 * s₀)) {t : Nat}
    (ht : 4 * s₀ ≤ t + 12) : max gst 0 ≤ time E t := by
  have h1 := ready_le h
  have h2 := time_le (E := E) ht
  have h3 : time E (t + 12) = time E t + 12 * E.ΔAC := by
    unfold time
    push_cast
    ring
  linarith [catchUp_ge (rho := rho)]

/-- **Who is honest is awake** once the network has settled. -/
theorem awake_at (h : Service (healthyAdvert A) rho ahead gst till) {v : V}
    {t : Time} (hv : rho.point.HonestAt v t) (h0 : max gst 0 ≤ t) (h1 : t ≤ till) :
    E.awake v t = true := h.awake v t h0 h1 hv

/-- Nobody restarts after that, until time `till`. -/
theorem restarts_early (hc : Faithful S rho on)
    (h : Service (healthyAdvert A) rho ahead gst till) {v : V} {k : Nat}
    (hr : (simTraceAt S rho hn).RestartAt (rho.ownKey v) k)
    (hz : (simTraceAt S rho hn).time k ≤ till) :
    (simTraceAt S rho hn).time k ≤ max gst 0 := by
  by_contra hlt
  obtain ⟨ℓ, hℓ, -⟩ := id hr
  obtain ⟨hh, -, -⟩ := call_up S rho hn ⟨hc.valid, hc.signed⟩ ⟨_, hℓ⟩
  exact no_restart hc hr (le_max_right _ _) (not_le.1 hlt) fun u h1 h2 =>
    h.awake v u h1 (h2.le.trans hz) fun hf => hh (rho.faultyAt_mono h2.le hf)

/-- So a deadline counts from the time when the network settles, or later. -/
private theorem deadline_le (hc : Faithful S rho on)
    (h : Service (healthyAdvert A) rho ahead gst till) (v : V) (k : Nat) {τ Δ b : Time}
    (h1 : τ ≤ b) (h2 : max gst 0 ≤ b) (hz : (simTraceAt S rho hn).time k ≤ till) :
    (simTraceAt S rho hn).deadline (rho.ownKey v) k τ Δ ≤ b + Δ := by
  classical
  have key : ∀ j ≤ k, ∀ w : Time,
      (simTraceAt S rho hn).lastWake (rho.ownKey v) j = (w : WithBot Time) → w ≤ max gst 0 := by
    intro j hj
    have hz := (simTraceAt_time_mono S rho hn hc.valid hj).trans hz
    induction j with
    | zero =>
      intro w hw
      unfold RunTrace.lastWake at hw
      split_ifs at hw with hr
      · exact WithBot.coe_injective hw ▸ restarts_early hc h hr hz
      · cases hw
    | succ j ih =>
      intro w hw
      unfold RunTrace.lastWake at hw
      split_ifs at hw with hr
      · exact WithBot.coe_injective hw ▸ restarts_early hc h hr hz
      · exact ih (by omega) ((simTraceAt_time_mono S rho hn hc.valid (by omega)).trans hz) w hw
  unfold RunTrace.deadline
  cases hw : (simTraceAt S rho hn).lastWake (rho.ownKey v) k with
  | bot => exact Int.add_le_add_right h1 _
  | coe w => exact Int.add_le_add_right (max_le h1 ((key k le_rfl w hw).trans h2)) _

variable [Ordered S rho hn] {c W η : Time}

/-- **Who is honest is up.** -/
theorem all_up (hc : Faithful S rho on)
    (h : Service (healthyAdvert A) rho ahead gst till)
    {s d : Nat} (h0 : max gst 0 ≤ time E (4 * s)) (h1 : time E (4 * s + d) ≤ till) :
    honestBy rho (4 * s + d) ⊆ (run S rho hn c W η on).upTo s d := fun _ hv =>
  (upTo_eq c W η hc (s := s) (d := d)
    (h1.trans h.within)).ge ⟨hv, fun _ h2 h3 =>
    awake_at h (fun hf => hv (rho.faultyAt_mono h3 hf)) (h0.trans h2) (le_trans h3 h1)⟩

/-- **Everybody has a turn to sign** within today's gap. -/
theorem turns (hc : Faithful S rho on)
    (h : Service (healthyAdvert A) rho ahead gst till)
    {u : V} {t D : Nat} (hu : u ∈ honestBy rho (t + A.signGap)) (h0 : max gst 0 ≤ time E t)
    (hz : time E (t + A.signGap) ≤ till) :
    ∃ t', t ≤ t' ∧ t' ≤ t + A.signGap ∧
      (gadget S rho hn c W η A.signGap D on).turn u t' := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  obtain ⟨τ, h1, h2, ⟨m, rfl⟩, h4⟩ := Obligations.signGapAt_of_assumptions A (pubOf E) hn
    (rho.ownKey u) (time E t) (time_nonneg t)
  have hτ : 0 ≤ (params (E := E) S hn).toParams.Δ * m := (time_nonneg t).trans h1
  have hm : 0 ≤ m := nonneg_of_mul_nonneg_right hτ E.ΔAC_pos
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  have e : (params (E := E) S hn).toParams.Δ * (m : Time) = time E m := mul_comm _ _
  have e2 : time E t + ((A.signGap : Time) + 1) * (params (E := E) S hn).toParams.Δ =
      time E (t + A.signGap + 1) := by
    change _ + _ * E.ΔAC = _
    unfold time
    push_cast
    ring
  rw [e] at h1 h2 h4 hτ
  rw [e2] at h2
  have h5 : m ≤ t + A.signGap := by
    have := time_lt h2
    omega
  have h6 := (time_le (E := E) h5).trans hz
  have h7 : rho.point.HonestAt u (time E m) := fun hf => hu (rho.faultyAt_mono (time_le h5) hf)
  have h8 := awake_at h h7 (h0.trans h1) h6
  have hkey : rho.key (rho.ownKey u) = u := rho.key.apply_symm_apply u
  obtain ⟨j, x, hg⟩ := Healing.Growing.signTickAt_of_calendar_at
    (simTraceAt_goldilocksRun S rho hn hv) (simTraceAt_signCalendar S rho hn _)
    (honest_key S rho h7) hτ ⟨m, e.symm⟩
    ((simTraceAt_awake_bounds S rho hn _ _).2 ⟨by rw [hkey]; exact h8, hτ, h6.trans h.within⟩) h4
  obtain ⟨k, ℓ, h9, h10, h11⟩ := Healing.toFG_call_of_signing_tick hg
  exact ⟨m, by
    by_contra hlt
    exact absurd h1 (not_le.2 ((time_lt_succ m).trans_le (time_le (not_le.1 hlt)))), h5,
    _, ℓ, Compose.projAC_callAt.1 h9, h10, h11⟩

/-- **The fast lock of the last count is still there when a node signs**, with either setting. -/
private theorem still_locked (hV : (text S rho hn).Valid (counts S rho hn))
    (hf : (run S rho hn c W η on).Follows)
    {u : V} {i j t : Nat} (h3 : 4 * j + 6 ≤ t) (h4 : t ≤ 4 * j + 9)
    (hu : u ∈ (run S rho hn c W η on).upTo j 6)
    (hu' : t = 4 * j + 9 → u ∈ (run S rho hn c W η on).upTo (j + 1) 5)
    (hi : (run S rho hn c W η on).OwnFirst u t i) {C : Name S rho hn}
    (hw : (locksOf on (run S rho hn c W η on)).writes u j C)
    (hcr : ∀ t', 4 * j + 6 ≤ t' → t' ≤ t →
      C ∈ (((run S rho hn c W η on).knows u t').limits (text S rho hn).record).cross)
    (hcr' : C ∈ (((run S rho hn c W η on).within u t i).known.limits
      (text S rho hn).record).cross)
    (ho : 4 * j + 8 ≤ t →
      (∀ l ∈ (locksOf on (run S rho hn c W η on)).early u (j + 2), C ∈ l.cross) ∧
      Chain.Tolerated (fun _ A => A.ncard)
      (fun s => ↑((today S rho c W η).committee s)) (j + 1)
        ((run S rho hn c W η on).paper.view Chain.twoProposals u (j + 1)) C) :
    ∃ L, (j, L) ∈ Node.LockState.locks ((run S rho hn c W η on).within u t i).locks ∧
      L.kind = "fast" ∧ C ≤ L.block ∧ j + 2 ≤ L.last := by
  have hk := (params (E := E) S hn).two_le_k
  have hc2 := (params (E := E) S hn).two_le_c
  cases on with
  | false =>
    obtain ⟨L, hL, hC⟩ := hw
    exact TodayCalls.new_lock hf hV hk hc2 h3 h4 hu hu' hi hL hC hcr hcr' fun ht => (ho ht).2
  | true =>
    obtain ⟨L, hL, hC⟩ := hw
    exact Optimistic.Link.new_lock hf hV hk hc2 h3 h4 hu hi hL hC hcr hcr' fun ht =>
      ⟨fun w hw => (ho ht).1 _ ⟨w, hw, rfl⟩, (ho ht).2⟩

/-- **At its turn a node signs for the block of its last fast lock**, or for a higher one. -/
theorem highest (hc : Faithful S rho on) (hV : (text S rho hn).Valid (counts S rho hn))
    (hf : (run S rho hn c W η on).Follows)
    (h : Service (healthyAdvert A) rho ahead gst till)
    (hr : readyFrom (healthyAdvert A) rho gst ≤ time E (4 * s₀)) {G D z : Nat}
    (hz : time E z ≤ till) {u : V} {t : Nat} (hu : u ∈ honestBy rho t)
    (h1 : 4 * s₀ ≤ t) (h2 : t ≤ z) (ht : (gadget S rho hn c W η G D on).turn u t) {j : Nat}
    (h3 : 4 * j + 6 ≤ t) (h4 : t ≤ 4 * j + 9) {C : Name S rho hn}
    (hw : (locksOf on (run S rho hn c W η on)).writes u j C)
    (hcr : ∀ t', 4 * j + 6 ≤ t' → t' ≤ t →
      C ∈ (((run S rho hn c W η on).knows u t').limits (text S rho hn).record).cross)
    (hcr' : C ∈ (((gadget S rho hn c W η G D on).knows u t).limits (text S rho hn).record).cross)
    (ho : 4 * j + 8 ≤ t →
      (∀ l ∈ (locksOf on (run S rho hn c W η on)).early u (j + 2), C ∈ l.cross) ∧
      Chain.Tolerated (fun _ A => A.ncard)
      (fun s => ↑((today S rho c W η).committee s)) (j + 1)
        ((run S rho hn c W η on).paper.view Chain.twoProposals u (j + 1)) C) :
    ∃ X, (gadget S rho hn c W η G D on).source u t = some X ∧ C ≤ X := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hh := (time_le (E := E) h2).trans hz
  obtain ⟨k, ℓ, hk⟩ := ht
  obtain ⟨i, hi, e, hK, hS⟩ := knows_at (c := c) (W := W) (η := η) (G := G) (D := D) hc hk
  rw [e] at hcr' hK
  -- the lock is still there
  obtain ⟨L', m1, m2, m3, m4⟩ := still_locked hV hf h3 h4
    (all_up hc h (since_ready hr (by omega)) ((time_le h3).trans hh)
      (honestBy_mono h3 hu))
    (fun e => all_up hc h (since_ready hr (by omega)) ((time_le (by omega)).trans hh)
      (honestBy_mono (by omega) hu))
    hi hw hcr hcr' ho
  have hroot := hcr'.1.trans m3
  have hlock := (hS.fast j L' hroot (by omega) m2).1 m1
  -- the engine's node at the cut
  have h0 := hrun.time_nonneg k
  have hle := fun q (hq : q < k) => hrun.time_mono hq.le
  have hy := simTraceAt_call_honest S rho hn hc.valid hk.call
  have hs := sees hc h0 hle hy hK
  set Φ := ((simTraceAt S rho hn).state (rho.ownKey u) k).fg.toFrame with hΦ
  obtain ⟨X, hX, eX⟩ := (hs.chains _).1 ⟨(hS.passed _ _ m1).2, hroot⟩
  obtain ⟨Y, hY, eY⟩ := ((limits_same hs).cross C).1 hcr'
  have hYX : Φ.Anc Y X := (hs.le Y hY.1 X hX).1 (by
    rw [show (⟨Y.root⟩ : Name S rho hn) = C from Name.ext eY,
      show (⟨X.root⟩ : Name S rho hn) = L'.block from Name.ext eX]
    exact m3)
  have hYZ := (movesTo_viable hs).highest X hX Y hY.1 hYX (.inr hY)
  have hslot : (par E S hn).slot ((simTraceAt S rho hn).time k) = t / 4 := by
    rw [hk.time]
    exact slot_time S hn t
  have hlive : (⟨(Φ.viableAncestor X).root, j, true, L'.last⟩ : AC.Lock) ∈
      AC.liveLocks (par E S hn) ((simTraceAt S rho hn).state (rho.ownKey u) k).ac.locks Φ
        ((simTraceAt S rho hn).time k) := by
    refine ⟨_, hlock, X, hX, eX, ?_, rfl⟩
    change (par E S hn).slot _ ≤ L'.last
    omega
  have hZ : Φ.viableAncestor X ∈ AC.liveLockBlocks (par E S hn)
      ((simTraceAt S rho hn).state (rho.ownKey u) k).ac.locks Φ
        ((simTraceAt S rho hn).time k) :=
    ⟨AC.mem_of_anc ((movesTo_viable hs).back X hX).1 hX, _, hlive, rfl⟩
  have hZ' : Φ.viableAncestor X ∈ AC.toFGCandidates (par E S hn)
      ((simTraceAt S rho hn).state (rho.ownKey u) k).ac Φ ((simTraceAt S rho hn).time k) :=
    ⟨AC.liveLockBlock_viable hs.ok hs.viable hZ, _, hlive, rfl, rfl, by
      change (par E S hn).slot _ ≤ j + 2
      omega⟩
  have hsub : AC.toFGCandidates (par E S hn)
      ((simTraceAt S rho hn).state (rho.ownKey u) k).ac Φ ((simTraceAt S rho hn).time k) ⊆
        AC.liveLockBlocks (par E S hn) ((simTraceAt S rho hn).state (rho.ownKey u) k).ac.locks Φ
          ((simTraceAt S rho hn).time k) := fun _ ⟨hB, l, h1, h2, _⟩ => ⟨hB.1, l, h1, h2⟩
  obtain ⟨F, hF⟩ := AC.exists_deepest hs.ok (fun _ hB => hB.1.1) ⟨_, hZ'⟩
  have hin := kept_at hc (rho.ownKey u) k t (by
    rw [hk.time]
    exact (time_lt_succ t).trans_le (time_le (by omega)))
  have hZF := AC.anc_deepest hs.ok (fun B hB => hB.1.1)
    (fun B hB B' hB' => hin.live hs _ B (hsub hB) B' (hsub hB')) hF _ hZ'
  -- it is joined
  have hjoin : AC.joined (par E S hn) ((simTraceAt S rho hn).state (rho.ownKey u) k).ac
      ((simTraceAt S rho hn).time k) := by
    have h5 : (par E S hn).ts (s₀ - 1 : Nat) = time E (4 * (s₀ - 1)) := by
      have := ts_time (E := E) S hn (s₀ - 1) 0
      rwa [Nat.cast_zero, zero_mul, add_zero, add_zero] at this
    rw [← Obligations.Growing.projAC_state_at hrun hy]
    refine Healing.Growing.joined_of_restart_le_at (u := s₀ - 1) hrun
      (noCollRun_simTraceAt S rho hn hc.valid hc.digests) hy ?_ (fun r hr'' _ hr' => ?_) rfl
    · have := ts_time (E := E) S hn (s₀ - 1) 4
      rw [hk.time]
      refine this.trans_le (time_le ?_)
      omega
    · rw [h5]
      exact (restarts_early hc h hr' (hr''.trans (hk.time.trans_le hh))).trans
        (since_ready hr (by omega))
  refine ⟨⟨F.root⟩, (source_iff hc).2 ⟨F, k, ⟨ℓ, hk, ?_⟩, rfl⟩, ?_⟩
  · rw [(ac_cut hc hk.call).1]
    change (AC.acToFG (par E S hn) _ Φ _).2 = _
    rw [AC.acToFG_result, ite_eq_right (not_not.2 hjoin)]
    exact AC.fgSource_of_fast hs.ok hF
  · rw [← show (⟨Y.root⟩ : Name S rho hn) = C from Name.ext eY]
    exact (hs.le Y hY.1 F (AC.deepest_mem hF).1.1.1).2 (hYZ.trans hZF)

omit [Ordered S rho hn] in
/-- **Its node proposed this block**, on a parent that it has. -/
theorem own_parent (hc : Faithful S rho on) {p : V} {k : Nat} {B : Blk (params (E := E) S hn)}
    (hB : (simTraceAt S rho hn).AcceptAt (rho.ownKey p) k B)
    (hpos : (simTraceAt S rho hn).pos k ≠ 0) :
    (simTraceAt S rho hn).ProposesAt (rho.ownKey p) k B ∧ ∃ P, B.parent = some P.root ∧
      P ∈ ((simTraceAt S rho hn).state (rho.ownKey p) k).fg.tree := by
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have hnc := noCollRun_simTraceAt S rho hn hc.valid hc.digests
  have hy := simTraceAt_call_honest S rho hn hc.valid hB
  have h0 := hrun.time_nonneg k
  have hX : (simTraceAt S rho hn).ProposesAt (rho.ownKey p) k B := by
    rcases Compose.blockCall_cases (hrun.upTo h0).toLocalRun hy
      ((Trace.upTo_callAt _).2 ⟨le_rfl, hB⟩) with hg | ⟨j, i, f, -, -, hP, d, y, -, hmk, -⟩
    · exact absurd (hg.2.1 0 (List.length_pos_of_ne_nil hg.1)).2.2.2.1 hpos
    · refine ⟨⟨⟨_, hB⟩, hpos⟩, ?_, ?_⟩ <;> rw [hmk]
      · rfl
      · exact hP.2.1
  have hroot := simTrace_genesis_root_ok S rho hn
  have hq : ∀ y, _ := fun y => Compose.requirements_from (params (E := E) S hn) (hrun.vstart y)
  exact ⟨hX, Growing.LocalRun.proposal_parent_held hrun.toLocalRun hnc hroot hq hy hX⟩

/-- **An honest leader's block has all votes** for the height of its parent that were signed as long
before as today's slow messages may take. -/
theorem carried (hc : Faithful S rho on) (hV : (text S rho hn).Valid (counts S rho hn))
    (hf : (run S rho hn c W η on).Follows)
    (h : Service (healthyAdvert A) rho ahead gst till)
    (hr : readyFrom (healthyAdvert A) rho gst ≤ time E (4 * s₀)) {G : Nat} {s : Nat}
    (hz : time E (4 * (s + 1)) ≤ till) {p : V} {Q : Chain.Proposal V (Name S rho hn)}
    (hQ : (p, Q) ∈ (run S rho hn c W η on).leaders (s + 1)) {u : V}
    (hu : u ∈ honestBy rho (4 * (s + 1))) {t : Nat}
    (ht : max t (4 * s₀) + (A.fgDelay + A.releaseGap) ≤ 4 * (s + 1))
    {x : FinalityVote (Name S rho hn)}
    (hx : x ∈ (gadget S rho hn c W η G (A.fgDelay + A.releaseGap) on).sends u t)
    (hh : x.height = (text S rho hn).record.height Q.parent)
    (he : (text S rho hn).record.Enters Q.parent x.block) :
    (u, x) ∈ (gadget S rho hn c W η G (A.fgDelay + A.releaseGap) on).votes Q.block := by
  classical
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hc.valid hc.digests
  obtain ⟨B, k, hBh, rfl, hb, -, hB, hpos, hk⟩ := own_block hc hf hQ
  obtain ⟨-, -, q3⟩ := proposal_eq hc hBh
  rw [hb]
  rw [q3] at hh he
  have hy := simTraceAt_call_honest S rho hn hc.valid hB
  have h0 := hrun.time_nonneg k
  have hle := fun q (hq : q < k) => hrun.time_mono hq.le
  obtain ⟨hX, P, hpar, hP⟩ := own_parent hc hB hpos
  have hroot := simTrace_genesis_root_ok S rho hn
  have hq : ∀ y, _ := fun y => Compose.requirements_from (params (E := E) S hn) (hrun.vstart y)
  rw [hpar, Option.getD_some] at hh he
  -- the vote has reached it
  obtain ⟨i, a, hs, hi, rfl⟩ := hx
  have hxu : ∀ τ ≤ time E (4 * (s + 1)), rho.ownKey u ∈ honestKeysAt S rho τ := by
    intro τ hτ
    rw [mem_honestKeysAt_iff, show rho.key (rho.ownKey u) = u from rho.key.apply_symm_apply u]
    exact fun hf => hu (rho.faultyAt_mono ((min_le_left _ _).trans hτ) hf)
  have hserv := (Obligations.Growing.fgAttServiceAt_iff _ _ _ _ _ _ _ _).1
    (Obligations.Growing.signed_row_service_psync_at S rho hn hv
      (Obligations.releaseGapAt_of_assumptions A (pubOf E) hn)
      (Int.mul_pos (Int.natCast_pos.2 A.fgDelay.pos) E.ΔAC_pos) h.within h.slow)
  have hkz : (simTraceAt S rho hn).time k ≤ till := hk.trans_le hz
  have hrel : max ((simTraceAt S rho hn).time i) gst + (A.releaseGap : Time) * E.ΔAC ≤
      time E (4 * (s + 1)) := by
    have h1 : max ((simTraceAt S rho hn).time i) gst ≤ time E (max t (4 * s₀)) :=
      max_le (hi.trans_le (time_le (le_max_left _ _)))
        ((le_max_left _ _).trans (since_ready hr (by omega)))
    have h2 : time E (max t (4 * s₀)) + (A.releaseGap : Time) * E.ΔAC =
        time E (max t (4 * s₀) + A.releaseGap) := by
      unfold time
      push_cast
      ring
    exact ((Int.add_le_add_right h1 _).trans h2.le).trans (time_le (by omega))
  obtain ⟨q, hqk, hproc, -⟩ := hserv _ i a
    (hxu _ (hi.trans_le (time_le (by omega)))) hs
    (fun _ _ _ _ _ => hxu _ hrel) (rho.ownKey p) k hy
    ⟨_, hB⟩ hkz (fun _ v τ h1 h2 h3 => h.awake v τ h1 (h2.trans hkz) h3) (by
      refine (deadline_le hc h p k (b := time E (max t (4 * s₀))) (max_le ?_ ?_) ?_ hkz).trans ?_
      · rw [hi]
        exact time_le (le_max_left _ _)
      · exact (le_max_left _ _).trans (since_ready hr (by omega))
      · exact since_ready hr (by omega)
      · rw [hk]
        refine le_trans (le_of_eq ?_) (time_le ht)
        unfold time
        push_cast
        ring)
  have hval : rho.key a.val = u := by
    obtain ⟨C, hC⟩ := hs
    have := (FG.Record.createAtt_some (simTraceAt_cutLaw S rho hn hc.valid _ _ _ hC).1).1
    rw [this]
    exact rho.key.apply_symm_apply u
  have done : a ∈ onChain S rho hn ⟨B.root⟩ → (u, voteOf S rho hn a) ∈ votesOn S rho hn ⟨B.root⟩ :=
    fun ha => ⟨a, ha, by rw [hval]⟩
  refine done ?_
  have own : a ∈ B.fgPayload → a ∈ onChain S rho hn ⟨B.root⟩ := fun ha =>
    ⟨_, B, .inl rfl, ⟨hBh, rfl⟩, ha⟩
  by_cases hqk' : q = k
  · subst hqk'
    rcases hproc with hp | ⟨B', hB', ha⟩
    · exact absurd (hB.2.symm.trans hp.2) (by simp)
    · obtain rfl : B = B' := by
        have := hB.2.symm.trans hB'.2
        simpa using this
      exact own ha
  have e := chain_eq hc h0 hle hy hP
  have hT := (entry hc (⟨P.root⟩ : Name S rho hn)).1
  obtain ⟨hBt, hPt, -, -, hplace⟩ :=
    Growing.LocalRun.proposal_rows_placed hrun.toLocalRun hnc hroot hq hy hX hpar hP
  rcases hplace a ⟨q, by omega, hproc⟩ (by rw [← e]; exact hh) (by
    rw [← e]
    exact congrArg Name.root (first_one he.first hT.first (he.2.1.trans hT.2.1.symm)
      (hV.rules.tree _ _ _ he.1 hT.1))) with ha | ⟨Y, hY, hYP, ha⟩
  · exact own ha
  · have hle' : ∀ q < k + 1, (simTraceAt S rho hn).time q ≤ (simTraceAt S rho hn).time k :=
      fun q hq => hrun.time_mono (Nat.lt_succ_iff.1 hq)
    exact ⟨⟨Y.root⟩, Y, (below_iff hc h0 hle' hy hBt).2
      ⟨Y, hY, rfl, hYP.trans (.single ⟨hPt, hBt, hpar⟩)⟩,
      ⟨⟨_, k + 1, _, h0, hle', hy, hY⟩, rfl⟩, ha⟩

end Consensus.Layers.Slots.TodayRun
end
