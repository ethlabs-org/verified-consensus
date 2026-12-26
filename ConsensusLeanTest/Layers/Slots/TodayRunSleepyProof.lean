module
public import ConsensusLeanTest.Layers.Slots.TodayRunHealthyProof
public import ConsensusLeanTest.Layers.Slots.TodayRunSleepy
import ConsensusLeanTest.Layers.Check.All
import ConsensusLeanTest.Layers.Check.TodayCallsOutage
import ConsensusLeanTest.Layers.Check.TodayCallsStart
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLeanTest.Layers.Slots.TodayBlocks
import ConsensusLeanTest.Layers.Slots.TodayProof
import ConsensusLeanTest.Layers.Slots.TodayRunEngine
import ConsensusLeanTest.Layers.Slots.TodayRunGood
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryProof
import ConsensusLeanTest.Layers.Slots.TodayRunVote
import ConsensusLeanTest.Layers.Slots.TodayVoting
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The sleepy guarantees of today's available output, and all of them: the proof

* **From a good start** (`Based.shown`, `sleepy_sure`), whoever asks in slot `j` is shown something
  that everybody votes for in this slot, if the slots before it were good. So a sleepy run is `Sure`
  from slot 0 on, and `TodayRunReadSafe` makes this `ReadySafe` and `TxLive`.
* **Through an outage** (`enginePersists`), what a user is shown at time `T` everybody voted for in
  a slot `j₀` at least `k + 1` slots before the last slot `m` whose votes arrived. So it survives
  (`TodayCalls.outage_reads`), and from the count of the first good slot `e` on every user sees it.

What is used of today's conditions on all validators is only that more than a third are honest at
the end of the run (`more_honest`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-! ## A run from a good start -/

/-- A run of today's engine is one that this is about. -/
theorem based {c W η : Time} (hc : Clean S rho) (hW : 4 * E.ΔAC ≤ W)
    (hη : η ≤ 0 ∨ 2 * E.ΔAC ≤ η) : ∃ _ : Ordered S rho hn, Based S rho hn c W η :=
  let ⟨o, hV, hf, _⟩ := engineRuns (S := S) (rho := rho) (hn := hn) c W η hc hW hη
  ⟨o, hc, hV, hf⟩

section Start

variable [Ordered S rho hn] {c W η : Time} (H : Based S rho hn c W η)
  (hq : 3 * (run S rho hn c W η).honestᶜ.ncard < 2 * Nat.card V)
include H hq

/-- **Whoever asks in slot `j` is shown something that everybody votes for**, if all slots before it
were good. -/
theorem Based.shown {v : V} {τ : Time} {t j k i : Nat} (R : Asks S rho hn c W η v τ t j k i)
    (gd : ∀ i < j, (run S rho hn c W η).outcome.good i) :
    (run S rho hn c W η).outcome.AllVoteFor j (tip S rho hn v k τ) := by
  have hk := (params (E := E) S hn).two_le_k
  have hC := (params (E := E) S hn).two_le_c
  refine R.followed H ((TodayCalls.start_reads hk hC H.valid H.follows hq gd).1 v t
    R.reader.slot.2 i) fun s hs C hc _ _ => ?_
  have safe := (todayCalls_ok _ _ _ hk hC H.valid H.follows hq).1
  have := (safe s v C ⟨fun i _ h => gd i (by omega), Nat.zero_le _, .inl rfl⟩ hc).1 (j - 1)
    (by omega) ⟨fun i _ h => gd i (by omega), Nat.zero_le _, .inl rfl⟩
  rwa [Nat.sub_add_cancel (by omega)] at this

/-- **A run whose slots are all good is sure** of what everybody votes for, from its start. -/
theorem Based.sure
    (good : ∀ s, time E (4 * s + 6) ≤ rho.horizon → (run S rho hn c W η).outcome.good s)
    (onTime : ∀ s, time E (4 * s + 2) ≤ rho.horizon → (run S rho hn c W η).outcome.onTime s) :
    Sure S rho hn c W η 0 0 ∧ Followed S rho hn c W η 0 := by
  have hk := (params (E := E) S hn).two_le_k
  have hC := (params (E := E) S hn).two_le_c
  have start {j} := TodayCalls.start_reads hk hC H.valid H.follows hq (j := j)
  obtain ⟨safe, live, -⟩ := todayCalls_ok _ _ _ hk hC H.valid H.follows hq
  have gd {v τ t j k i} (R : Asks S rho hn c W η v τ t j k i) :
      ∀ i < j, (run S rho hn c W η).outcome.good i := fun i hi => good i (((time_le (by
        have := R.reader.slot
        omega)).trans R.low).trans R.reached)
  have settled {v τ t j k i} (R : Asks S rho hn c W η v τ t j k i) {s : Nat} (hs : s < j) :
      (run S rho hn c W η).outcome.Settled S.k 0 s :=
    ⟨fun i _ h => gd R i (by omega), Nat.zero_le _, .inl rfl⟩
  refine ⟨{ H with
    near := ⟨le_rfl, Nat.zero_le _⟩
    onTime := fun j _ => onTime j
    roots := fun R _ => (start (gd R)).1 _ _ R.reader.slot.2 _
    fits := fun R _ C hC' => (((start (gd R)).2 C hC').1 (onTime _
      (((time_le R.reader.slot.1).trans R.low).trans R.reached))).fits _ _ _ R.reader
    counts := fun {v τ t j k i} R s _ hs C hC' => ?_
    votes := fun {v τ t j k i} R u s _ hs C hC' => ?_
    live := fun {v τ t j k i} R n _ hn' p Q hQ => ?_ }, fun R _ => H.shown hq R (gd R)⟩
  · have all : ∀ i ≥ s, i < j → (run S rho hn c W η).outcome.AllVoteFor i C := fun i h1 => by
      induction i, h1 using Nat.le_induction with
      | base => exact fun _ => hC'
      | succ i _ ih => exact fun h2 =>
          ((start fun i' h => gd R i' (by omega)).2 C (ih (by omega))).2 (gd R i (by omega))
    exact (((start (j := j - 1) fun i' h => gd R i' (by omega)).2 C (all _ (by omega) (by omega))).1
      (gd R (j - 1) (by omega)).toOnTime).counts v (R.reader.last (by omega))
  · have := (safe s u C (settled R hs) hC').1 (j - 1) (by omega) (settled R (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at this
  · exact live n p Q (settled R (by omega)) hQ trivial (j - 1) (by omega)
      (fun i _ h => gd R i (by omega)) v (R.reader.last (by omega))

end Start

/-! ## Today's conditions -/

/-- **More than a third are honest** if fewer than half are faulty at the end of the run. -/
private theorem more_honest [Ordered S rho hn] {c W η : Time}
    (h : 2 * (rho.faultyAt rho.horizon).card < Fintype.card V) :
    3 * (run S rho hn c W η).honestᶜ.ncard < 2 * Nat.card V := by
  have e : (run S rho hn c W η).honestᶜ = ↑(rho.faultyAt rho.horizon) := Set.ext fun v => not_not
  rw [e, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  omega

omit [DecidableEq V] in
/-- **Fewer than half are faulty at the end of the run**, if at that time the ready ones are more
than half of a set that has them and the faulty ones. -/
private theorem few_faulty {c W : Time} (hW : 0 ≤ W) {U : Finset V}
    (h1 : (rho.point.retain (rho.point.lookAhead W rho.horizon)).readyAt c rho.horizon ⊆ U)
    (h2 : (rho.point.retain (rho.point.lookAhead W rho.horizon)).faultyAt rho.horizon ⊆ U)
    (h : (1 / 2 : ℚ) * (U.card : ℚ) <
      ((rho.point.retain (rho.point.lookAhead W rho.horizon)).readyAt c rho.horizon).card) :
    2 * (rho.faultyAt rho.horizon).card < Fintype.card V := by
  classical
  have e : (rho.point.retain (rho.point.lookAhead W rho.horizon)).faultyAt rho.horizon =
      rho.faultyAt rho.horizon := by
    change rho.faultyAt (min (rho.horizon + W) rho.horizon) = _
    rw [min_eq_right (by linarith)]
  rw [e] at h2
  generalize hR : (rho.point.retain (rho.point.lookAhead W rho.horizon)).readyAt c rho.horizon = R
    at h h1
  have hd : Disjoint R (rho.faultyAt rho.horizon) := by
    refine Finset.disjoint_left.2 fun v hv hf => ?_
    subst hR
    have : (rho.point.retain (rho.point.lookAhead W rho.horizon)).Ready c v rho.horizon := by
      simpa [EnvPoint.readyAt] using hv
    exact this.1 (e ▸ hf)
  have h3 := Finset.card_le_card (Finset.union_subset h1 h2)
  have h4 : U.card < 2 * R.card := by
    have : (U.card : ℚ) < 2 * R.card := by linarith
    exact_mod_cast this
  have := Finset.card_le_univ (R ∪ rho.faultyAt rho.horizon)
  rw [Finset.card_union_of_disjoint hd] at h3 this
  omega

/-- What the nodes owe to the world. -/
private theorem owed (hc : Clean S rho) {c W η : Time} (hW : 0 ≤ W) (h6 : 6 * E.ΔAC ≤ c) :
    (today S rho c W η).Sends ∧ (today S rho c W η).Unforged ∧ (today S rho c W η).Voting :=
  ⟨todaySends V E S rho c W η hc.valid hc.signed hc.digests hW h6,
    todayUnforged V E S rho c W η hc.valid hc.signed hc.digests,
    todayVoting V E S rho c W η hc.valid hc.signed hc.digests⟩

include hn in
/-- Every slot has a committee. -/
private theorem someone (hc : Clean S rho) (c W η : Time) (s : Nat) :
    0 < ((today S rho c W η).committee s).card := by
  rw [← committee_size (hn := hn) _ _ _ hc s]
  exact committee_pos

/-! ## Sleepy runs -/

/-- **A sleepy run is sure from its start.** -/
theorem sleepy_sure (A : ContractAssumptions S) (hc : Clean S rho)
    (h : Sleepy (shapeLeaders S) (goldilocksAdvert A) rho) :
    ∃ _ : Ordered S rho hn, let c := delays rho (goldilocksAdvert A).params.catchUp
      Sure S rho hn c (5 * E.ΔAC) 0 0 0 ∧ Followed S rho hn c (5 * E.ΔAC) 0 0 := by
  have hΔ := E.ΔAC_pos
  obtain ⟨hs, hp, hK⟩ := h
  obtain ⟨o, H⟩ := based (hn := hn) (c := delays rho (goldilocksAdvert A).params.catchUp)
    (W := 5 * E.ΔAC) (η := 0) hc (by linarith) (.inl le_rfl)
  obtain ⟨h1, h2, h3⟩ := owed (c := delays rho (goldilocksAdvert A).params.catchUp)
    (W := 5 * E.ΔAC) (η := 0) hc (by linarith) (by linarith [catch_up (rho := rho) (A := A)])
  rw [watched_eq] at hK
  refine ⟨o, H.sure (more_honest ?_) (fun s hz => ?_) fun s hz => ?_⟩
  · refine few_faulty (c := delays rho (goldilocksAdvert A).params.catchUp)
      (W := delays rho (goldilocksAdvert A).params.ahead)
      (Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le) Finset.subset_union_left
      Finset.subset_union_right (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        (hp rho.horizon hc.valid.horizon_nonneg le_rfl))
    exact_mod_cast Finset.card_union_le _ _
  · exact (goodRead _ _ _ hc s hz).2.2 (World.sleepyGood (w := today S rho _ (5 * E.ΔAC) 0)
      (1 / 2) le_rfl le_rfl (by change 0 ≤ 5 * E.ΔAC; linarith) h1 h2 h3 hs hK s hz
        (Finset.card_pos.1 (someone (hn := hn) hc _ _ _ s)))
  · exact onTimeRead hc hz (World.sleepyOnTime (w := today S rho _ (5 * E.ΔAC) 0) (θ := 1 / 2)
      le_rfl le_rfl (by change 0 ≤ 5 * E.ΔAC; linarith) h1 h2 h3 hs hK hz
        (Finset.card_pos.1 (someone (hn := hn) hc _ _ _ s)))

/-- **Users who are ready read a safe ledger in a sleepy run.** -/
theorem engineSleepySafe : EngineSleepySafe S rho := by
  intro A hc h
  have safe : ∀ _ : V, (Consensus.reads rho).ReadySafe
      (delays rho (goldilocksAdvert A).params.catchUp) .confirmed 0 := fun v => by
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    obtain ⟨o, H, F⟩ := sleepy_sure (hn := hn) A hc h
    exact H.readySafe F le_rfl catch_up (.inl rfl)
  exact ⟨fun u => (safe u).1 u, fun v => (safe v).2 v⟩

/-- **Transactions get in in a sleepy run.** -/
theorem engineSleepyLive : EngineSleepyLive S rho := by
  intro A cap X hcap hc h hled x t t' hx ht hz v hv
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  obtain ⟨o, H, -⟩ := sleepy_sure (hn := hn) A hc h
  exact H.txLive (brings hc H.valid h.1 (time_nonneg _)
    ((same_cap (S := S) (rho := rho) (A := A) (X := X) 0 hcap).1 _ _ hled) (time_nonneg _) le_rfl)
      catch_up (by unfold time; simp) x t t' hx ht hz v hv

/-! ## An outage -/

/-- **After the end of the run no block arrives.** -/
private theorem no_block (hc : Clean S rho) [Ordered S rho hn] {c W η : Time} {v : V} {T : Nat}
    (hT : rho.horizon < time E T) {b : Name S rho hn}
    (h : .block b ∈ (run S rho hn c W η).step v T) : False := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  suffices ∃ q, (simTraceAt S rho hn).IsCall (rho.ownKey v) q ∧
      time E T ≤ (simTraceAt S rho hn).time q by
    obtain ⟨q, h1, h2⟩ := this
    exact absurd (h2.trans (call_up S rho hn hv h1).2.2) (not_le.2 hT)
  rcases List.mem_append.1 h with h | h
  · obtain ⟨b', h1, -⟩ := List.mem_map.1 h
    have h1 : own S rho hn v T = some b' := Option.mem_toList.1 h1
    unfold own at h1
    dsimp only at h1
    split_ifs at h1 with hex
    obtain ⟨q, h2, -, h3⟩ := hex.choose_spec
    exact ⟨q, ⟨_, h2⟩, h3.ge⟩
  · obtain ⟨q, -, h1, h2⟩ := (mem_calls S rho hn).1 h
    refine ⟨q, ?_, ?_⟩
    · cases hl : (simTraceAt S rho hn).label q with
      | none =>
        unfold callsOf at h2
        rw [hl] at h2
        cases h2
      | some a => exact ⟨a, h1.1, hl⟩
    · have h3 := h1.2
      rw [time_step] at h3
      split_ifs at h3
      exacts [h3.1.le, h3.1]

/-- So what a node knows stays the same. -/
private theorem no_more (hc : Clean S rho) [Ordered S rho hn] {c W η : Time}
    (hf : (run S rho hn c W η).Follows) {N : Nat} (hN : rho.horizon < time E (4 * N + 6)) (v : V) :
    ∀ t ≥ 4 * N + 6, ((run S rho hn c W η).at v t).known.chains ⊆
      ((run S rho hn c W η).at v (4 * N + 6)).known.chains := by
  intro t ht b hb
  by_contra h
  have h1 := ((TodayCalls.at_later hf v ht).1 (by omega)).new b hb h
  obtain ⟨-, rfl | ⟨T, e, h2⟩⟩ := (TodayCalls.at_fine (r := run S rho hn c W η) v t).came b hb
  · exact h (TodayCalls.at_fine (r := run S rho hn c W η) v (4 * N + 6)).sane.genesis
  · exact no_block hc (hN.trans_le (time_le (by omega))) h2

omit [Fintype V] [DecidableEq V] in
/-- **The slots of an outage.** Slot `m` is the last whose votes arrived before `b₀`, and slot `e`
the first after `m` whose votes are cast after `b₁`. -/
private theorem outage_slots {k : Nat} (hk : 2 ≤ k) {b₀ b₁ : Time} (h0 : time E 2 ≤ b₀)
    (h01 : b₀ ≤ b₁) (hb : b₁ ≤ b₀ + ((4 * k - 5 : Nat) : Time) * E.ΔAC) :
    ∃ m e, time E (4 * m + 2) ≤ b₀ ∧ b₀ < time E (4 * m + 6) ∧ b₁ ≤ time E (4 * e + 1) ∧ m < e ∧
      e ≤ m + k ∧ time E (4 * e + 6) ≤ b₁ + 9 * E.ΔAC := by
  have hΔ := E.ΔAC_pos
  have add : ∀ a b : Nat, time E (a + b) = time E a + (b : Time) * E.ΔAC := fun a b => by
    unfold time
    push_cast
    ring
  have h2 : 0 < time E 2 := (time_nonneg (E := E) 1).trans_lt (time_lt_succ 1)
  obtain ⟨M, hM⟩ := exists_within (E := E) (h2.le.trans h0)
  have h3 := time_lt (h0.trans_lt hM.2)
  obtain ⟨U, hU⟩ := exists_within (E := E) (t := b₁ - 1)
    (Int.sub_nonneg_of_le (Int.add_one_le_iff.2 (h2.trans_le (h0.trans h01))))
  have hU1 : b₁ ≤ time E U := Int.sub_one_lt_iff.1 hU.2
  obtain ⟨M, rfl⟩ : ∃ q, M = q + 1 := ⟨M - 1, by omega⟩
  have hM1 : time E M ≤ b₀ := time_step (E := E) M ▸ hM.1
  have hU0 : 0 < U := by
    by_contra h
    obtain rfl : U = 0 := by omega
    have := (h0.trans h01).trans hU1
    have := time_lt (this.trans_lt (time_lt_succ 0))
    omega
  obtain ⟨U, rfl⟩ : ∃ q, U = q + 1 := ⟨U - 1, by omega⟩
  have hU2 : time E U < b₁ := by
    have := hU.1
    rw [time_step] at this
    linarith
  have h4 : U < 4 * ((M - 2) / 4) + 6 + (4 * k - 5) := by
    refine time_lt (hU2.trans_le (hb.trans ?_))
    rw [add]
    have := (hM.2.le.trans (time_le (E := E) (by omega : M + 1 ≤ 4 * ((M - 2) / 4) + 6)))
    linarith
  refine ⟨(M - 2) / 4, max ((M - 2) / 4 + 1) ((U + 3) / 4), (time_le (by omega)).trans hM1,
    hM.2.trans_le (time_le (by omega)), hU1.trans (time_le (by omega)), by omega, by omega, ?_⟩
  have h9 : ∀ q : Nat, time E q ≤ b₁ → time E (q + 9) ≤ b₁ + 9 * E.ΔAC := fun q hq => by
    rw [add]
    push_cast
    linarith
  rcases le_total ((U + 3) / 4) ((M - 2) / 4 + 1) with h | h
  · rw [max_eq_left h]
    exact (time_le (by omega)).trans (h9 M (hM1.trans h01))
  · rw [max_eq_right h]
    exact (time_le (by omega)).trans (h9 U hU2.le)

/-- **What a ready user read before an outage stays.** -/
theorem enginePersists : EnginePersists S rho := by
  intro A T b₀ b₁ hc h v hv t ht hz w hw
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have hΔ := E.ΔAC_pos
  have hk := S.two_le_k
  obtain ⟨⟨h0, hT, h01, hb⟩, hnet, hp, hK⟩ := h
  change T + ((4 * S.k + 6 : Nat) : Time) * E.ΔAC ≤ b₀ at hT
  change b₁ + ((9 : Nat) : Time) * E.ΔAC ≤ t at ht
  change t ≤ rho.horizon at hz
  push_cast at ht
  -- what the user is shown at time `T`
  have hTt : T ≤ t := by
    have := Int.mul_nonneg (Int.natCast_nonneg (4 * S.k + 6)) hΔ.le
    linarith
  have h19 : 0 ≤ delays rho (goldilocksAdvert A).params.catchUp :=
    Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le
  have hIT : (Consensus.reads rho).endCut T ≤ rho.events.length := Nat.findGreatest_le _
  have hIt : (Consensus.reads rho).endCut t ≤ rho.events.length := Nat.findGreatest_le _
  have hhT : rho.point.HonestAt v (rho.cutTime ((Consensus.reads rho).endCut T)) :=
    fun hf => hv.1 (rho.point.faultyAt_mono (cutTime_endCut_le S rho h0) hf)
  have hht : rho.point.HonestAt w (rho.cutTime ((Consensus.reads rho).endCut t)) :=
    fun hf => hw.1 (rho.point.faultyAt_mono (cutTime_endCut_le S rho (h0.trans hTt)) hf)
  let η := delays rho (goldilocksAdvert A).params.η
  let c := max (delays rho (goldilocksAdvert A).params.catchUp) (η - 1)
  have hη : η = ((12 * S.k + 7 : Nat) : Time) * E.ΔAC := rfl
  have hη2 : 31 * E.ΔAC ≤ η := by
    rw [hη]
    exact Int.mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 31 ≤ 12 * S.k + 7)) hΔ.le
  obtain ⟨o, H⟩ := based (hn := hn) (c := c) (W := 5 * E.ΔAC) (η := η) hc (by linarith)
    (.inr (by linarith))
  refine read_mono (hn := hn) hc hIT hIt hhT hht ?_
  rcases lt_or_ge T (time E 4) with h4 | h4
  · rw [show (⟨(outputAt S rho hn v ((Consensus.reads rho).endCut T)).root⟩ : Name S rho hn) = ⊥
      from Name.ext (early_root hc hIT hhT ((cutTime_endCut_le S rho h0).trans_lt h4))]
    exact bot_le
  rw [outputAt_end hc h0 h19 (hTt.trans hz) hv, outputAt_end hc (h0.trans hTt) h19 hz hw]
  obtain ⟨h1, h2, h3⟩ := owed (c := c) (W := 5 * E.ΔAC) (η := η) hc (by linarith)
    ((by linarith [catch_up (rho := rho) (A := A)] : _ ≤ _).trans (le_max_left _ _))
  -- the steps in which the two users ask
  obtain ⟨T₀, hT₀⟩ := exists_within (E := E) h0
  have h5 := time_lt (h4.trans_lt hT₀.2)
  obtain ⟨T₀, rfl⟩ : ∃ q, T₀ = q + 1 := ⟨T₀ - 1, by omega⟩
  obtain ⟨i₀, R₀⟩ := asks_end (hn := hn) hc c (5 * E.ΔAC) η (by omega)
    (time_step (E := E) T₀ ▸ hT₀.1) hT₀.2 hv catch_up (hTt.trans hz)
  have hb₀ : time E (T₀ + (4 * S.k + 6)) ≤ b₀ := by
    refine le_trans ?_ hT
    have := time_step (E := E) T₀ ▸ hT₀.1
    unfold time at this ⊢
    push_cast at this ⊢
    linarith
  obtain ⟨m, e, m1, m2, e1, hme, hek, e2⟩ := outage_slots hk ((time_le (by omega)).trans hb₀) h01 hb
  have h6 := time_lt (hb₀.trans_lt m2)
  obtain ⟨T₁, hT₁⟩ := exists_within (E := E) (h0.trans hTt)
  have h7 := time_lt ((e2.trans ht).trans_lt hT₁.2)
  obtain ⟨T₁, rfl⟩ : ∃ q, T₁ = q + 1 := ⟨T₁ - 1, by omega⟩
  have hT₁' : time E T₁ ≤ t := time_step (E := E) T₁ ▸ hT₁.1
  obtain ⟨i₁, R₁⟩ := asks_end (hn := hn) hc c (5 * E.ΔAC) η (by omega) hT₁' hT₁.2 hw catch_up hz
  generalize hj₀ : (T₀ - 2) / 4 = j₀ at R₀
  generalize hj₁ : (T₁ - 2) / 4 = j at R₁
  have reach : ∀ q ≤ T₁, time E q ≤ rho.horizon := fun q hq => ((time_le hq).trans hT₁').trans hz
  -- the outage of the network is one of the chain
  have hη0 : 0 < η := by linarith
  have committee : ∀ δ, 0 ≤ δ → δ ≤ η → rho.point.CommitteeSleepyOn
      (fun t => Today.watched S rho (max 0 (t - δ))) (1 / 2) η c (5 * E.ΔAC) 0 rho.horizon := by
    have := hK
    rw [watched_eq] at this
    exact this
  have hsome := fun s => Finset.card_pos.1 (someone (hn := hn) hc c (5 * E.ΔAC) η s)
  obtain ⟨O, -⟩ := World.outageMapped (w := today S rho c (5 * E.ΔAC) η) S.k S.k (1 / 2) b₀ b₁
    le_rfl hη0 (by change 0 ≤ 5 * E.ΔAC; linarith) h1 h2 h3 hnet committee (fun s _ => hsome s) (by
      refine le_trans ?_ (le_max_right _ _)
      have : ((4 * (S.k + S.k) + 2 : Nat) : Time) * E.ΔAC + 1 ≤ η := by
        have : ((4 * (S.k + S.k) + 2 : Nat) : Time) * E.ΔAC + E.ΔAC ≤ η := by
          rw [hη, ← add_one_mul]
          exact Int.mul_le_mul_of_nonneg_right (by push_cast; linarith) hΔ.le
        linarith [Int.add_one_le_iff.2 hΔ]
      change ((4 * (S.k + S.k) + 2 : Nat) : Time) * E.ΔAC ≤ η - 1
      linarith) m e hk hme hek m1 e1
  have good : ∀ i < j, i < m ∨ e ≤ i → (run S rho hn c (5 * E.ΔAC) η).outcome.good i :=
    fun i hi h => (goodRead c (5 * E.ΔAC) η hc i (reach _ (by omega))).2.2
      (h.elim (fun h => O.before i h (reach _ (by omega)))
        fun h => O.after i h (reach _ (by omega)))
  have O' : (run S rho hn c (5 * E.ΔAC) η).outcome.Outage S.k S.k m e :=
    { before := fun i hi => good i (by omega) (.inl hi)
      last := (goodRead c (5 * E.ΔAC) η hc m (reach _ (by omega))).2.1
        (O.last (reach _ (by omega)))
      short := O.short
      binds := O.binds
      stayed := fun s h8 h9 x hx i h10 h11 h12 =>
        ((goodRead c (5 * E.ΔAC) η hc i (reach _ (by omega))).1 6 le_rfl).ge
          (O.stayed s h8 h9 (reach _ (by omega)) x hx i h10 h11 h12) }
  have hq := more_honest (hn := hn) (c := c) (W := 5 * E.ΔAC) (η := η) (by
    have := hp rho.horizon hc.valid.horizon_nonneg le_rfl
    unfold EnvPoint.EtaReadyAbove at this
    rw [ite_eq_right (not_le.2 hη0)] at this
    exact few_faulty (Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le)
      (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right this)
  -- everybody votes for what the first user is shown, before the outage and after it
  have hC := H.shown hq R₀ fun i hi => good i (by omega) (.inl (by omega))
  obtain ⟨Z, hZ⟩ := exists_within (E := E) hc.valid.horizon_nonneg
  have h8 := time_lt ((reach _ le_rfl).trans_lt hZ.2)
  have few : ∀ s ≤ (Z - 3) / 4, _ := fun s hs => (World.outnumbered h1 le_rfl hη0 committee (s := s)
    ((time_le (E := E) (by omega : 4 * s + 2 ≤ Z - 1)).trans (by
      have := hZ.1
      rwa [show Z = Z - 1 + 1 by omega, time_step] at this)) (hsome s)).2
  have after := fun {q} (h9 : j₀ < q) (h10 : q ≤ j) => TodayCalls.outage_reads
    (params (E := E) S hn).two_le_k (params (E := E) S hn).two_le_c H.valid H.follows hq
      (N := (Z - 3) / 4) (no_more hc H.follows (hZ.2.trans_le (time_le (by omega))))
        (fun s hs => by
          have := few s hs
          rwa [← Set.ncard_coe_finset, ← Set.ncard_coe_finset] at this)
        (fun s => (someone (hn := hn) hc c (5 * E.ΔAC) η s).trans_eq (Set.ncard_coe_finset _).symm)
          O' (by change j₀ + S.k + 1 ≤ m; omega) hC h9 (by omega) (by omega)
            fun i h11 h12 => good i (by omega) (.inr h11)
  have onTime : (run S rho hn c (5 * E.ΔAC) η).outcome.onTime j := by
    have hz' : time E (4 * j + 2) ≤ rho.horizon := reach _ (by omega)
    refine onTimeRead hc hz' (World.onTime_of_prompt (w := today S rho c (5 * E.ΔAC) η) h1 h2 h3
      (by change 0 ≤ 5 * E.ΔAC; linarith) (World.prompt_of_psync hnet.2)
      (e1.trans (time_le (by omega))) ((Int.sub_lt_self _ one_pos).le.trans hz') hz'
        (World.outnumbered h1 le_rfl hη0 committee hz' (hsome j)).1)
  obtain ⟨a1, a2⟩ := after (by omega) le_rfl
  have a3 := (after (q := j - 1) (by omega) (by omega)).2
    (good _ (by omega) (.inr (by omega))).toOnTime
  exact R₁.shows H (by omega) onTime a1 ((a2 onTime).fits _ _ _ R₁.reader)
    (a3.counts w (R₁.reader.last (by omega)))

/-! ## All together -/

omit [DecidableEq V] in
/-- Today the available and the stable output are one. -/
private theorem one_output {cap : Capability} {g : schema.Id} (h : cap ≠ .final)
    (hg : schema.output cap = some g) : g = .confirmed := by
  cases cap with
  | final => exact absurd rfl h
  | _ => exact (Option.some.inj hg).symm

omit [DecidableEq V] in
/-- Our latency for these outputs. -/
private theorem our_latency (A : ContractAssumptions S) {cap : Capability}
    (X : (goldilocksAdvert A).Idx) (h : cap ≠ .final) :
    (ourAdvert A).params.latency cap X = 4 * (X.1 : Nat) + 9 := by
  cases cap with
  | final => exact absurd rfl h
  | _ => rfl

/-- **Every clean run of today's engine keeps the certified guarantees** of its available and stable
output, with our latency. -/
theorem engineCorrect (A : ContractAssumptions S) (hc : Clean S rho) : EngineCorrect S rho A where
  sleepy :=
    { sleepySafe := fun cap g h hg hs => by
        rw [one_output h hg]
        exact engineSleepySafe A hc hs
      sleepyLive := fun cap g h hg i hs hled => by
        rw [one_output h hg, our_latency A i h]
        exact engineSleepyLive A cap i h hc hs hled
      persists := fun g hg T b₀ b₁ h => by
        rw [one_output (cap := .stable) nofun hg]
        exact enginePersists A T b₀ b₁ hc h }
  healthyLive cap g h hg i gst hh hled := by
    rw [one_output h hg, our_latency A i h]
    exact engineHealthyLive A cap i gst h hc hh hled
  healedSafe cap g h hg i gst hh hled := by
    rw [one_output h hg]
    exact engineHealedSafe A cap i gst h hc hh hled

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineCorrect
end
