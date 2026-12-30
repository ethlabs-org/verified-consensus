module
public import ConsensusLeanLayers.Slots.TodayRunHealthyProof
public import ConsensusLeanLayers.Slots.TodayRunSleepy
import ConsensusLeanLayers.Check.All
import ConsensusLeanLayers.Check.TodayCallsOutage
import ConsensusLeanLayers.Check.TodayCallsStart
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayBlocks
import ConsensusLeanLayers.Slots.TodayProof
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunFew
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunHealthySlots
import ConsensusLeanLayers.Slots.TodayRunVote
import ConsensusLeanLayers.Slots.TodayVoting
import ConsensusLean.Lemmas.Problem.SleepyIn
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The sleepy guarantees of today's available output: the proof without optimistic confirmation

* **From a good start** (`Based.shown`, `sleepy_sure`), whoever asks in slot `j` is shown something
  that everybody votes for in this slot, if the slots before it were good. So a sleepy run is `Sure`
  from slot 0 on, and `TodayRunReadSafe` makes this `ReadySafe` and `TxLive`.
* **Through an outage** (`persists_off`), what a user is shown at time `T` everybody voted for
  in a slot `j₀` at least `k` slots before the last slot `m` whose votes arrived. So it survives
  (`TodayCalls.outage_reads`), and from the count of the first good slot `e` on every user sees it.

What is used of today's conditions on all validators is only that the faulty are never a quorum
(`NoneAlone`). With this all is proved for any quorum rule, and for a fixed set it follows from the
numbers (`noneAlone_of_sleepy`, `noneAlone_of_outage`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain
open TodayCalls (claims_of nodesRun)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-! ## A run from a good start -/

/-- A run of today's engine is one that this is about. -/
theorem based {c W η : Time} (hc : Faithful S rho) (hF : NoneAlone S rho hn)
    (hW : 4 * E.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * E.ΔAC ≤ η) :
    ∃ _ : Ordered S rho hn, Based S rho hn c W η :=
  have o := ordered (hn := hn) hc
  ⟨o, hc, textValid hc, engineFollows hc hW hη, _, backed hc hF⟩

section Start

variable [Ordered S rho hn] {c W η : Time} (H : Based S rho hn c W η)
include H

/-- **Whoever asks in slot `j` is shown something that everybody votes for**, if all slots before it
were good. -/
theorem Based.shown {v : V} {τ : Time} {t j k i : Nat} (R : Asks S rho hn c W η v τ t j k i)
    (gd : ∀ i < j, (run S rho hn c W η).outcome.good i) :
    (run S rho hn c W η).outcome.AllVoteFor j (tip S rho hn v k τ) := by
  have hk := (params (E := E) S hn).two_le_k
  have hC := (params (E := E) S hn).two_le_c
  obtain ⟨_, hq⟩ := H.backed
  refine R.followed H ((TodayCalls.start_reads hk hC H.valid H.follows hq gd).1 v t
    R.reader.slot.2 i) fun s hs C hc _ _ => ?_
  have safe := (claims_of nodesRun todayBacked_ok hk hC H.valid H.follows hq).1
  have := (safe s v C ⟨fun i _ h => gd i (by omega), Nat.zero_le _, .inl rfl⟩ hc).1 (j - 1)
    (by omega) ⟨fun i _ h => gd i (by omega), Nat.zero_le _, .inl rfl⟩
  rwa [Nat.sub_add_cancel (by omega)] at this

/-- **A run whose slots are all good is sure** of what everybody votes for, from its start. -/
theorem Based.sure
    (good : ∀ s, time E (4 * s + 2) ≤ rho.horizon → (run S rho hn c W η).outcome.good s)
    (onTime : ∀ s, time E (4 * s + 2) ≤ rho.horizon → (run S rho hn c W η).outcome.onTime s) :
    Sure S rho hn c W η 0 0 ∧ Followed S rho hn c W η 0 := by
  have hk := (params (E := E) S hn).two_le_k
  have hC := (params (E := E) S hn).two_le_c
  obtain ⟨_, hq⟩ := H.backed
  have start {j} := TodayCalls.start_reads hk hC H.valid H.follows hq (j := j)
  obtain ⟨safe, live, -⟩ := claims_of nodesRun todayBacked_ok hk hC H.valid H.follows hq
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
    live := fun {v τ t j k i} R n _ hn' p Q hQ => ?_ }, fun R _ => H.shown R (gd R)⟩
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

omit [DecidableEq V] in
/-- **Fewer than half are faulty at the end of the run**, if at that time the ready ones are more
than half of a set that has them and the faulty ones. -/
theorem few_faulty {c W : Time} (hW : 0 ≤ W) {U : Finset V}
    (h1 : (rho.point.retain (rho.point.lookAhead W rho.horizon)).readyAt c rho.horizon ⊆ U)
    (h2 : (rho.point.retain (rho.point.lookAhead W rho.horizon)).faultyAt rho.horizon ⊆ U)
    (h : (1 / 2 : ℚ) * (U.card : ℚ) <
      ((rho.point.retain (rho.point.lookAhead W rho.horizon)).readyAt c rho.horizon).card) :
    2 * (rho.faultyAt rho.horizon).card < Fintype.card V :=
  World.few_faulty hW h1 h2 h

/-- What the nodes owe to the world. -/
theorem owed {on : Bool} (hc : Faithful S rho on) {c W η : Time} (hW : 0 ≤ W) (h6 : 6 * E.ΔAC ≤ c) :
    (today S rho c W η).Sends ∧ (today S rho c W η).Unforged ∧ (today S rho c W η).Voting :=
  ⟨todaySends V E S rho c W η hc.valid hc.signed hc.digests hW h6,
    todayUnforged V E S rho c W η hc.valid hc.signed hc.digests,
    todayVoting V E S rho c W η hc.valid hc.signed hc.digests⟩

include hn in
/-- Every slot has a committee. -/
theorem someone {on : Bool} (hc : Faithful S rho on) (c W η : Time) (s : Nat) :
    0 < ((today S rho c W η).committee s).card := by
  rw [← committee_size (hn := hn) _ _ _ hc s]
  exact committee_pos

/-- **Too few are faulty in a sleepy run** of a fixed set to be a quorum. -/
theorem noneAlone_of_sleepy {on : Bool} (hc : Clean S rho on)
    (h : Sleepy (goldilocksSleepyAdvert S) rho) : NoneAlone S rho hn := by
  have hΔ := E.ΔAC_pos
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  have hp := EnvPoint.sleepyIn_univ_iff.1 h.2.1
  refine noneAlone hc (few_faulty (c := delays rho (goldilocksSleepyAdvert S).params.catchUp)
    (W := delays rho (goldilocksSleepyAdvert S).params.ahead)
    (Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le) Finset.subset_union_left
    Finset.subset_union_right (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (hp rho.horizon hc.valid.horizon_nonneg le_rfl)))
  exact_mod_cast Finset.card_union_le _ _

/-- **Nor in a run with an outage.** -/
theorem noneAlone_of_outage {on : Bool} (hc : Clean S rho on) {T b₀ b₁ : Time}
    (h : Outage (goldilocksSleepyAdvert S) rho T b₀ b₁) : NoneAlone S rho hn := by
  have hΔ := E.ΔAC_pos
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  have hη : (0 : Time) < delays rho (goldilocksSleepyAdvert S).params.η :=
    mul_pos (by exact_mod_cast (by omega : 0 < 8 * S.k + 6)) hΔ
  have := EnvPoint.sleepyIn_univ_iff_eta.1 h.2.2.1 rho.horizon hc.valid.horizon_nonneg le_rfl
  unfold EnvPoint.EtaReadyAbove at this
  rw [ite_eq_right (not_le.2 hη)] at this
  exact noneAlone hc (few_faulty (Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le)
    (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right this)

/-! ## Sleepy runs -/

/-- **A sleepy run is sure from its start.** -/
theorem sleepy_sure (hc : Faithful S rho) (hF : NoneAlone S rho hn)
    (h : Sleepy (goldilocksSleepyAdvert S) rho) :
    ∃ _ : Ordered S rho hn, let c := delays rho (goldilocksSleepyAdvert S).params.catchUp
      Sure S rho hn c (5 * E.ΔAC) 0 0 0 ∧ Followed S rho hn c (5 * E.ΔAC) 0 0 := by
  have hΔ := E.ΔAC_pos
  obtain ⟨hs, -, hK⟩ := h
  obtain ⟨o, H⟩ := based (hn := hn) (c := delays rho (goldilocksSleepyAdvert S).params.catchUp)
    (W := 5 * E.ΔAC) (η := 0) hc hF (by linarith) (.inl le_rfl)
  obtain ⟨h1, h2, h3⟩ := owed (c := delays rho (goldilocksSleepyAdvert S).params.catchUp)
    (W := 5 * E.ΔAC) (η := 0) hc (by linarith) (by linarith [catch_up (rho := rho)])
  rw [watched_eq] at hK
  refine ⟨o, H.sure (fun s hz => ?_) fun s hz => ?_⟩
  · exact (goodRead _ _ _ hc s hz).2.2 (World.sleepyGood (w := today S rho _ (5 * E.ΔAC) 0)
      (1 / 2) le_rfl le_rfl (by change 0 ≤ 5 * E.ΔAC; linarith) h1 h2 h3 hs hK s hz
        (Finset.card_pos.1 (someone (hn := hn) hc _ _ _ s)))
  · exact onTimeRead hc hz (World.sleepyOnTime (w := today S rho _ (5 * E.ΔAC) 0) (θ := 1 / 2)
      le_rfl le_rfl (by change 0 ≤ 5 * E.ΔAC; linarith) h1 h2 h3 hs hK hz
        (Finset.card_pos.1 (someone (hn := hn) hc _ _ _ s)))

/-- **Users who are ready read blocks on one chain in a sleepy run**, and never go back. -/
theorem sleepyBlocks_off (hc : Faithful S rho) (hF : ∀ hn, NoneAlone S rho hn)
    (h : Sleepy (goldilocksSleepyAdvert S) rho) : (chainTrace rho).ReadySafe
      (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed 0 := by
  have safe : ∀ _ : V, (chainTrace rho).ReadySafe
      (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed 0 := fun v => by
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    obtain ⟨o, H, F⟩ := sleepy_sure (hn := hn) hc (hF hn) h
    exact (H.steady F le_rfl).blocksSafe catch_up (.inl rfl)
  exact ⟨fun u => (safe u).1 u, fun v => (safe v).2 v⟩

/-- **Transactions get in in a sleepy run.** -/
theorem sleepyLive_off {cap : Capability} {X : ℕ+} (hcap : cap ≠ .final) (hc : Faithful S rho)
    (hF : ∀ hn, NoneAlone S rho hn) (h : Sleepy (goldilocksSleepyAdvert S) rho)
    (hled : LedOn (shapeLeaders S) (goldilocksSleepyAdvert S) rho cap X 0 rho.horizon) :
    (reads rho).TxLive (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed 0
      (delays rho ((goldilocksSleepyAdvert S).params.latency cap X)) := by
  intro x t t' hx ht hz v hv
  have latency : (goldilocksSleepyAdvert S).params.latency cap X = 4 * (X : Nat) + 6 := by
    cases cap with
    | final => exact absurd rfl hcap
    | _ => rfl
  rw [latency] at ht
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  obtain ⟨o, H, -⟩ := sleepy_sure (hn := hn) hc (hF hn) h
  exact H.served.txLive (brings hc H.valid h.1 (time_nonneg _)
    hled (time_nonneg _) le_rfl)
      catch_up (by unfold time; simp) x t t' hx ht hz v hv

/-! ## An outage -/

/-- **After the end of the run no block arrives.** -/
private theorem no_block (hc : Faithful S rho) [Ordered S rho hn] {c W η : Time} {v : V} {T : Nat}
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
theorem no_more (hc : Faithful S rho) [Ordered S rho hn] {c W η : Time}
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
theorem outage_slots {k : Nat} (hk : 2 ≤ k) {b₀ b₁ : Time} (h0 : time E 2 ≤ b₀)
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

/-- **What today's outage condition gives.** A user who read something before the outage did so
at least `4 k + 2` delays before it. In the world whose catch-up `c` and look-back `η` end 2 delays
into a slot, the committees are counted in time, and `c` reaches back over `2 k` slots. This is the
only place where the size of the certified wait and look-back matters. -/
theorem outage_world {T b₀ b₁ : Time}
    (h : Outage (goldilocksSleepyAdvert S) rho T b₀ b₁) :
    T + ((4 * S.k + 2 : Nat) : Time) * E.ΔAC ≤ b₀ ∧ ∃ c η : Time,
      delays rho (goldilocksSleepyAdvert S).params.catchUp ≤ c ∧ 2 * E.ΔAC ≤ η ∧
        ((4 * (S.k + S.k) - 2 : Nat) : Time) * E.ΔAC ≤ c + 1 ∧
          (today S rho c (4 * E.ΔAC) η).Counts (1 / 2) 0 := by
  have hΔ := E.ΔAC_pos
  have hk := S.two_le_k
  have mono : ∀ {p q : Nat}, p ≤ q → (p : Time) * E.ΔAC ≤ (q : Time) * E.ΔAC := fun h =>
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast h) hΔ.le
  obtain ⟨⟨-, hT, -, -⟩, -, -, hK⟩ := h
  change T + ((4 * S.k + 6 : Nat) : Time) * E.ΔAC ≤ b₀ at hT
  let η := delays rho (goldilocksSleepyAdvert S).params.η
  let c := max (delays rho (goldilocksSleepyAdvert S).params.catchUp) (η - 1)
  have hη : ((8 * S.k - 3 : Nat) : Time) * E.ΔAC ≤ η := mono (q := 8 * S.k + 6) (by omega)
  have h1 : E.ΔAC ≤ η := by
    refine le_trans ?_ hη
    simpa using mono (p := 1) (q := 8 * S.k - 3) (by omega)
  have hK : ∀ δ, 0 ≤ δ → δ ≤ η → rho.point.SleepyIn
      (fun t => Today.watched S rho (max 0 (t - δ))) (1 / 2) η c (5 * E.ΔAC) 0 rho.horizon := by
    have := hK
    rw [watched_eq] at this
    exact this
  refine ⟨by linarith [mono (p := 4 * S.k + 2) (q := 4 * S.k + 6) (by omega)],
    c + E.ΔAC, η + E.ΔAC, ?_, by linarith, ?_, World.counts_early ?_ ?_⟩
  · linarith [le_max_left (delays rho (goldilocksSleepyAdvert S).params.catchUp) (η - 1)]
  · rw [show 4 * (S.k + S.k) - 2 = 8 * S.k - 3 + 1 by omega, Nat.cast_add_one, add_one_mul]
    linarith [le_max_right (delays rho (goldilocksSleepyAdvert S).params.catchUp) (η - 1)]
  · change E.ΔAC < η + E.ΔAC
    linarith
  · change rho.point.SleepyIn (Today.watched S rho) (1 / 2) (η + E.ΔAC - E.ΔAC)
      (c + E.ΔAC - E.ΔAC) (4 * E.ΔAC + E.ΔAC) 0 rho.horizon
    rw [add_sub_cancel_right, add_sub_cancel_right, show 4 * E.ΔAC + E.ΔAC = 5 * E.ΔAC by ring]
    intro t t1 t2
    have := hK 0 le_rfl (by linarith) t t1 t2
    dsimp only at this
    rwa [sub_zero, max_eq_right t1] at this

/-- **What a ready user read before an outage stays.** -/
theorem persists_off {T b₀ b₁ : Time} (hc : Faithful S rho) (hF : ∀ hn, NoneAlone S rho hn)
    (h : Outage (goldilocksSleepyAdvert S) rho T b₀ b₁) :
    (reads rho).ProtectedReadyFrom (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed
      .confirmed T (b₁ + delays rho (goldilocksSleepyAdvert S).params.recovery) := by
  intro v hv t ht hz w hw
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have hΔ := E.ΔAC_pos
  have hk := S.two_le_k
  obtain ⟨hT, c, η, hcc, hη2, long, counts⟩ := outage_world h
  obtain ⟨⟨h0, -, h01, hb⟩, hnet, -, -⟩ := h
  change b₁ + ((9 : Nat) : Time) * E.ΔAC ≤ t at ht
  change t ≤ rho.horizon at hz
  push_cast at ht
  -- what the user is shown at time `T`
  have hTt : T ≤ t := by
    have := Int.mul_nonneg (Int.natCast_nonneg (4 * S.k + 2)) hΔ.le
    linarith
  have hcu : 0 ≤ delays rho (goldilocksSleepyAdvert S).params.catchUp :=
    Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le
  have hIT : (Consensus.reads rho).endCut T ≤ rho.events.length := Nat.findGreatest_le _
  have hIt : (Consensus.reads rho).endCut t ≤ rho.events.length := Nat.findGreatest_le _
  have hhT : rho.point.HonestAt v (rho.cutTime ((Consensus.reads rho).endCut T)) :=
    fun hf => hv.1 (rho.point.faultyAt_mono (cutTime_endCut_le S rho h0) hf)
  have hht : rho.point.HonestAt w (rho.cutTime ((Consensus.reads rho).endCut t)) :=
    fun hf => hw.1 (rho.point.faultyAt_mono (cutTime_endCut_le S rho (h0.trans hTt)) hf)
  obtain ⟨o, H⟩ := based (hn := hn) (c := c) (W := 4 * E.ΔAC) (η := η) hc (hF hn)
    le_rfl (.inr hη2)
  refine read_mono (hn := hn) hc hIT hIt hhT hht ?_
  rcases lt_or_ge T (time E 4) with h4 | h4
  · rw [show (⟨(outputAt S rho hn v ((Consensus.reads rho).endCut T)).root⟩ : Name S rho hn) = ⊥
      from Name.ext (early_root hc hIT hhT ((cutTime_endCut_le S rho h0).trans_lt h4))]
    exact bot_le
  rw [outputAt_end hc h0 hcu (hTt.trans hz) hv, outputAt_end hc (h0.trans hTt) hcu hz hw]
  obtain ⟨h1, h2, h3⟩ := owed (c := c) (W := 4 * E.ΔAC) (η := η) hc (by linarith)
    (by linarith [catch_up (rho := rho)])
  -- the steps in which the two users ask
  obtain ⟨T₀, hT₀⟩ := exists_within (E := E) h0
  have h5 := time_lt (h4.trans_lt hT₀.2)
  obtain ⟨T₀, rfl⟩ : ∃ q, T₀ = q + 1 := ⟨T₀ - 1, by omega⟩
  obtain ⟨i₀, R₀⟩ := asks_end (hn := hn) hc c (4 * E.ΔAC) η (by omega)
    (time_step (E := E) T₀ ▸ hT₀.1) hT₀.2 hv catch_up (hTt.trans hz)
  have hb₀ : time E (T₀ + (4 * S.k + 2)) ≤ b₀ := by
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
  obtain ⟨i₁, R₁⟩ := asks_end (hn := hn) hc c (4 * E.ΔAC) η (by omega) hT₁' hT₁.2 hw catch_up hz
  generalize hj₀ : (T₀ - 2) / 4 = j₀ at R₀
  generalize hj₁ : (T₁ - 2) / 4 = j at R₁
  have reach : ∀ q ≤ T₁, time E q ≤ rho.horizon := fun q hq => ((time_le hq).trans hT₁').trans hz
  -- the outage of the network is one of the chain
  have hη0 : 0 < η := by linarith
  have hsome := fun s => Finset.card_pos.1 (someone (hn := hn) hc c (4 * E.ΔAC) η s)
  obtain ⟨O, -⟩ := World.outageMapped (w := today S rho c (4 * E.ΔAC) η) S.k S.k (1 / 2) b₀ b₁
    le_rfl hη0 (by change 0 ≤ 4 * E.ΔAC; linarith) h1 h2 h3 hnet counts
      (fun _ _ => watched_same) (fun s _ => hsome s) long m e hk hme hek m1 e1
  have good : ∀ i < j, i < m ∨ e ≤ i → (run S rho hn c (4 * E.ΔAC) η).outcome.good i :=
    fun i hi h => (goodRead c (4 * E.ΔAC) η hc i (reach _ (by omega))).2.2
      (h.elim (fun h => O.before i h (reach _ (by omega)))
        fun h => O.after i h (reach _ (by omega)))
  have O' : (run S rho hn c (4 * E.ΔAC) η).outcome.Outage S.k S.k m e :=
    { before := fun i hi => good i (by omega) (.inl hi)
      last := (goodRead c (4 * E.ΔAC) η hc m (reach _ (by omega))).2.1
        (O.last (reach _ (by omega)))
      short := O.short
      binds := O.binds
      stayed := fun s h8 h9 x hx i h10 h11 =>
        ((goodRead c (4 * E.ΔAC) η hc i (reach _ (by omega))).1 6 le_rfl (reach _ (by omega))).ge
          (O.stayed s h8 h9 (reach _ (by omega)) x hx i h10 h11) }
  obtain ⟨_, hq⟩ := H.backed
  -- everybody votes for what the first user is shown, before the outage and after it
  have hC := H.shown R₀ fun i hi => good i (by omega) (.inl (by omega))
  obtain ⟨Z, hZ⟩ := exists_within (E := E) hc.valid.horizon_nonneg
  have h8 := time_lt ((reach _ le_rfl).trans_lt hZ.2)
  have few : ∀ s ≤ (Z - 3) / 4, _ := fun s hs => (World.outnumbered
    (fun _ => World.duty_votes h1) le_rfl hη0 counts (fun _ _ => watched_same) (s := s)
    ((time_le (E := E) (by omega : 4 * s + 2 ≤ Z - 1)).trans (by
      have := hZ.1
      rwa [show Z = Z - 1 + 1 by omega, time_step] at this)) (hsome s)).2
  have after := fun {q} (h9 : j₀ < q) (h10 : q ≤ j) => TodayCalls.outage_reads
    (params (E := E) S hn).two_le_k (params (E := E) S hn).two_le_c H.valid H.follows hq
      (N := (Z - 3) / 4) (no_more hc H.follows (hZ.2.trans_le (time_le (by omega))))
        (fun s hs => by
          have := few s hs
          rwa [← Set.ncard_coe_finset, ← Set.ncard_coe_finset] at this)
        (fun s => (someone (hn := hn) hc c (4 * E.ΔAC) η s).trans_eq (Set.ncard_coe_finset _).symm)
          O' (by change j₀ + S.k ≤ m; omega) hC h9 (by omega) (by omega)
            fun i h11 h12 => good i (by omega) (.inr h11)
  have onTime : (run S rho hn c (4 * E.ΔAC) η).outcome.onTime j := by
    have hz' : time E (4 * j + 2) ≤ rho.horizon := reach _ (by omega)
    refine onTimeRead hc hz' (World.onTime_of_prompt (w := today S rho c (4 * E.ΔAC) η) h1 h2 h3
      (by change 0 ≤ 4 * E.ΔAC; linarith) (World.prompt_of_psync hnet.2)
      (e1.trans (time_le (by omega))) ((Int.sub_lt_self _ one_pos).le.trans hz') hz'
        (World.outnumbered (fun _ => World.duty_votes h1) le_rfl hη0 counts
          (fun _ _ => watched_same) hz' (hsome j)).1)
  obtain ⟨a1, a2⟩ := after (by omega) le_rfl
  have a3 := (after (q := j - 1) (by omega) (by omega)).2
    (good _ (by omega) (.inr (by omega))).toOnTime
  exact R₁.shows H (by omega) onTime a1 ((a2 onTime).fits _ _ _ R₁.reader)
    (a3.counts w (R₁.reader.last (by omega)))

end Consensus.Layers.Slots.TodayRun
end
