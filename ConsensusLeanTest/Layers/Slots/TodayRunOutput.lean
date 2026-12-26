module
public import ConsensusLeanTest.Layers.Slots.TodayRunObligations
public import ConsensusLeanTest.Layers.Slots.TodayRunResults
import ConsensusLeanTest.Layers.Slots.TodayRunCalls
import ConsensusLeanTest.Layers.Slots.TodayRunGood
import ConsensusLeanTest.Layers.Slots.TodayRunMessages
import ConsensusLeanTest.Layers.Slots.TodayRunSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What users see lies below something that the node confirmed

`outputsRead`, the proof of `OutputsRead`, and `output_root`: the root lies at or below the output.
Today's output is the common part of the head and the record, so it lies below the record, or it is
the root if the node does not have the record.

* **The record is genesis or the result of a count** (`recorded`), and that count found no lock
  against it. Only a count writes the record, since optimistic confirmation is off, and a restart
  keeps it.
* **Such a result is confirmed here** (`confirms_count`). The node here finds the same result
  (`count_eq`), no lock that it holds is against it (`conflicts_iff`), and its new locks bind no
  vote yet. A node that counts has not restarted since the slot began, so it was up. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-! ## The record -/

/-- **Slot `s` is counted at cut `j`** with result `R`, and no lock is against it. -/
structure Counts (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (y : Fin (Fintype.card V)) (j s : Nat) (R : TBlock E S hn) :
    Prop where
  tick : ∃ ℓ, (simTraceAt S rho hn).CallAt y j (.ac ℓ) ∧ ℓ.call = .tick
  time : (simTraceAt S rho hn).time j = TodayRun.time E (4 * s + 6)
  joined : AC.joined (par E S hn) ((simTraceAt S rho hn).state y j).ac
    ((simTraceAt S rho hn).time j)
  result : AC.getConfirmation (par E S hn) ((simTraceAt S rho hn).state y j).ac
    ((simTraceAt S rho hn).state y j).fg.toFrame s = some R
  free : ¬ AC.conflictsWithLock (par E S hn) ((simTraceAt S rho hn).state y j).ac.locks
    ((simTraceAt S rho hn).state y j).fg.toFrame ((simTraceAt S rho hn).time j) R

omit [DecidableEq V] in
/-- A vote leaves the record as it is. -/
private theorem tryVote_record (ho : S.optimistic = false) {y : Fin (par E S hn).n}
    {A : AC.ACState (par E S hn).n} {Φ : TFrame E S hn} {t : Time} :
    (AC.tryVote (par E S hn) y A Φ t).1.latestConfirmed = A.latestConfirmed := by
  refine AC.tryVote_ind (P := fun r => r.1.latestConfirmed = A.latestConfirmed) rfl
    (fun _ _ _ _ => AC.votePoint_latestConfirmed ..) fun _ _ _ _ => ?_
  rw [optimistic_off ho, AC.admitVote_state]
  exact AC.votePoint_latestConfirmed ..

/-- **Only a count changes the record**, and then to its result. -/
theorem record_step (hc : Clean S rho) (y : Fin (Fintype.card V)) (k : Nat) :
    ((simTraceAt S rho hn).state y (k + 1)).ac.latestConfirmed =
        ((simTraceAt S rho hn).state y k).ac.latestConfirmed ∨
      ∃ s R, Counts S rho hn y k s R ∧
        R.root = ((simTraceAt S rho hn).state y (k + 1)).ac.latestConfirmed := by
  by_cases hx : ∃ ℓ, (simTraceAt S rho hn).CallAt y k (.ac ℓ)
  swap
  · exact .inl (congrArg _ (ac_same hc fun ℓ hℓ => hx ⟨ℓ, hℓ⟩))
  obtain ⟨ℓ, hℓ⟩ := hx
  have h2 := congrArg Prod.fst (call_result hc hℓ)
  dsimp only at h2
  cases hcall : ℓ.call <;> rw [hcall] at h2
  case message x =>
    refine .inl ((congrArg _ h2).trans ?_)
    change (AC.tryVote _ y
      (AC.optimisticConfirmation _ (AC.admitVote _ _ _ x) _ _) _ _).1.latestConfirmed = _
    rw [optimistic_off hc.optimistic]
    exact (tryVote_record hc.optimistic).trans (by rw [AC.admitVote_state])
  case block B =>
    refine .inl ((congrArg _ h2).trans ?_)
    change (AC.tryVote _ y
      (AC.optimisticConfirmation _ (AC.blockReceipt _ _ _ B) _ _) _ _).1.latestConfirmed = _
    rw [optimistic_off hc.optimistic]
    exact tryVote_record hc.optimistic
  case proposal => exact .inl (congrArg _ h2)
  case toFG => exact .inl (congrArg _ h2)
  case restart => exact .inl (by rw [h2]; rfl)
  case tick =>
    have h2 : ((simTraceAt S rho hn).state y (k + 1)).ac = (AC.acOnTick _ _ _ _ _).1 := h2
    rcases onTick_cases (y := y) (A := ((simTraceAt S rho hn).state y k).ac)
      (Φ := ((simTraceAt S rho hn).state y k).fg.toFrame) (t := (simTraceAt S rho hn).time k) with
      ⟨e, -⟩ | ⟨hj, ⟨-, e⟩ | ⟨h3, h4, e⟩⟩
    · exact .inl (congrArg _ (h2.trans (congrArg Prod.fst e)))
    · exact .inl ((congrArg _ (h2.trans (congrArg Prod.fst e))).trans
        (tryVote_record hc.optimistic))
    obtain ⟨s, hs⟩ : ∃ s, (par E S hn).slot ((simTraceAt S rho hn).time k) = s + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by omega)
    have h2 := congrArg AC.ACState.latestConfirmed (h2.trans (congrArg Prod.fst e))
    rw [hs, Nat.add_sub_cancel] at h2
    dsimp only at h2
    cases hG : AC.getConfirmation (par E S hn) ((simTraceAt S rho hn).state y k).ac
        ((simTraceAt S rho hn).state y k).fg.toFrame s with
    | none => exact .inl (h2.trans (AC.updateConfirmation_latestConfirmed_of_none hG))
    | some R =>
      by_cases hv : AC.conflictsWithLock (par E S hn) ((simTraceAt S rho hn).state y k).ac.locks
        ((simTraceAt S rho hn).state y k).fg.toFrame ((simTraceAt S rho hn).time k) R
      · exact .inl (h2.trans (AC.updateConfirmation_latestConfirmed_of_veto hG hv))
      have h2 := h2.trans (AC.updateConfirmation_latestConfirmed_of_some hG hv)
      unfold AC.updateLatestConfirmed at h2
      split_ifs at h2
      · exact .inl h2
      refine .inr ⟨s, R, ⟨⟨ℓ, hℓ, hcall⟩, ?_, hj, hG, hv⟩, h2.symm⟩
      have := ts_time (E := E) S hn (s + 1) 2
      rw [hs] at h3
      exact h3.trans (this.trans (congrArg _ (by ring)))

/-- **After a count with a result the record extends it**, or the record is the result. -/
theorem record_count (hc : Clean S rho) {y : Fin (Fintype.card V)} {k s : Nat} {R : TBlock E S hn}
    (h : Counts S rho hn y k s R) :
    AC.AncR ((simTraceAt S rho hn).state y k).fg.toFrame R
        ((simTraceAt S rho hn).state y (k + 1)).ac.latestConfirmed ∨
      ((simTraceAt S rho hn).state y (k + 1)).ac.latestConfirmed = R.root := by
  obtain ⟨⟨ℓ, hℓ, hcall⟩, ht, hj, hG, hv⟩ := h
  have h2 := congrArg Prod.fst (call_result hc hℓ)
  rw [hcall] at h2
  have h2 : ((simTraceAt S rho hn).state y (k + 1)).ac = (AC.acOnTick _ _ _ _ _).1 := h2
  have hsl : (par E S hn).slot ((simTraceAt S rho hn).time k) = s + 1 := by
    rw [ht, slot_time S hn]
    omega
  have hts : (par E S hn).ts ((s + 1 : Nat) : Int) + 2 * (par E S hn).Δ =
      (simTraceAt S rho hn).time k :=
    (ts_time (E := E) S hn (s + 1) 2).trans ((congrArg _ (by ring)).trans ht.symm)
  rcases onTick_cases (y := y) (A := ((simTraceAt S rho hn).state y k).ac)
    (Φ := ((simTraceAt S rho hn).state y k).fg.toFrame) (t := (simTraceAt S rho hn).time k) with
    ⟨-, h3 | h3⟩ | ⟨-, ⟨h3, -⟩ | ⟨-, -, e⟩⟩
  · exact absurd hj h3
  · exact absurd ⟨by rw [hsl]; exact hts.symm, by omega⟩ h3.2
  · rw [hsl, ← hts] at h3
    have hd : (0 : Time) < (par E S hn).Δ := E.ΔAC_pos
    linarith
  have h2 := congrArg AC.ACState.latestConfirmed (h2.trans (congrArg Prod.fst e))
  rw [hsl, Nat.add_sub_cancel] at h2
  dsimp only at h2
  have h2 := h2.trans (AC.updateConfirmation_latestConfirmed_of_some hG hv)
  unfold AC.updateLatestConfirmed at h2
  split_ifs at h2 with h4
  · rw [h2]
    exact .inl h4
  · exact .inr h2

/-- **The record** is genesis or the result of a count. -/
theorem recorded (hc : Clean S rho) (y : Fin (Fintype.card V)) (k : Nat) :
    ((simTraceAt S rho hn).state y k).ac.latestConfirmed = S.genesisRoot ∨
      ∃ j < k, ∃ s R, Counts S rho hn y j s R ∧
        R.root = ((simTraceAt S rho hn).state y k).ac.latestConfirmed := by
  induction k with
  | zero =>
    obtain ⟨f, e⟩ := ac_start (S := S) (rho := rho) (hn := hn) (y := y)
    exact .inl (by rw [e]; rfl)
  | succ k ih =>
    rcases record_step hc y k with h | ⟨s, R, h, e⟩
    · rw [h]
      exact ih.imp_right fun ⟨j, hj, h⟩ => ⟨j, hj.trans k.lt_succ_self, h⟩
    · exact .inr ⟨k, k.lt_succ_self, s, R, h, e⟩

/-! ## A count -/

/-- After a count with a result a node here has trimmed all locks, old and new. -/
private theorem write_some [Ordered S rho hn] {c Y η : Time}
    {m : TodayCalls.State (protocol S rho hn c Y η)} {j : Nat}
    {note : Chain.Note V (Name S rho hn)} (h : note.result ≠ none) :
    Node.LockState.locks ((protocol S rho hn c Y η).keeper.write m.locks m.limits j note) =
      (fun x => (x.1, m.limits.pull x.2 x.2)) '' withNew m j note := ite_eq_right h

/-- **What a node here finds when today's node counts slot `s`**: the same result, and, if there is
one, the same locks against each block. And it was up for the whole slot. -/
theorem count_at [Ordered S rho hn] {c W η : Time} (hc : Clean S rho) {v : V} {j s : Nat}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ)) (hcall : ℓ.call = .tick)
    (ht : (simTraceAt S rho hn).time j = time E (4 * s + 6))
    (hj : AC.joined (par E S hn) ((simTraceAt S rho hn).state (rho.ownKey v) j).ac
      ((simTraceAt S rho hn).time j)) :
    let n := (simTraceAt S rho hn).state (rho.ownKey v) j
    let m := (run S rho hn c W η).state v (4 * s + 6)
    v ∈ (run S rho hn c W η).upTo s 6 ∧ m.result = resultOf n s ∧
      SameKnown (rho := rho) n m.known ∧
      ∀ R, AC.getConfirmation (par E S hn) n.ac n.fg.toFrame s = some R →
        ∀ C ∈ n.fg.toFrame.tree, ((∀ X ∈ (protocol S rho hn c W η).keeper.binds m.locks s,
          Chain.OneChain (⟨C.root⟩ : Name S rho hn) X) ↔
          ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame
            ((simTraceAt S rho hn).time j) C) := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid j
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hle : ∀ i < j, (simTraceAt S rho hn).time i ≤ (simTraceAt S rho hn).time j :=
    fun i hi => simTraceAt_time_mono S rho hn hc.valid hi.le
  have hbef := fun {i} => before_of_lt_tick (j := i) hc hℓ hcall ht
  have h := agree_pre (c := c) (W := W) (η := η) (v := v) hc (startAgrees S rho hn)
    (callsAgree S rho hn) (4 * s + 6) j (fun i hi hci => (hbef hci).2 hi)
    fun i hi hci hb => absurd ((hbef hci).1 hb) hi.not_gt
  have hup := call_up S rho hn hv ⟨_, hℓ⟩
  rw [ht] at hup
  have hsl : (par E S hn).slot ((simTraceAt S rho hn).time j) = s + 1 := by
    rw [ht, slot_time S hn]
    omega
  have hJ := (joined_iff ⟨h.seen.votes, h.seen.came, h.seen.since⟩ hsl
    (by omega : (4 * s + 6) / 4 = s + 1)).2 hj
  have hs := sees hc h0 hle hy h.known
  have hview := view_count (t := 4 * s + 6) (t' := 4 * s + 6) (holds_tick hc hℓ hcall ht hj) h.known
    ⟨h.seen.votes, h.seen.came, h.seen.since⟩ (by have := hJ.2; omega)
  have hin := (kept (hn := hn) hc (rho.ownKey v) j).locks s fun i hi ℓ' hℓ' ht' => by
    refine (hle i hi).trans_eq ht |>.lt_of_ne fun he => ?_
    obtain ⟨ℓ₂, h3, h4⟩ := restart_of_tick hc hℓ hcall hi ⟨_, hℓ'⟩ (he.trans ht.symm)
    cases Option.some.inj (hℓ'.2.symm.trans h3.2)
    cases ht'.symm.trans h4
  have hst : (run S rho hn c W η).state v (4 * s + 6) =
      (beforeAct S rho hn c W η v (4 * s + 6)).count s := by
    rw [state_up hup]
    unfold TodayCalls.State.act
    rw [ite_eq_left hJ, ite_eq_right (by omega), ite_eq_left (by omega)]
    exact congrArg _ (by omega)
  rw [count_eq hs hview] at hst
  -- no restart since the slot began
  have hno : ∀ t, 4 * s < t → t ≤ 4 * s + 6 → .restart ∉ (run S rho hn c W η).calls v t := by
    intro t h1 h2 h3
    obtain ⟨i, -, hi, hr⟩ := (mem_calls S rho hn).1 h3
    have hr := restart_of_callsOf hi.1 hr
    obtain ⟨ℓ', hℓ', -⟩ := id hr
    have h4 := hi.2
    rw [ite_eq_left hr] at h4
    have hij : i < j := (hbef ⟨_, hℓ'⟩).1 ((h4.2.trans (time_le h2)).lt_or_eq.imp_right
      fun h => ⟨h, hr⟩)
    have h5 := (restart_ge hc hr hij).trans ((joined_iff_restart hsl).1 hj)
    have h6 : (simTraceAt S rho hn).time i ≤ time E (4 * s) := WithBot.coe_le_coe.1 h5
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [time_step] at h4
    have := time_le (E := E) (by omega : 4 * s ≤ t)
    linarith [h4.1]
  have hups : ∀ d ≤ 6, (run S rho hn c W η).up v (4 * s + (6 - d)) := by
    intro d
    induction d with
    | zero => exact fun _ => hup
    | succ d ih =>
      intro hd
      by_contra h
      have ih := ih (by omega)
      rw [show 4 * s + (6 - d) = 4 * s + (6 - (d + 1)) + 1 by omega] at ih
      rcases (sleeps S rho hn c W η hc v _ h).2 with h' | ⟨l, h'⟩
      · exact h'.2 ih
      · exact hno (4 * s + (6 - (d + 1)) + 1) (by omega) (by omega) (by rw [h']; exact .head _)
  intro n m
  have hm : m = _ := hst
  refine ⟨⟨fun t h1 h2 => ?_, hno⟩, by rw [hm], by rw [hm]; exact h.known, fun R hG C hC => ?_⟩
  · have := hups (4 * s + 6 - t) (by omega)
    rwa [show 4 * s + (6 - (4 * s + 6 - t)) = t by omega] at this
  · have hres : resultOf n s = some (⟨R.root⟩ : Name S rho hn) := by
      unfold resultOf
      rw [hG]
      rfl
    rw [hm, ← conflicts_iff hs h.locks hin hsl rfl hC]
    dsimp only
    rw [hres]
    constructor
    · rintro h' M ⟨i, hi, hM⟩
      obtain ⟨x, ⟨hx, hl⟩, e⟩ := id hM
      refine h' _ ⟨M, ⟨i, hi, ?_, (congrArg (·.2.last) e) ▸ hl⟩, rfl⟩
      rw [write_some (Option.some_ne_none _)]
      exact ⟨x, .inl ⟨hx, hl⟩, e⟩
    · rintro h' _ ⟨M, ⟨i, hi, hM, -⟩, rfl⟩
      refine h' M ⟨i, hi, ?_⟩
      rw [write_some (Option.some_ne_none _)] at hM
      obtain ⟨x, hx | hx, e⟩ := hM
      · exact ⟨x, hx, e⟩
      · exact absurd ((congrArg Prod.fst e).symm.trans hx.1) hi.ne

/-- **A node confirms its result** if no lock is against it. -/
theorem confirms_count [Ordered S rho hn] {c W η : Time} (hc : Clean S rho) {v : V}
    {j s : Nat} {R : TBlock E S hn} (h : Counts S rho hn (rho.ownKey v) j s R) :
    (run S rho hn c W η).outcome.confirms v s ⟨R.root⟩ := by
  obtain ⟨⟨ℓ, hℓ, hcall⟩, ht, hj, hG, hnv⟩ := h
  obtain ⟨h1, h2, -, h3⟩ := count_at (c := c) (W := W) (η := η) hc hℓ hcall ht hj
  refine ⟨h1, .inl ⟨⟨R.root⟩, h2.trans ?_, le_rfl, (h3 R hG R (AC.deepest_mem hG).1.1).2 hnv⟩⟩
  unfold resultOf
  rw [hG]
  rfl

/-! ## The output -/

/-- The state that a user reads is that of today's trace at some cut. -/
private theorem read_at [Ordered S rho hn] (hc : Clean S rho) {v : V} {t : Time} (h0 : 0 ≤ t)
    (hh : rho.point.HonestAt v t) : ∃ k K,
      (Today.stateAt S rho v t hn).node = (simTraceAt S rho hn).state (rho.ownKey v) k ∧
        (∀ j < k, (simTraceAt S rho hn).time j ≤ t) ∧
          Sees S rho hn ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame K := by
  have hI : (reads rho).endCut t ≤ rho.events.length := Nat.findGreatest_le _
  have hbe : ∀ k < cutMap S rho hn ((reads rho).endCut t), (simTraceAt S rho hn).time k ≤ t :=
    fun k hk => (time_le_of_lt_cutMap S rho hn hc.valid hI hk).trans (cutTime_endCut_le S rho h0)
  obtain ⟨K, hK⟩ := exists_known (hn := hn) hc h0 hbe (mem_honest S rho hh)
  exact ⟨_, K, by rw [today_stateAt, simTraceAt_state_all S rho hn hc.valid v _ hI], hbe,
    sees hc h0 hbe (mem_honest S rho hh) hK⟩

/-- **What users see lies below something that the node confirmed**, or below its root. -/
theorem outputsRead : OutputsRead S rho hn := by
  intro _ c W η hc
  dsimp only
  intro v t h0 hz hh
  obtain ⟨k, K, hst, hbe, hs⟩ := read_at (hn := hn) hc h0 hh
  rw [hst]
  have hrec := recorded (hn := hn) hc (rho.ownKey v) k
  generalize (simTraceAt S rho hn).state (rho.ownKey v) k = n at *
  change (∃ s D, _ ∧ _ ∧ (⟨(AC.acConfirmed (par E S hn) n.ac n.fg.toFrame t).root⟩ :
    Name S rho hn) ≤ D) ∨ (⟨(AC.acConfirmed (par E S hn) n.ac n.fg.toFrame t).root⟩ :
    Name S rho hn) ≤ _
  have hF := hs.ok.rooted.1
  unfold AC.acConfirmed
  dsimp only
  cases hD : AC.deepest n.fg.toFrame _ with
  | none => exact .inr le_rfl
  | some X =>
    obtain ⟨hX, hXC, -⟩ := (AC.deepest_mem hD).1
    change (∃ s D, _ ∧ _ ∧ (⟨X.root⟩ : Name S rho hn) ≤ D) ∨ (⟨X.root⟩ : Name S rho hn) ≤ _
    cases hl : AC.lookup n.fg.toFrame n.ac.latestConfirmed with
    | none =>
      rw [hl] at hXC
      exact .inr ((hs.le X hX _ hF).2 hXC)
    | some C =>
      rw [hl] at hXC
      obtain ⟨hC, e⟩ := AC.lookup_eq_some hl
      have hle := (hs.le X hX C hC).2 hXC
      rcases hrec with h | ⟨j, hj, s, R, h, hR⟩
      · refine .inr (hle.trans ?_)
        rw [e, h]
        exact bot_le
      · refine .inl ⟨s, ⟨R.root⟩, h.time ▸ hbe j hj, confirms_count hc h, hle.trans_eq ?_⟩
        rw [e, hR]

/-- **What is finalized at a node is always shown**: the root of the node lies at or below its
output. So in the second case of `OutputsRead` the output is the root. -/
theorem output_root [Ordered S rho hn] (hc : Clean S rho) {v : V} {t : Time} (h0 : 0 ≤ t)
    (hh : rho.point.HonestAt v t) :
    let n := (Today.stateAt S rho v t hn).node
    let A := goldilocksNode (params (E := E) S hn)
    (⟨n.fg.F.root⟩ : Name S rho hn) ≤ ⟨(A.confirmed n.ac (Node.frame n) t).root⟩ := by
  dsimp only
  obtain ⟨k, K, hst, -, hs⟩ := read_at (hn := hn) hc h0 hh
  rw [hst]
  generalize (simTraceAt S rho hn).state (rho.ownKey v) k = n at *
  change _ ≤ (⟨(AC.acConfirmed (par E S hn) n.ac n.fg.toFrame t).root⟩ : Name S rho hn)
  unfold AC.acConfirmed
  dsimp only
  cases hD : AC.deepest n.fg.toFrame _ with
  | none => exact le_rfl
  | some X =>
    have hX := (AC.deepest_mem hD).1.1
    exact (hs.le _ hs.ok.rooted.1 X hX).2 (hs.ok.rooted.2 X hX)

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.outputsRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.outputsRead

/-- info: 'Consensus.Layers.Slots.TodayRun.output_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.output_root
end
