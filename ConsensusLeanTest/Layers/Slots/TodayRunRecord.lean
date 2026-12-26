module
public import ConsensusLeanTest.Layers.Check.NodesRecord
public import ConsensusLeanTest.Layers.Slots.TodayRunShownHead
public import ConsensusLeanTest.Layers.Slots.TodayRunCheck
public import ConsensusLeanTest.Layers.Slots.TodayRunResults
import ConsensusLeanTest.Layers.Slots.TodayRunCalls
import ConsensusLeanTest.Layers.Slots.TodayRunGood
import ConsensusLeanTest.Layers.Slots.TodayRunOutput
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryProof
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Today's record is the record of the node here, with optimistic confirmation

Every call renews both records alike (`recordCalls` in `TodayRunCheck`), and so does every count
(`record_count_tick`). So at any cut between two calls today's `latestConfirmed` is the record that
`Optimistic/NodesOutput` gives to that moment (`record_at`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} [Ordered S rho hn]
  {c W η : Time} {v : V}

/-- The record of the node here at a moment. -/
noncomputable abbrev memoAt (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W η : Time) (v : V) (t i : Nat) :
    Name S rho hn :=
  Optimistic.Link.memo (run S rho hn c W η true) v t i

/-! ## Calls -/

/-- **One call renews the record as `recordCall` says**, unless the node refuses a block. -/
theorem recordIn_call {t i : Nat} {C : Name S rho hn} {a : TodayCalls.Call V (Name S rho hn)}
    (ha : ((run S rho hn c W η true).step v t)[i]? = some a)
    (hb : ∀ b, a = .block b → ¬ TodayCalls.Refuses (text S rho hn)
      ((run S rho hn c W η true).within v t i).known (t / 4) b) :
    Optimistic.recordIn (run S rho hn c W η true) v t C (i + 1) = recordCall (t + 1)
      ((run S rho hn c W η true).within v t i)
        (Optimistic.recordIn (run S rho hn c W η true) v t C i) a := by
  classical
  obtain ⟨a', -, ha', e⟩ := TodayCalls.within_succ (r := run S rho hn c W η true) (v := v) (t := t)
    (i := i) (List.getElem?_eq_some_iff.1 ha).1
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  by_cases hr : a = .restart
  · subst hr
    rw [record_restart]
    rcases Optimistic.Link.recordIn_succ (r := run S rho hn c W η true) v t C i with
      ⟨-, h⟩ | ⟨w, hw, -⟩
    · exact h
    · exfalso
      unfold Optimistic.confirmed at hw
      dsimp only at hw
      split at hw
      · next hc =>
        obtain ⟨b, h1, h2, -⟩ := hc.1
        exact h2 (Option.some.inj (h1.symm.trans ha))
      · cases hw
  -- the call is one after which the node checks
  have key : (Optimistic.confirmed (run S rho hn c W η true) v t i).map (·.block) =
      earlyOf true { ((run S rho hn c W η true).within v t i).take (t + 1) a with
        locks := ((run S rho hn c W η true).within v t i).locks } (t + 1) := by
    rw [earlyOf_on, ← e]
    unfold Optimistic.confirmed
    dsimp only
    by_cases hg : ((t + 1) % 4 = 1 ∨ (t + 1) % 4 = 2) ∧
        ((run S rho hn c W η true).within v t (i + 1)).Joined (t + 1)
    · rw [ite_eq_left ⟨⟨a, ha, hr, hb⟩, hg⟩, Option.map_map]
      refine (congrFun Option.map_id _).trans (.trans ?_ (ite_eq_left ?_).symm)
      · rfl
      · exact hg
    · rw [ite_eq_right fun h => hg h.2]
      refine .trans ?_ (ite_eq_right ?_).symm
      · rfl
      · exact hg
  unfold recordCall renewsTo
  rw [← key]
  dsimp only
  rw [← e]
  rcases Optimistic.Link.recordIn_succ (r := run S rho hn c W η true) v t C i with
    ⟨h1, h2⟩ | ⟨w, h1, h2⟩ <;> rw [h1, h2] <;> rfl

/-- The same for calls in a row. -/
theorem recordIn_calls {t : Nat} {C : Name S rho hn} :
    ∀ {l pre rest : List (TodayCalls.Call V (Name S rho hn))},
      (run S rho hn c W η true).step v t = pre ++ l ++ rest →
      (∀ n b, l[n]? = some (.block b) → ¬ TodayCalls.Refuses (text S rho hn)
        ((run S rho hn c W η true).within v t (pre.length + n)).known (t / 4) b) →
      Optimistic.recordIn (run S rho hn c W η true) v t C (pre.length + l.length) =
        recordCalls (t + 1) ((run S rho hn c W η true).within v t pre.length)
          (Optimistic.recordIn (run S rho hn c W η true) v t C pre.length) l
  | [], _, _, _, _ => rfl
  | a :: l, pre, rest, h, hb => by
    have ha : ((run S rho hn c W η true).step v t)[pre.length]? = some a := by
      rw [h, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have h1 := recordIn_call (C := C) ha fun b e => hb 0 b (by rw [e]; rfl)
    have h2 := recordIn_calls (C := C) (l := l) (pre := pre ++ [a]) (rest := rest)
      (by rw [h]; simp) fun n b hn' => by
        have := hb (n + 1) b hn'
        rwa [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 n]
    obtain ⟨a', -, ha', e⟩ := TodayCalls.within_succ (r := run S rho hn c W η true) (v := v)
      (t := t) (i := pre.length) (List.getElem?_eq_some_iff.1 ha).1
    obtain rfl := Option.some.inj (ha.symm.trans ha')
    rw [List.length_append, List.length_singleton, e, h1] at h2
    rw [List.length_cons, show pre.length + (l.length + 1) = pre.length + 1 + l.length by omega, h2]
    rfl

/-! ## The count -/

/-- **A node confirms the result of its count** exactly if today no lock is against it. The locks
that it writes with the result lie below it. -/
theorem count_confirms {n : NodeState (goldilocksNode (par E S hn))}
    {m : TodayCalls.State (protocol S rho hn c W η true)} {j : Nat} {t : Time}
    (hs : Sees S rho hn n.fg.toFrame m.known) (h : SameLocks c W η n (4 * j + 6) m)
    (hin : LocksIn rho true j n.ac) (ht : (par E S hn).slot t = j + 1)
    (hv : SameView j (countLook m j) (countView n.ac n.fg.toFrame j)) {R : TBlock E S hn}
    (hG : AC.getConfirmation (par E S hn) n.ac n.fg.toFrame j = some R) :
    (m.count j).Confirms j ⟨R.root⟩ ↔
      ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame t R := by
  have hres : resultOf n j = some (⟨R.root⟩ : Name S rho hn) := by
    unfold resultOf
    rw [hG]
    rfl
  rw [← fits_iff hs (by omega) h hin ht rfl (AC.deepest_mem hG).1.1, count_eq hs hv]
  have hw := write_some (m := m) (j := j) (c := c) (Y := W) (η := η)
    (note := ⟨(countLook m j).resolved, (countLook m j).all, resultOf n j⟩)
      (by rw [hres]; exact Option.some_ne_none _)
  constructor
  · rintro (⟨R', h1, -, h3⟩ | ⟨h1, -⟩)
    swap
    · exact absurd (hres.symm.trans h1) nofun
    intro x hx
    obtain ⟨y, ⟨hy, hl⟩, e⟩ := id hx
    refine h3 _ ⟨x.1, x.2, ?_, (congrArg (·.2.last) e) ▸ hl, rfl⟩
    exact hw.ge ⟨y, .inl ⟨hy, hl⟩, e⟩
  · refine fun hf => .inl ⟨_, hres, le_rfl, ?_⟩
    rintro _ ⟨i, L, hL, -, rfl⟩
    obtain ⟨⟨i', M⟩, hM | hM, e⟩ := hw.le hL
    · exact hf (i, L) ⟨(i', M), hM, e⟩
    · obtain ⟨-, R', h1, h2⟩ := newHere_mem (par E S hn).two_le_k hM.2
      obtain ⟨-, rfl⟩ := Prod.mk.inj e
      obtain rfl := Option.some.inj (hres.symm.trans h1)
      exact .inr ((highestUpTo_le _ _).trans h2)

/-- **A count renews both records alike.** Today's node counts slot `s` at cut `k`. -/
theorem record_count_tick (hc : Clean S rho true) {s k : Nat}
    {ℓ : ACLabel (goldilocksNode (params (E := E) S hn))}
    (hℓ : (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ)) (hcall : ℓ.call = .tick)
    (ht : (simTraceAt S rho hn).time k = time E (4 * s + 6))
    (h : Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) k) (4 * s + 6)
      (beforeAct S rho hn (on := true) c W η v (4 * s + 6)))
    (hrec : (⟨((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed⟩ :
      Name S rho hn) = memoAt S rho hn c W η v (4 * s + 5)
        ((run S rho hn c W η true).step v (4 * s + 5)).length) :
    callsOf S rho hn k = [] ∧
      (⟨((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac.latestConfirmed⟩ :
        Name S rho hn) = Optimistic.record (run S rho hn c W η true) v (4 * s + 6) := by
  classical
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hle : ∀ i < k, (simTraceAt S rho hn).time i ≤ (simTraceAt S rho hn).time k :=
    fun i hi => simTraceAt_time_mono S rho hn hc.valid hi.le
  have hsl : (par E S hn).slot ((simTraceAt S rho hn).time k) = s + 1 := by
    rw [ht, slot_time S hn]
    omega
  have hts : (simTraceAt S rho hn).time k =
      (par E S hn).ts ((s + 1 : Nat) : Int) + 2 * (par E S hn).Δ :=
    ht.trans ((congrArg _ (by ring)).trans (ts_time (E := E) S hn (s + 1) 2).symm)
  have hup := call_up S rho hn ⟨hc.valid, hc.signed⟩ ⟨_, hℓ⟩
  rw [ht] at hup
  have hup : (run S rho hn c W η true).up v (4 * s + 6) := hup
  have htimes : SameTimes c W η ((simTraceAt S rho hn).state (rho.ownKey v) k) _ :=
    ⟨h.seen.votes, h.seen.came, h.seen.since⟩
  have hjoin := joined_iff htimes hsl (by omega : (4 * s + 6) / 4 = s + 1)
  have hst := state_up hup
  have hcalls : callsOf S rho hn k = ℓ.emits.map (voteCall S rho hn ·.msg) := by
    unfold callsOf
    rw [hℓ.2]
    dsimp only
    rw [hcall]
    rfl
  have hres := call_result hc hℓ
  rw [hcall] at hres
  have hres : (((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).ac, ℓ.emits) =
    AC.acOnTick (par E S hn) _ _ _ _ := hres
  rcases onTick_cases (y := rho.ownKey v) (A := ((simTraceAt S rho hn).state (rho.ownKey v) k).ac)
    (Φ := ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame)
      (t := (simTraceAt S rho hn).time k) with ⟨e, hj⟩ | ⟨hj, ⟨h5, -⟩ | ⟨-, -, e⟩⟩
  · -- the node has not joined yet
    have hj : ¬ AC.joined (par E S hn) ((simTraceAt S rho hn).state (rho.ownKey v) k).ac
        ((simTraceAt S rho hn).time k) := by
      rcases hj with hj | hj
      · exact hj
      · exact absurd ⟨by rw [hsl]; exact hts, by omega⟩ hj.2
    obtain ⟨u1, u2⟩ := Prod.mk.inj (hres.trans e)
    have hst : (run S rho hn c W η true).state v (4 * s + 6) = _ :=
      hst.trans (ite_eq_right (mt hjoin.1 hj))
    refine ⟨by rw [hcalls, u2]; rfl, ?_⟩
    rw [u1, hrec]
    refine (Optimistic.Link.record_idle fun h => ?_).symm
    exact mt hjoin.1 hj (hst ▸ h.2.2)
  · rw [hsl, hts] at h5
    have hd : (0 : Time) < (par E S hn).Δ := E.ΔAC_pos
    linarith
  obtain ⟨u1, u2⟩ := Prod.mk.inj (hres.trans e)
  refine ⟨by rw [hcalls, u2]; rfl, ?_⟩
  rw [hsl, Nat.add_sub_cancel] at u1
  have hJ := hjoin.2 hj
  have hs := sees hc h0 hle hy h.known
  have hview := view_count (t := 4 * s + 6) (t' := 4 * s + 6) (holds_tick hc hℓ hcall ht hj)
    h.known htimes (by have := hJ.2; omega)
  have hin : LocksIn rho true s ((simTraceAt S rho hn).state (rho.ownKey v) k).ac :=
    (kept (hn := hn) hc (rho.ownKey v) k).locks s fun i hi ℓ' hℓ' ht' => by
      refine (hle i hi).trans_eq ht |>.lt_of_ne fun he => ?_
      obtain ⟨ℓ₂, h3, h4⟩ := restart_of_tick hc hℓ hcall hi ⟨_, hℓ'⟩ (he.trans ht.symm)
      cases Option.some.inj (hℓ'.2.symm.trans h3.2)
      cases ht'.symm.trans h4
  have hst : (run S rho hn c W η true).state v (4 * s + 6) =
      (beforeAct S rho hn c W η v (4 * s + 6)).count s := by
    rw [hst]
    unfold TodayCalls.State.act
    rw [ite_eq_left hJ, ite_eq_right (by omega), ite_eq_left (by omega)]
    exact congrArg _ (by omega)
  have hcount : (run S rho hn c W η true).up v (4 * s + 5 + 1) ∧ (4 * s + 5 + 1) % 4 = 2 ∧
      ((run S rho hn c W η true).state v (4 * s + 5 + 1)).Joined (4 * s + 5 + 1) :=
    ⟨hup, by omega, hst ▸ hJ⟩
  have hr : ((run S rho hn c W η true).state v (4 * s + 6)).result =
      resultOf ((simTraceAt S rho hn).state (rho.ownKey v) k) s := by rw [hst, count_eq hs hview]
  have hkn : ((run S rho hn c W η true).state v (4 * s + 6)).known =
      (beforeAct S rho hn (on := true) c W η v (4 * s + 6)).known := by rw [hst]; rfl
  rw [u1]
  cases hG : AC.getConfirmation (par E S hn) ((simTraceAt S rho hn).state (rho.ownKey v) k).ac
      ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame s with
  | none =>
    have : resultOf (rho := rho) ((simTraceAt S rho hn).state (rho.ownKey v) k) s = none := by
      unfold resultOf
      rw [hG]
      rfl
    rw [AC.updateConfirmation_latestConfirmed_of_none hG, hrec]
    exact (Optimistic.Link.record_none (hr.trans this)).symm
  | some R =>
    have : resultOf (rho := rho) ((simTraceAt S rho hn).state (rho.ownKey v) k) s =
        some ⟨R.root⟩ := by
      unfold resultOf
      rw [hG]
      rfl
    have hsome := Optimistic.Link.record_some hcount (hr.trans this)
    have hconf : ((run S rho hn c W η true).state v (4 * s + 6)).Confirms s ⟨R.root⟩ ↔
        ¬ AC.conflictsWithLock (par E S hn)
          ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.locks
            ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame
              ((simTraceAt S rho hn).time k) R := by
      rw [hst]
      exact count_confirms (c := c) (W := W) (η := η) hs h.locks hin hsl hview hG
    rw [show (4 * s + 5 + 1) / 4 - 1 = s by omega] at hsome
    by_cases hv : AC.conflictsWithLock (par E S hn)
        ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.locks
          ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame
            ((simTraceAt S rho hn).time k) R
    · rw [AC.updateConfirmation_latestConfirmed_of_veto hG hv, hrec]
      exact (hsome.2 (mt hconf.1 (not_not.2 hv))).symm
    · rw [AC.updateConfirmation_latestConfirmed_of_some hG hv]
      refine .trans ?_ (hsome.1 (hconf.2 hv)).symm
      exact (record_renewed hs _ (AC.deepest_mem hG).1.1).trans (by rw [hrec, ← hkn]; rfl)

/-! ## All calls -/

variable (S rho hn c W η) in
/-- Today's record at cut `k` is that of the node here after the calls of step `t + 1` until
then. -/
private def Same (v : V) (t k : Nat) : Prop :=
  (⟨((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed⟩ : Name S rho hn) =
    memoAt S rho hn c W η v t (upToCut S rho hn v (t + 1) k).length

/-- **The cuts of one step keep the records the same**, from a cut on that is not one of its
ticks. -/
private theorem same_cuts (hc : Clean S rho true) {t a b : Nat} (hab : a ≤ b)
    (hag : ∀ k, a ≤ k → k ≤ b → ¬ Between S rho hn (rho.ownKey v) k →
      Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) k) (t + 1)
        ((run S rho hn c W η true).within v t (upToCut S rho hn v (t + 1) k).length))
    (ha : ¬ Between S rho hn (rho.ownKey v) a) (h : Same S rho hn c W η v t a)
    (hin : ∀ j, a ≤ j → j < b → (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      InStep S rho hn v (t + 1) j)
    (hti : ∀ j ℓ, a ≤ j → j < b → (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ) →
      ℓ.call ≠ .tick) :
    ¬ Between S rho hn (rho.ownKey v) b → Same S rho hn c W η v t b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro hb
  rcases hab.lt_or_eq with hlt | rfl
  swap
  · exact h
  obtain ⟨b, rfl⟩ : ∃ q, b = q + 1 := ⟨b - 1, by omega⟩
  -- the calls of a cut are the next ones of the step
  have calls : ∀ {k k'}, k ≤ k' → ∀ l, upToCut S rho hn v (t + 1) k' =
      upToCut S rho hn v (t + 1) k ++ l →
        (∀ n b, l[n]? = some (.block b) → ¬ TodayCalls.Refuses (text S rho hn)
          ((run S rho hn c W η true).within v t
            ((upToCut S rho hn v (t + 1) k).length + n)).known (t / 4) b) →
          memoAt S rho hn c W η v t (upToCut S rho hn v (t + 1) k').length =
            recordCalls (t + 1) ((run S rho hn c W η true).within v t
              (upToCut S rho hn v (t + 1) k).length)
                (memoAt S rho hn c W η v t (upToCut S rho hn v (t + 1) k).length) l := by
    intro k k' _ l hl hr
    obtain ⟨rest, h1⟩ := step_prefix (c := c) (W := W) (η := η) (v := v) (t := t) (i := k') hc
    rw [hl] at h1
    rw [hl, List.length_append]
    exact recordIn_calls h1 hr
  by_cases hb' : Between S rho hn (rho.ownKey v) b
  · -- the chain part gets the block
    obtain ⟨j, B, rfl, hj⟩ := hb'
    obtain ⟨ℓ, hℓ, hℓb, -⟩ := accept_next hc hj
    have hj1 : a ≤ j := Nat.lt_succ_iff.1 ((Nat.lt_succ_iff.1 hlt).lt_of_ne
      fun e => ha ⟨j, B, e, hj⟩)
    have hj2 : ¬ Between S rho hn (rho.ownKey v) j := by
      rintro ⟨i, B', rfl, hi⟩
      obtain ⟨ℓ', hℓ', -⟩ := accept_next hc hi
      exact absurd (hj.2.symm.trans hℓ'.2) (by simp)
    have i1 := hin j hj1 (by omega) ⟨_, hj⟩
    have i2 := hin (j + 1) (by omega) (j + 1).lt_succ_self ⟨_, hℓ⟩
    have hno : ∀ B, (simTraceAt S rho hn).label (j + 1) ≠ some (.fg (.block B true)) :=
      fun B hB => absurd (hℓ.2.symm.trans hB) (by simp)
    have hA := hag j hj1 (by omega) hj2
    have hS := ih j (by omega) hj1 (fun k h1 h2 => hag k h1 (by omega))
      (fun i h1 h2 => hin i h1 (by omega)) (fun i ℓ h1 h2 => hti i ℓ h1 (by omega)) hj2
    refine (vote_block hc i1 hj hA).2.2.2.trans ?_
    rw [show _ = _ from hS]
    refine (calls (by omega : j ≤ j + 1 + 1) (.block ⟨B.root⟩ :: callsOf S rho hn (j + 1)) ?_
      fun n b hn' => ?_).symm
    · rw [upToCut_in i2, upToCut_in i1, took_accept hj.2, took_other hno, List.append_assoc]
      rfl
    · rcases n with _ | n
      · cases Option.some.inj hn'
        have := not_refuses hc i1 hj hA.known
        rwa [Nat.add_sub_cancel] at this
      · refine absurd (List.mem_of_getElem? (l := callsOf S rho hn (j + 1)) (i := n) hn')
          fun h => ?_
        unfold callsOf at h
        rw [hℓ.2] at h
        dsimp only at h
        rw [hℓb] at h
        obtain ⟨e, -, h⟩ := List.mem_map.1 h
        cases h
  have hab' : a ≤ b := Nat.lt_succ_iff.1 hlt
  have hA := hag b hab' b.le_succ hb'
  have hS := ih b b.lt_succ_self hab' (fun k h1 h2 => hag k h1 (by omega))
    (fun i h1 h2 => hin i h1 (by omega)) (fun i ℓ h1 h2 => hti i ℓ h1 (by omega)) hb'
  by_cases hx : (simTraceAt S rho hn).IsCall (rho.ownKey v) b
  swap
  · unfold Same at hS ⊢
    rw [upToCut_eq b.le_succ fun j h1 h2 hj => absurd ((by omega : j = b) ▸ hj) hx,
      Trace.state_succ_of_not _ fun l hl => hx ⟨l, hl⟩]
    exact hS
  have i1 := hin b hab' b.lt_succ_self hx
  have hno : ∀ B, ¬ (simTraceAt S rho hn).AcceptAt (rho.ownKey v) b B :=
    fun B hB => hb ⟨b, B, rfl, hB⟩
  refine (vote_other hc i1 hno (fun ℓ hℓ => ⟨hti b ℓ hab' b.lt_succ_self ⟨i1.1, hℓ⟩,
    fun B hB => hb' (between_of_block hc ⟨i1.1, hℓ⟩ hB)⟩) hA).2.2.2.trans ?_
  rw [show _ = _ from hS]
  refine (calls b.le_succ (callsOf S rho hn b) ?_ fun n b' hn' => ?_).symm
  · rw [upToCut_in i1, took_other fun B hB => hno B ⟨i1.1, hB⟩]
  · -- no call of this cut is a block
    refine absurd (List.mem_of_getElem? hn') fun h => ?_
    unfold callsOf at h
    split at h
    · next B hB => exact hno B ⟨i1.1, hB⟩
    · next ℓ hℓ =>
      obtain h | h := List.mem_append.1 h
      · split at h
        · cases List.mem_singleton.1 h
        · cases List.mem_singleton.1 h
        · cases h
      · obtain ⟨e, -, h⟩ := List.mem_map.1 h
        cases h
    · cases h

variable (S rho hn c W η) in
/-- The record of the node here before it acts at time `T`. -/
private noncomputable def recordPre (v : V) : Nat → Name S rho hn
  | 0 => ⊥
  | T + 1 => memoAt S rho hn c W η v T ((run S rho hn c W η true).step v T).length

/-- What holds before the tick of `T` holds at all cuts of step `T + 1`. -/
private theorem same_within (hc : Clean S rho true) {T : Nat}
    (hpre : ∀ a, (∀ j < a, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
        Before S rho hn (rho.ownKey v) T j) →
      (∀ j, a ≤ j → (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
        ¬ Before S rho hn (rho.ownKey v) T j) →
      (⟨((simTraceAt S rho hn).state (rho.ownKey v) a).ac.latestConfirmed⟩ : Name S rho hn) =
        recordPre S rho hn c W η v T)
    {b : Nat} (h1 : ∀ j < b, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      Before S rho hn (rho.ownKey v) (T + 1) j)
    (h2 : ∀ j, b ≤ j → (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      ¬ Before S rho hn (rho.ownKey v) T j)
    (h3 : ∀ j ℓ, (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ) → ℓ.call = .tick →
      (simTraceAt S rho hn).time j = time E T → j < b)
    (hb : ¬ Between S rho hn (rho.ownKey v) b) : Same S rho hn c W η v T b := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  obtain ⟨a, hab, a1, a2⟩ := exists_boundary hc T h2
  have base := hpre a a1 a2
  have pre := agree_pre (c := c) (W := W) (η := η) (v := v) hc (startAgrees S rho hn)
    (callsAgree S rho hn) T
  have agree : ∀ k, a ≤ k → k ≤ b → (∀ j ℓ, (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ) →
      ℓ.call = .tick → (simTraceAt S rho hn).time j = time E T → j < k) →
        ¬ Between S rho hn (rho.ownKey v) k →
          Agree c W η ((simTraceAt S rho hn).state (rho.ownKey v) k) (T + 1)
            ((run S rho hn c W η true).within v T (upToCut S rho hn v (T + 1) k).length) := by
    intro k hk hk' ht hk2
    rw [← fold_within hc]
    exact agree_within hc (callsAgree S rho hn) pre (fun j hj hcj => h1 j (hj.trans_le hk') hcj)
      (fun j hj hcj => a2 j (hk.trans hj) hcj) ht hk2
  -- a tick in the step is that of `T`
  have hticks : ∀ j ℓ, a ≤ j → j < b → (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ) →
      ℓ.call = .tick → (simTraceAt S rho hn).time j = time E T := by
    intro j ℓ hj1 hj2 hℓ ht
    obtain ⟨q, hq⟩ := tick_time hc hℓ ht
    have hr : ¬ (simTraceAt S rho hn).RestartAt (rho.ownKey v) j := by
      rintro ⟨ℓ', hℓ', hr⟩
      cases Option.some.inj (hℓ.2.symm.trans hℓ'.2)
      exact absurd (ht.symm.trans hr) nofun
    have q1 : time E q < time E (T + 1) :=
      hq ▸ (h1 j hj2 ⟨_, hℓ⟩).resolve_right fun h => hr h.2
    have q2 : ¬ time E q < time E T := fun h => a2 j hj1 ⟨_, hℓ⟩ (.inl (hq ▸ h))
    have q3 := time_lt q1
    have q4 : T ≤ q := by
      by_contra h
      exact q2 ((time_lt_succ q).trans_le (time_le (by omega)))
    rw [hq, show q = T by omega]
  by_cases hu : (run S rho hn c W η true).up v T
  · obtain ⟨j₀, ℓ₀, hℓ₀, ht₀, he₀⟩ := exists_tick (S := S) (hn := hn) hc hu.1 hu.2.1 hu.2.2
    have hb₀ := h3 j₀ ℓ₀ hℓ₀ ht₀ he₀
    have hbef := fun {j} => before_of_lt_tick (j := j) hc hℓ₀ ht₀ he₀
    have ha₀ : a ≤ j₀ := by
      by_contra h
      exact lt_irrefl _ ((hbef ⟨_, hℓ₀⟩).1 (a1 j₀ (not_le.1 h) ⟨_, hℓ₀⟩))
    have hst := state_same (y := rho.ownKey v) ha₀ fun j h h' hcj => a2 j h hcj ((hbef hcj).2 h')
    have hA := pre a a1 a2
    rw [← hst] at base hA
    have hin₀ : InStep S rho hn v (T + 1) j₀ := (inStep_iff hℓ₀.1).2
      ⟨fun h => lt_irrefl _ ((hbef ⟨_, hℓ₀⟩).1 h), h1 j₀ hb₀ ⟨_, hℓ₀⟩⟩
    have hup : upToCut S rho hn v (T + 1) (j₀ + 1) = callsOf S rho hn j₀ := by
      rw [upToCut_in hin₀, took_other fun B hB => absurd (hℓ₀.2.symm.trans hB) (by simp),
        upToCut_eq (Nat.zero_le j₀) fun j _ h hcj hi =>
          ((inStep_iff hi.1).1 hi).1 ((hbef hcj).2 h)]
      rfl
    have htick : Same S rho hn c W η v T (j₀ + 1) := by
      unfold Same
      rw [hup]
      by_cases hT : T % 4 = 2 ∧ 6 ≤ T
      · obtain ⟨s, rfl⟩ : ∃ s, T = 4 * s + 6 := ⟨T / 4 - 1, by omega⟩
        obtain ⟨e, h⟩ := record_count_tick hc hℓ₀ ht₀ he₀ hA base
        rw [e]
        exact h
      · -- the node does not count
        have hr : Optimistic.record (run S rho hn c W η true) v T =
            recordPre S rho hn c W η v T := by
          cases T with
          | zero => rfl
          | succ T =>
            refine Optimistic.Link.record_idle fun h => hT ⟨h.2.1, ?_⟩
            have := h.2.2.1
            omega
        refine ((vote_tick hc hℓ₀ ht₀ he₀ hA).2.2.2 hT).trans ?_
        obtain ⟨rest, h4⟩ := step_prefix (c := c) (W := W) (η := η) (v := v) (t := T)
          (i := j₀ + 1) hc
        rw [hup] at h4
        have h5 := recordIn_calls (c := c) (W := W) (η := η)
          (C := Optimistic.record (run S rho hn c W η true) v T) (pre := []) h4 fun n b hn' => by
            refine absurd (List.mem_of_getElem? hn') fun h => ?_
            rw [hℓ₀.2] at h
            dsimp only at h
            rw [ht₀] at h
            obtain ⟨e, -, h⟩ := List.mem_map.1 h
            cases h
        rw [List.length_nil, Nat.zero_add] at h5
        refine .trans ?_ h5.symm
        rw [base, ← hr, ← state_up hu]
        rfl
    refine same_cuts hc hb₀ (fun k h h' => agree k (by omega) h' fun j ℓ hℓ ht he => ?_) ?_ htick
      (fun j h h' hcj => (inStep_iff ?_).2 ⟨fun h'' => ?_, h1 j h' hcj⟩)
        (fun j ℓ h h' hℓ ht => ?_) hb
    · obtain rfl := tick_unique hc hℓ₀ ht₀ hℓ ht (he₀.trans he.symm)
      omega
    · rintro ⟨j, B, e, hj⟩
      obtain rfl : j₀ = j := by omega
      exact absurd (hℓ₀.2.symm.trans hj.2) (by simp)
    · obtain ⟨l, hl⟩ := hcj
      exact hl.1
    · have := (hbef hcj).1 h''
      omega
    · have he := hticks j ℓ (by omega) h' hℓ ht
      obtain rfl := tick_unique hc hℓ₀ ht₀ hℓ ht (he₀.trans he.symm)
      omega
  · have none : ∀ j ℓ, (simTraceAt S rho hn).CallAt (rho.ownKey v) j (.ac ℓ) → ℓ.call = .tick →
        (simTraceAt S rho hn).time j ≠ time E T := fun j ℓ hℓ _ he => by
      have hx := call_up S rho hn hv ⟨_, hℓ⟩
      rw [he] at hx
      exact hu hx
    have hup : upToCut S rho hn v (T + 1) a = [] := by
      rw [upToCut_eq (Nat.zero_le a) fun j _ h hcj hi =>
        ((inStep_iff hi.1).1 hi).1 (a1 j h hcj)]
      rfl
    refine same_cuts hc hab (fun k h h' => agree k h h' fun j ℓ hℓ ht he =>
      absurd he (none j ℓ hℓ ht)) (before_apart hc a1 a2) ?_ (fun j h h' hcj => (inStep_iff ?_).2
        ⟨a2 j h hcj, h1 j h' hcj⟩) (fun j ℓ h h' hℓ ht => none j ℓ hℓ ht (hticks j ℓ h h' hℓ ht))
          hb
    · unfold Same
      rw [hup, base]
      cases T with
      | zero => rfl
      | succ T => exact (Optimistic.Link.record_idle fun h => hu h.1).symm
    · obtain ⟨l, hl⟩ := hcj
      exact hl.1

/-- Before each tick the records are the same. -/
private theorem same_pre (hc : Clean S rho true) (T : Nat) : ∀ a,
    (∀ j < a, (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      Before S rho hn (rho.ownKey v) T j) →
    (∀ j, a ≤ j → (simTraceAt S rho hn).IsCall (rho.ownKey v) j →
      ¬ Before S rho hn (rho.ownKey v) T j) →
    (⟨((simTraceAt S rho hn).state (rho.ownKey v) a).ac.latestConfirmed⟩ : Name S rho hn) =
      recordPre S rho hn c W η v T := by
  induction T with
  | zero =>
    intro a h1 _
    rw [state_same (Nat.zero_le a) fun j _ hj hcj => ?_]
    · obtain ⟨f, e⟩ := ac_start (S := S) (rho := rho) (hn := hn) (y := rho.ownKey v)
      rw [e]
      rfl
    have h0 := simTraceAt_time_nonneg S rho hn hc.valid j
    have e0 : time E 0 = 0 := by simp [time]
    rcases h1 j hj hcj with h | ⟨h, hr⟩
    · exact absurd (h.trans_eq e0) (not_lt.2 h0)
    · obtain ⟨l, hl⟩ := hcj
      obtain ⟨u, hu, hu', -⟩ := (simTraceAt_goldilocksRun S rho hn
        ⟨hc.valid, hc.signed⟩).sleep_of_restart _ j
          (simTraceAt_call_honest S rho hn hc.valid hl) hr
      rw [h, e0] at hu'
      exact absurd hu' (not_lt.2 hu)
  | succ T ih =>
    intro a h1 h2
    have h := same_within hc ih h1 (fun j hj hcj hb => h2 j hj hcj hb.succ)
      (fun j ℓ hℓ _ he => by
        by_contra hj
        exact h2 j (not_lt.1 hj) ⟨_, hℓ⟩ (.inl (he ▸ time_lt_succ T))) (before_apart hc h1 h2)
    unfold Same at h
    rw [← step_eq (c := c) (W := W) (η := η) hc fun j hj hcj hi =>
      h2 j hj hcj ((inStep_iff hi.1).1 hi).2] at h
    exact h

/-- **Today's record is the record of the node here**, in every state that a user reads. -/
theorem record_at (hc : Clean S rho true) {t k i : Nat}
    (hR : ReadAt (S := S) (rho := rho) (hn := hn) c W η v t k i true) :
    (⟨((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed⟩ : Name S rho hn) =
      memoAt S rho hn c W η v t i := by
  rw [hR.calls]
  refine same_within hc (same_pre hc t) (fun j hj hcj => .inl (hR.early j hj hcj))
    (fun j hj hcj hb => ?_) (fun j ℓ hℓ hcall he => (hR.ticks j ℓ t hℓ hcall he).2 le_rfl) hR.apart
  exact hR.after j hj hcj hb

end Consensus.Layers.Slots.TodayRun
end
