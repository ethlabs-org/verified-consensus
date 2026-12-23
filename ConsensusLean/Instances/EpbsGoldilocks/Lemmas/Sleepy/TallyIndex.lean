module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain

/-! # Indexed AC tallies

Reconcile the chronological call log with the tallies stored at event cuts. The same
log replay tracks locks, so consumers can trace a lock to its writer without replaying
the engine a second time. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

private def logLists {n : Nat} (a : State n) := (a.locks, a.tallies, a.blocks)

/-- A chronological log fragment tracks locks, tallies, and erased blocks: unlogged changes to other
AC fields, such as installing a block's declaration, do not break a link. -/
private abbrev LockTrace (sp : Goldilocks.AC.ACParams) :=
  LogChain sp (logLists (n := sp.n))

open Family CallLog in
private theorem lockTrace_atCut (y : V) (j : Nat) :
    LockTrace (params (Reads.atCut r y j)) (logLists (Reads.atCut r y j).node.ac)
      (eventLog r y j) (logLists (Reads.atCut r y (j + 1)).node.ac) :=
  (logChain_atCut (r := r) y j).read fun _ _ h => by
    simp only [bare, Prod.mk.injEq] at h
    simp only [logLists, h]

private theorem LockTrace.blocks_before {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : LockTrace sp a es b)
    (step : ∀ e ∈ es, (∀ x ∈ e.acPre.blocks, eraseBlock x.1 = x.1) →
      e.acPre.blocks ⊆ e.acPost.blocks ∧ ∀ x ∈ e.acPost.blocks, eraseBlock x.1 = x.1)
    (ha : ∀ x ∈ a.2.2, eraseBlock x.1 = x.1) {e : LogEntry sp} (he : e ∈ es) :
    a.2.2 ⊆ e.acPre.blocks ∧ ∀ x ∈ e.acPre.blocks, eraseBlock x.1 = x.1 := by
  induction h with
  | nil => cases he
  | @cons a f es ls hf _ _ ih =>
    have hb : a.2.2 = f.acPre.blocks := congrArg (fun z => z.2.2) hf
    rw [hb] at ha ⊢
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨List.Subset.refl _, ha⟩
    · obtain ⟨hkeep, hpost⟩ := step f (List.mem_cons_self ..) ha
      obtain ⟨hsub, hpre⟩ := ih (fun g hg => step g (List.mem_cons_of_mem _ hg)) hpost he
      exact ⟨fun _ hx => hsub (hkeep hx), hpre⟩

/-- The event-start AC block receipts survive into each logged call with their original stamps. -/
theorem blocks_before_entry (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : e ∈ eventLog r y j) :
    (Reads.atCut r y j).node.ac.blocks ⊆ (eraseState e.acPre).blocks := by
  let tr := lockTrace_atCut (r := r) y j
  obtain ⟨hsub, herased⟩ := tr.blocks_before (fun f hf hpre => by
    cases hc : f.cut with
    | fg g =>
      have hb : f.acPost.blocks = f.acPre.blocks :=
        congrArg (fun z => z.2.2) (tr.fg_eq hf hc)
      rw [hb]
      exact ⟨List.Subset.refl _, hpre⟩
    | ac ℓ =>
      obtain ⟨self, hr⟩ := eventLog_ac_step r hv hf hc
      by_cases hnr : ℓ.call ≠ .restart
      · obtain ⟨_, hkeep, hpost⟩ := AC.ob_step f.acPre ℓ.frame (evtTime r j) self ℓ.call hnr hpre
        rw [hr] at hkeep hpost
        exact ⟨fun _ hx => hkeep _ hx, fun x hx => (hpost x hx).1⟩
      · rw [not_ne_iff.mp hnr] at hr
        have hb : f.acPost.blocks = (eraseState f.acPre).blocks :=
          (congrArg (fun z => z.1.blocks) hr).symm
        rw [hb, AC.eraseState_blocks hpre]
        exact ⟨List.Subset.refl _, hpre⟩) (Family.blocks_erased hv y j) he
  rw [AC.eraseState_blocks herased]
  exact hsub

/-- Tallies prepended by a log entry, in the AC state's reverse chronological order. -/
def tallyDelta {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) : List (Tally sp.n) :=
  e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length)

theorem tallyDelta_eq {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) :
    tallyDelta e = e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length) := by
  rfl

private theorem LockTrace.tallies {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : LockTrace sp a es b)
    (step : ∀ e ∈ es, e.acPost.tallies = tallyDelta e ++ e.acPre.tallies) :
    b.2.1 = (es.reverse.flatMap tallyDelta) ++ a.2.1 := by
  induction h with
  | nil => rfl
  | @cons a e es ls he _ _ ih =>
    rw [ih (fun f hf => step f (List.mem_cons_of_mem _ hf)), List.reverse_cons,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    change es.reverse.flatMap tallyDelta ++ e.acPost.tallies = _
    rw [step e (List.mem_cons_self ..), congrArg (fun z => z.2.1) he]
    rfl

/-- Read every entry's newly prepended tallies in chronological order, both within and
across calls. The equality retains multiplicity, including repeated identical tallies. -/
theorem talliesAt_eq_eventLog (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    Reads.talliesAt r y j = (eventLog r y j).flatMap (fun e => (tallyDelta e).reverse) := by
  have tr := lockTrace_atCut (r := r) y j
  have step (e) (he : e ∈ eventLog r y j) :
      e.acPost.tallies = tallyDelta e ++ e.acPre.tallies := by
    suffices ∃ qs, e.acPost.tallies = qs ++ e.acPre.tallies by
      obtain ⟨qs, h⟩ := this
      unfold tallyDelta
      rw [h, List.length_append, Nat.add_sub_cancel, List.take_left]
    cases hc : e.cut with
    | fg f => exact ⟨[], congrArg (fun z => z.2.1) (tr.fg_eq he hc)⟩
    | ac ℓ =>
      obtain ⟨self, hr⟩ := eventLog_ac_step r hv he hc
      by_cases hn : ℓ.call = .restart
      · rw [hn] at hr
        exact ⟨[], (congrArg (fun z => z.1.tallies) hr).symm⟩
      · obtain ⟨_, qs, hq, -⟩ := AC.tallies_step e.acPre ℓ.frame (evtTime r j) self ℓ.call hn
        exact ⟨qs, (congrArg (fun z => z.1.tallies) hr).symm.trans hq⟩
  have h := tr.tallies step
  change (Reads.atCut r y (j + 1)).node.ac.tallies =
    (eventLog r y j).reverse.flatMap tallyDelta ++ (Reads.atCut r y j).node.ac.tallies at h
  unfold Reads.talliesAt
  dsimp only
  rw [h, List.length_append, Nat.add_sub_cancel, List.take_left]
  generalize eventLog r y j = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, ih]

/-- A tally at an event cut has an exact indexed writer, and every entry-new tally
appears at that cut. -/
theorem mem_talliesAt_iff (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} : q ∈ Reads.talliesAt r y j ↔
    ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
      (eventLog r y j)[p]? = some e ∧ q ∈ tallyDelta e := by
  rw [talliesAt_eq_eventLog hv]
  constructor
  · intro h
    obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
    exact ⟨p, e, hp, List.mem_reverse.mp hq⟩
  · rintro ⟨p, e, he, hq⟩
    exact List.mem_flatMap.mpr ⟨e, List.mem_of_getElem? he, List.mem_reverse.mpr hq⟩

theorem tallyDelta_ac {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {q : Tally (Fintype.card V)} (hq : q ∈ tallyDelta e) : ∃ ℓ, e.cut = .ac ℓ := by
  cases hc : e.cut with
  | ac ℓ => exact ⟨ℓ, rfl⟩
  | fg f =>
    have h : e.acPost.tallies = e.acPre.tallies :=
      congrArg (fun z => z.2.1) ((lockTrace_atCut y j).fg_eq (List.mem_of_getElem? he) hc)
    rw [tallyDelta_eq, h, Nat.sub_self, List.take_zero] at hq
    cases hq

/-- FG entries preserve the AC lock list. -/
theorem eventLog_fg_locks {y : V} {j : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : e ∈ eventLog r y j) {f} (hf : e.cut = .fg f) : e.acPost.locks = e.acPre.locks :=
  congrArg Prod.fst ((lockTrace_atCut y j).fg_eq he hf)

/-- Fold an indexed lock invariant forward through an event's call log: it holds at the
start of the event, before every entry, and at the end of the event. -/
theorem eventLog_locks_forward {y : V} {j : Nat} {P : Nat → List Lock → Prop}
    (h0 : P 0 (Reads.atCut r y j).node.ac.locks)
    (step : ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre.locks →
      P (p + 1) e.acPost.locks) :
    P (eventLog r y j).length (Reads.atCut r y (j + 1)).node.ac.locks ∧
      ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre.locks := by
  obtain ⟨hend, hall⟩ := (lockTrace_atCut y j).forward (P := fun p x => P p x.1) 0 h0
    fun p e he hp => by rw [Nat.zero_add] at hp ⊢; exact step p e he hp
  exact ⟨by rw [Nat.zero_add] at hend; exact hend,
    fun p e he => by have := hall p e he; rwa [Nat.zero_add] at this⟩

/-- The lock invariant also holds after a prefix of an awake tick's duties. The prefix
log can be empty, and its endpoint need not itself emit a log entry. -/
theorem tickPre_locks_forward {y : V} {j : Nat} {t : Time} {pre post : List Duty}
    (he : r.2.events[j]? = some (.tick y t)) (hw : r.1.awake y t = true)
    (hd : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post)
    {P : Nat → List Lock → Prop} (h0 : P 0 (Reads.atCut r y j).node.ac.locks)
    (step : ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre.locks →
      P (p + 1) e.acPost.locks) :
    ∃ p, P p (Family.tickPre r y j t pre).1.st.node.ac.locks := by
  let start : CallLog.EngineNode ep r.1 :=
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
      (Model.mempool r.2.inbox y t), (r.2.stateBefore j y).seen⟩
  let front := CallLog.runDutiesLog r.2 y start pre
  have hprefix : ∃ tail, eventLog r y j = front.2 ++ tail := by
    simp only [eventLog, he, ↓reduceIte, CallLog.tickLog, hw, hd]
    change ∃ tail, (CallLog.runDutiesLog r.2 y start (pre ++ post)).2 ++ _ = front.2 ++ tail
    dsimp only [front]
    unfold CallLog.runDutiesLog CallLog.foldLog
    rw [List.foldl_append]
    generalize (pre.foldl _ _) = acc
    have accum {α β γ : Type} (f : β → α → β × List γ) (xs : List α) (nd : β)
        (es : List γ) : ∃ res, (xs.foldl (fun (b : β × List γ) a =>
          let u := f b.1 a; (u.1, b.2 ++ u.2)) (nd, es)).2 = es ++ res := by
      induction xs generalizing nd es with
      | nil => exact ⟨[], (List.append_nil _).symm⟩
      | cons d ds ih =>
        obtain ⟨res, hres⟩ := ih (f nd d).1 (es ++ (f nd d).2)
        exact ⟨_, hres.trans (List.append_assoc ..)⟩
    obtain ⟨res, hres⟩ := accum (fun b d =>
      let u := CallLog.dutyStepLog r.2 y b.1 d
      ((u.1.1, b.2 ++ u.1.2), u.2)) post acc.1 acc.2
    suffices ∀ tail, ∃ rest, _ ++ tail = acc.2 ++ rest from this _
    intro tail
    exact ⟨res ++ tail, (congrArg (· ++ tail) hres).trans (List.append_assoc ..)⟩
  have hchain : LockTrace _ _ _ _ := (LogChain.duties (r := r) y start pre).read fun _ _ h => by
    simp only [bare, Prod.mk.injEq] at h
    simp only [logLists, h]
  have hend := (hchain.forward (P := fun p x => P p x.1) 0 h0
    fun p e hp hpre => by
      simp only [Nat.zero_add] at hpre ⊢
      apply step p e _ hpre
      obtain ⟨tail, htail⟩ := hprefix
      rw [htail, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).choose, hp]).1
  rw [Nat.zero_add, CallLog.runDutiesLog_state, ← Family.tickPre_eq] at hend
  exact ⟨_, hend⟩

end Consensus.EpbsGoldilocks

end
