module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay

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

/-- FG entries preserve the AC lock list. -/
theorem eventLog_fg_locks {y : V} {j : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : e ∈ eventLog r y j) {f} (hf : e.cut = .fg f) : e.acPost.locks = e.acPre.locks :=
  congrArg Prod.fst ((lockTrace_atCut y j).fg_eq he hf)

end Consensus.EpbsGoldilocks

end
