module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
import ConsensusLean.Lemmas.Model.Laws

/-!
# The logging fold and the events it logs

How `foldLog` unfolds, and which event, node and time a logged call or restart belongs to.
Everything here follows from the definitions in `Spec` and `Statements.NetService`.
-/

public section

namespace Consensus.EpbsGoldilocks

namespace CallLog

open Family

/-- A starting log is a prefix of the result. -/
theorem foldl_log_acc {α β γ : Type} (f : β → α → β × List γ) (xs : List α) (b : β)
    (acc : List γ) :
    xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2)) (b, acc) =
      ((foldLog f b xs).1, acc ++ (foldLog f b xs).2) := by
  induction xs generalizing b acc with
  | nil => simp [foldLog]
  | cons x xs ih =>
    simp only [foldLog, List.foldl_cons, List.nil_append] at ih ⊢
    rw [ih, ih (acc := (f b x).2)]
    simp

theorem foldLog_cons {α β γ : Type} (f : β → α → β × List γ) (b : β) (x : α) (xs : List α) :
    foldLog f b (x :: xs) =
      let a := f b x
      let z := foldLog f a.1 xs
      (z.1, a.2 ++ z.2) :=
  foldl_log_acc f xs (f b x).1 (f b x).2

/-- An invariant of the state, kept by every step, and a property of every entry it logs. -/
theorem foldLog_replay {α β γ : Type} (f : β → α → β × List γ) (P : β → Prop)
    (Q : γ → Prop) (start : β) (h0 : P start) (xs : List α)
    (hf : ∀ b a, a ∈ xs → P b → P (f b a).1 ∧ ∀ g ∈ (f b a).2, Q g) :
    P (foldLog f start xs).1 ∧ ∀ g ∈ (foldLog f start xs).2, Q g := by
  induction xs generalizing start with
  | nil => exact ⟨h0, fun _ h => by cases h⟩
  | cons a xs ih =>
    obtain ⟨h1, h2⟩ := hf start a List.mem_cons_self h0
    obtain ⟨h3, h4⟩ := ih _ h1 fun b a ha => hf b a (List.mem_cons_of_mem _ ha)
    rw [foldLog_cons]
    exact ⟨h3, fun g hg => (List.mem_append.mp hg).elim (h2 g) (h4 g)⟩

/-- What a step in the middle logs is in the log. -/
theorem mem_foldLog_middle {α β γ : Type} (f : β → α → β × List γ) (start : β)
    (pre post : List α) (d : α) {e : γ} (he : e ∈ (f (foldLog f start pre).1 d).2) :
    e ∈ (foldLog f start (pre ++ d :: post)).2 := by
  induction pre generalizing start with
  | nil => rw [List.nil_append, foldLog_cons]; exact List.mem_append_left _ he
  | cons a pre ih =>
    rw [foldLog_cons] at he
    rw [List.cons_append, foldLog_cons]
    exact List.mem_append_right _ (ih _ he)

section Duties

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)
  (y : V)

/-- The duties `d :: ds` run `d`, then `ds` from its end: what they release and log is `d`'s, then
the rest's. -/
theorem runDutiesLog_cons (nd : EngineNode ep E) (d : Duty) (ds : List Duty) :
    runDutiesLog ρ y nd (d :: ds) =
      let a := dutyStepLog ρ y nd d
      let b := runDutiesLog ρ y a.1.1 ds
      ((b.1.1, a.1.2 ++ b.1.2), a.2 ++ b.2) := by
  unfold runDutiesLog
  rw [foldLog_cons]
  dsimp only
  let f (n : EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) (d : Duty) :
      (EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) ×
        List (LogEntry (params nd.st)) :=
    let a := dutyStepLog ρ y n.1 d
    ((a.1.1, n.2 ++ a.1.2), a.2)
  have h (u : EngineNode ep E) (pre post : List (Model.protoOf (epbsFamily ep) E).Object) :
      foldLog f (u, pre ++ post) ds =
      let z := foldLog f (u, post) ds
      ((z.1.1, pre ++ z.1.2), z.2) := by
    induction ds generalizing u pre post with
    | nil => rfl
    | cons d ds ih => simp only [foldLog_cons, f, List.append_assoc, ih]
  simpa only [List.nil_append, List.append_nil] using
    congrArg (fun z => (z.1, (dutyStepLog ρ y nd d).2 ++ z.2))
      (h (dutyStepLog ρ y nd d).1.1 (dutyStepLog ρ y nd d).1.2 [])

end Duties

/-- **A property of the state and the log that every step of recording an own object keeps**: the
logging form of `Family.recordOwn_ind`. A release check logs nothing. -/
theorem recordOwnLog_ind {ep : EpbsParams} {p : Model.Public} {L : Family.Local ep p}
    {o : Wire.Object p.n} {ds : List (Wire.Item p.n × Nat)} {d : Option Duty}
    {Q : Family.Local ep p → List (LogEntry (Family.params L)) → Prop}
    (ingest : Q (ingestLog (Family.noteProposals L [o] ds) o ds (.own d o true)).1
      (ingestLog (Family.noteProposals L [o] ds) o ds (.own d o true)).2)
    (release : ∀ U ℓ, Q U ℓ → Q (Family.release U) ℓ)
    (retry : ∀ k U ℓ, Q U ℓ → Q (retryLog k U).1 (ℓ ++ (retryLog k U).2)) :
    Q (recordOwnLog L o ds d).1 (recordOwnLog L o ds d).2 := retry _ _ _ (release _ _ ingest)

theorem nodeOnBlock_logs {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B : Beacon sp.n)
    (hs : ¬ sp.toParams.slotOf t < B.slot) :
    ∃ acc, Goldilocks.Cut.fg (.block B acc) ∈ (Goldilocks.Node.onBlock k st t B).2 := by
  unfold Goldilocks.Node.onBlock
  simp only [hs, ↓reduceIte]
  split
  · exact ⟨false, List.mem_singleton_self _⟩
  · exact ⟨true, List.mem_cons_self⟩

end CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

theorem evtTime_of_getElem {k : Nat} {e} (he : r.2.events[k]? = some e) :
    evtTime r k = e.time := by
  simp only [evtTime, Model.Run.cutTime, he]

theorem evtTime_mono (hv : (epbsSystem ep V).Valid r) {k k' : Nat} (h : k ≤ k')
    (hk' : k' < r.2.events.length) : evtTime r k ≤ evtTime r k' :=
  ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono (k+1) (k'+1)
    (by omega) hk'

/-- The last restart of `y` up to `k` is one of its restarts up to `k`. -/
theorem lastRestart_some {y : V} {k : Nat} {w : Time} (h : lastRestart r y k = some w) :
    ∃ j ≤ k, RestartAt r y j ∧ evtTime r j = w := by
  classical
  unfold lastRestart at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hjr, hjR⟩ := List.mem_filter.mp (List.mem_of_getLast? hj)
  exact ⟨j, Nat.lt_succ_iff.mp (List.mem_range.mp hjr), of_decide_eq_true hjR, rfl⟩

end Consensus.EpbsGoldilocks
