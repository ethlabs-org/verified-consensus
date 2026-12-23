module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain

/-! # AC state fields along an event's call log

The chronological call log links each AC entry's pre-state to the previous entry's post-state on
the locks, tallies, blocks, HEAD pool, envelopes, restart time and voted guard. Unlogged node
changes do not touch these fields. Invariants of these fields fold forward through the log. This
is the trace of `Sleepy/TallyIndex` with more fields. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

private def logLists {n : Nat} (a : State n) :=
  (a.locks, a.tallies, a.blocks, a.heads, a.envelopes, a.restartTime, a.voted)

/-- A chronological log fragment tracks the selected durable fields: unlogged changes to other
AC fields do not break a link. -/
private abbrev ACTrace (sp : Goldilocks.AC.ACParams) :=
  LogChain sp (logLists (n := sp.n))

open Family CallLog in
private theorem acTrace_atCut (y : V) (j : Nat) :
    ACTrace (params (Reads.atCut r y j)) (logLists (Reads.atCut r y j).node.ac)
      (eventLog r y j) (logLists (Reads.atCut r y (j + 1)).node.ac) :=
  (logChain_atCut (r := r) y j).read fun _ _ h => by
    simp only [bare, Prod.mk.injEq] at h
    simp only [logLists, h]

private theorem ACTrace.forward {sp : Goldilocks.AC.ACParams} {P : Nat → State sp.n → Prop}
    (hP : ∀ q A B, logLists A = logLists B → P q A → P q B)
    {a b} {es : List (LogEntry sp)} (h : ACTrace sp a es b) (q : Nat) {A₀ : State sp.n}
    (hA₀ : logLists A₀ = a) (h0 : P q A₀)
    (step : ∀ p e, es[p]? = some e → P (q + p) e.acPre → P (q + p + 1) e.acPost) :
    (∀ B, logLists B = b → P (q + es.length) B) ∧
      ∀ p e, es[p]? = some e → P (q + p) e.acPre := by
  induction h generalizing q A₀ with
  | nil => exact ⟨fun B hB => hP q A₀ B (hA₀.trans hB.symm) h0, fun _ _ he => nomatch he⟩
  | @cons a e es ls hae _ _ ih =>
    have hpre : P q e.acPre := hP q A₀ e.acPre (hA₀.trans hae) h0
    have hq : ∀ p, q + 1 + p = q + (p + 1) := fun p => by omega
    have h1 : P (q + 1) e.acPost := by simpa using step 0 e rfl (by simpa using hpre)
    obtain ⟨hend, hall⟩ := ih (q + 1) rfl h1 fun p e' he' hp => by
      rw [hq p] at hp ⊢
      exact step (p + 1) e' he' hp
    refine ⟨fun B hB => by rw [List.length_cons, ← hq]; exact hend B hB, fun p e' he' => ?_⟩
    cases p with
    | zero => cases he'; simpa using hpre
    | succ p => rw [← hq]; exact hall p e' he'

/-- **An FG entry keeps the tracked AC fields.** -/
theorem eventLog_fg_fields {y : V} {j : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : e ∈ eventLog r y j) {f} (hf : e.cut = .fg f) :
    e.acPost.locks = e.acPre.locks ∧ e.acPost.heads = e.acPre.heads ∧
      e.acPost.blocks = e.acPre.blocks ∧ e.acPost.envelopes = e.acPre.envelopes ∧
      e.acPost.restartTime = e.acPre.restartTime := by
  have h := (acTrace_atCut (r := r) y j).fg_eq he hf
  simp only [logLists, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **Fold an invariant of the tracked AC fields forward through an event's call log**: it holds
before every entry when it holds at the start of the event and each entry carries it from its
pre-state to its post-state. -/
theorem eventLog_ac_forward {y : V} {j : Nat}
    {P : Nat → State (Family.params (Reads.atCut r y j)).n → Prop}
    (hP : ∀ q (A B : State (Family.params (Reads.atCut r y j)).n), A.locks = B.locks →
      A.tallies = B.tallies → A.blocks = B.blocks → A.heads = B.heads →
      A.envelopes = B.envelopes → A.restartTime = B.restartTime → P q A → P q B)
    (h0 : P 0 (Reads.atCut r y j).node.ac)
    (step : ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre → P (p + 1) e.acPost) :
    P (eventLog r y j).length (Reads.atCut r y (j + 1)).node.ac ∧
      ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre := by
  have hP' : ∀ q (A B : State (Family.params (Reads.atCut r y j)).n),
      logLists A = logLists B → P q A → P q B := by
    intro q A B h
    simp only [logLists, Prod.mk.injEq] at h
    exact hP q A B h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
  obtain ⟨hend, hall⟩ := (acTrace_atCut (r := r) y j).forward hP' 0 rfl h0
    fun p e he hp => by rw [Nat.zero_add] at hp ⊢; exact step p e he hp
  exact ⟨by rw [Nat.zero_add] at hend; exact hend _ rfl,
    fun p e he => by have := hall p e he; rwa [Nat.zero_add] at this⟩

end Consensus.EpbsGoldilocks

end
