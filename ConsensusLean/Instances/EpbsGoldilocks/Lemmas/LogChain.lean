module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Lemmas.Model.Objects

/-! # What links the entries of a node's call log

Consecutive entries of an event's call log agree on the AC fields in `bare`
(`logChain_atCut`): none of them changes without a logged AC call. A client reads the fields it
needs through `LogChain.read`. -/

public section

namespace Consensus.EpbsGoldilocks

open Family CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- The AC fields that the log's clients read. The block declarations are not among them: a block's
reception installs its declaration unlogged. -/
abbrev bare {n : Nat} (a : State n) := (a.heads, a.ptc, a.offers, a.restartTime, a.locks, a.tallies,
  a.blocks, a.envelopes, a.observations, a.voted)

/-- The entries `es` link `a` to `b`, as far as `f` reads the AC state: each entry starts where the
last one ended, and an FG entry changes nothing. -/
inductive LogChain {α : Type} (sp : Goldilocks.AC.ACParams) (f : State sp.n → α) :
    α → List (LogEntry sp) → α → Prop
  | nil (ls) : LogChain sp f ls [] ls
  | cons {a e es ls} : a = f e.acPre → (∀ g, e.cut = .fg g → f e.acPost = f e.acPre) →
      LogChain sp f (f e.acPost) es ls → LogChain sp f a (e :: es) ls

/-- Reading fewer fields. -/
theorem LogChain.read {α β : Type} {sp : Goldilocks.AC.ACParams} {f : State sp.n → α}
    {g : State sp.n → β} (hg : ∀ A B, f A = f B → g A = g B) {A B es}
    (h : LogChain sp f (f A) es (f B)) : LogChain sp g (g A) es (g B) := by
  generalize ha : f A = a at h
  generalize hb : f B = b at h
  induction h generalizing A with
  | nil => rw [hg A B (ha.trans hb.symm)]; exact .nil _
  | cons h hf _ ih => exact .cons (hg _ _ (ha.trans h)) (fun x hx => hg _ _ (hf x hx)) (ih rfl hb)

theorem LogChain.append {α : Type} {sp : Goldilocks.AC.ACParams} {f : State sp.n → α}
    {a b c} {es fs : List (LogEntry sp)}
    (left : LogChain sp f a es b) (right : LogChain sp f b fs c) :
    LogChain sp f a (es ++ fs) c := by
  induction left with
  | nil => exact right
  | cons he hfg _ ih => exact .cons he hfg (ih right)

variable {pub : Model.Public}

private theorem LogChain.call (L : Local ep pub) (o : Origin pub.n)
    (nd : Goldilocks.NodeState (epbsAC (params L)))
    (t : Time) (c : (epbsAC (params L)).Call) :
    let a := Goldilocks.Node.acCall L.key nd t c
    LogChain (params L) bare (bare L.node.ac) (entries L o (a.1, [a.2])) (bare a.1.ac) := by
  dsimp only [Goldilocks.Node.acCall, entries, List.map]
  exact .cons rfl (fun _ h => nomatch h) (.nil _)

private theorem LogChain.release (L : Local ep pub) :
    LogChain (params L) bare (bare L.node.ac) [] (bare (Family.release L).node.ac) := by
  unfold Family.release
  dsimp only
  split <;> exact .nil _

private theorem LogChain.fold {α β : Type} (state : β → Local ep pub) (start : β)
    (f : β → α → β × List (LogEntry (params (state start)))) (xs : List α)
    (hf : ∀ b a, LogChain (params (state start)) bare (bare (state b).node.ac) (f b a).2
      (bare (state (f b a).1).node.ac)) :
    LogChain (params (state start)) bare (bare (state start).node.ac) (foldLog f start xs).2
      (bare (state (foldLog f start xs).1).node.ac) := by
  unfold foldLog
  suffices ∀ (u : β × List (LogEntry (params (state start)))),
      LogChain (params (state start)) bare (bare (state start).node.ac) u.2
        (bare (state u.1).node.ac) →
      let out := xs.foldl (fun u a => let v := f u.1 a; (v.1, u.2 ++ v.2)) u
      LogChain (params (state start)) bare (bare (state start).node.ac) out.2
        (bare (state out.1).node.ac)
    from this _ (.nil _)
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih _ (hu.append (hf u.1 a))

private theorem LogChain.ingest (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    LogChain (params L) bare (bare L.node.ac) (ingestLog L o ds origin).2
      (bare (ingestLog L o ds origin).1.node.ac) :=
  ingestLog_ind (Q := fun U ℓ => LogChain (params L) bare (bare L.node.ac) ℓ (bare U.node.ac))
    (.nil _) (fun _ _ _ _ _ => .nil _) (fun _ _ => .nil _)
    (fun _ _ _ _ _ _ => .cons rfl (fun _ h => nomatch h) (.nil _))
    (fun _ _ _ _ _ _ _ => .cons rfl (fun _ _ => rfl) (.nil _))
    (fun _ _ _ _ hs _ _ _ => by
      rcases onBlock_cases hs with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h]
      · exact .cons rfl (fun _ _ => rfl) (.nil _)
      · dsimp only [entries, Goldilocks.Node.acCall, List.map]
        exact .cons rfl (fun _ _ => rfl) (.cons rfl (fun _ h => nomatch h) (.nil _)))

private theorem LogChain.retry (n : Nat) (L : Local ep pub) :
    LogChain (params L) bare (bare L.node.ac) (retryLog n L).2
      (bare (retryLog n L).1.node.ac) := by
  classical
  induction n generalizing L with
  | zero => exact .nil _
  | succ n ih =>
    rw [retryLog]
    split
    · exact .nil _
    · rename_i x _
      let S := {L with pending := L.pending.erase x}
      let A := ingestLog S x.1 x.2 (.retry x.1)
      exact (LogChain.ingest S x.1 x.2 _).append
        ((LogChain.release A.1).append (ih (Family.release A.1)))

private theorem LogChain.process (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    LogChain (params L) bare (bare L.node.ac) (processLog L o ds origin).2
      (bare (processLog L o ds origin).1.node.ac) := by
  unfold processLog
  exact LogChain.fold id (noteProposals L o.parts ds) _ o.parts.reverse fun U x =>
    let A := ingestLog U x ds origin
    let R := Family.release A.1
    (LogChain.ingest U x ds origin).append
      ((LogChain.release A.1).append (LogChain.retry R.pending.length R))

private theorem LogChain.own (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (d : Option Duty) :
    LogChain (params L) bare (bare L.node.ac) (recordOwnLog L o ds d).2
      (bare (recordOwnLog L o ds d).1.node.ac) :=
  recordOwnLog_ind
    (Q := fun U ℓ => LogChain (params L) bare (bare L.node.ac) ℓ (bare U.node.ac))
    (LogChain.ingest (noteProposals L [o] ds) o ds _)
    (fun U _ h => by simpa only [List.append_nil] using h.append (LogChain.release U))
    (fun k U _ h => h.append (LogChain.retry k U))

private theorem LogChain.act (L : Local ep pub) (d : Duty) :
    LogChain (params L) bare (bare L.node.ac) (actLog L d).2
      (bare (actLog L d).1.1.node.ac) := by
  classical
  cases d with
  | retry => exact LogChain.retry _ L
  | receive t =>
    exact LogChain.fold id {L with time := t, inbox := []} _ L.inbox
      (fun U x => LogChain.process U x.1 x.2 (.duty (.receive t)))
  | tick t => exact LogChain.call L (.duty (.tick t)) _ t .tick
  | release => exact LogChain.release L
  | offer s =>
    let trace (u : Local ep pub × List (Family.Candidate pub.n)) :=
      LogChain (params L) bare (bare L.node.ac) [] (bare u.1.node.ac)
    change trace (Family.act L (.offer s))
    unfold Family.act
    dsimp only
    split <;> exact .nil _
  | propose s =>
    simp only [actLog]
    split <;> dsimp [entries, Goldilocks.Node.acProposal, List.map] <;>
      exact .cons rfl (fun _ h => nomatch h) (.nil _)
  | attest =>
    let trace (u : (Local ep pub × List (Family.Candidate pub.n)) × List (LogEntry (params L))) :=
      LogChain (params L) bare (bare L.node.ac) u.2 (bare u.1.1.node.ac)
    change trace (actLog L .attest)
    unfold actLog
    dsimp only
    split
    · exact .nil _
    · split
      · dsimp [trace, entries, Goldilocks.Node.acToFG, List.map]
        exact .cons rfl (fun _ h => nomatch h) (.nil _)
      · split <;> dsimp [trace, entries, Goldilocks.Node.acToFG, List.map] <;>
          exact .cons rfl (fun _ h => nomatch h) (.cons rfl (fun _ _ => rfl) (.nil _))

set_option linter.unusedSectionVars false in
private theorem LogChain.releaseAll (y : V) (d : Option Duty)
    (nd : EngineNode ep r.1) (cs : List (Model.protoOf (epbsFamily ep) r.1).Object) :
    LogChain (params nd.st) bare (bare nd.st.node.ac) (releaseAllLog r.2 y d nd cs).2
      (bare (releaseAllLog r.2 y d nd cs).1.1.st.node.ac) := by
  induction cs generalizing nd with
  | nil => exact .nil _
  | cons c cs ih =>
    let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
        List (LogEntry (params nd.st))) :=
      LogChain (params nd.st) bare (bare nd.st.node.ac) u.2 (bare u.1.1.st.node.ac)
    change trace (releaseAllLog r.2 y d nd (c :: cs))
    rw [releaseAllLog]
    by_cases h : Model.releasable (P := Model.protoOf (epbsFamily ep) r.1) nd.seen c
    · simp only [h, ite_true]
      exact (LogChain.own nd.st c _ d).append
        (ih ⟨(recordOwnLog nd.st c (Model.digests r.2.hash c) d).1, nd.seen ++ [c]⟩)
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih nd

private theorem LogChain.duty (y : V) (nd : EngineNode ep r.1) (d : Duty) :
    LogChain (params nd.st) bare (bare nd.st.node.ac) (dutyStepLog r.2 y nd d).2
      (bare (dutyStepLog r.2 y nd d).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    LogChain (params nd.st) bare (bare nd.st.node.ac) u.2 (bare u.1.1.st.node.ac)
  change trace (dutyStepLog r.2 y nd d)
  unfold dutyStepLog
  dsimp only
  split
  · exact (LogChain.act nd.st d).append (LogChain.releaseAll (r := r) y (some d)
      ⟨(actLog nd.st d).1.1, nd.seen⟩ _)
  · exact .nil _

/-- The same for a list of duties. -/
theorem LogChain.duties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) :
    LogChain (params nd.st) bare (bare nd.st.node.ac) (runDutiesLog r.2 y nd ds).2
      (bare (runDutiesLog r.2 y nd ds).1.1.st.node.ac) :=
  LogChain.fold (fun b : EngineNode ep r.1 × List _ => b.1.st) (nd, []) _ ds
    (fun b d => LogChain.duty y b.1 d)

private theorem LogChain.tick (y : V) (nd : EngineNode ep r.1) (t : Time) :
    LogChain (params nd.st) bare (bare nd.st.node.ac) (tickLog r.2 nd y t).2
      (bare (tickLog r.2 nd y t).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    LogChain (params nd.st) bare (bare nd.st.node.ac) u.2 (bare u.1.1.st.node.ac)
  change trace (tickLog r.2 nd y t)
  unfold tickLog
  dsimp only
  split
  · let P := Model.protoOf (epbsFamily ep) r.1
    let start : EngineNode ep r.1 := ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
    let out := (runDutiesLog r.2 y start (P.duties t)).1.1
    exact (LogChain.duties (r := r) y start (P.duties t)).append
      (LogChain.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))
  · exact .nil _

private theorem LogChain.deliver (y : V) (nd : EngineNode ep r.1)
    (o : (Model.protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    LogChain (params nd.st) bare (bare nd.st.node.ac) (deliverLog r.2 nd y o t).2
      (bare (deliverLog r.2 nd y o t).1.1.st.node.ac) := by
  let P := Model.protoOf (epbsFamily ep) r.1
  let start : EngineNode ep r.1 := ⟨P.process nd.st o (Model.digests r.2.hash o), nd.seen ++ [o]⟩
  let out := (runDutiesLog r.2 y start (P.deliverDuties t)).1.1
  exact (LogChain.duties (r := r) y start (P.deliverDuties t)).append
    (LogChain.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))

/-- **An event's call log links the AC state at its cut to the one at the next.** -/
theorem logChain_atCut (y : V) (j : Nat) :
    LogChain (params (Reads.atCut r y j)) bare (bare (Reads.atCut r y j).node.ac)
      (eventLog r y j) (bare (Reads.atCut r y (j + 1)).node.ac) := by
  unfold Reads.atCut eventLog
  cases hev : r.2.events[j]? with
  | none =>
    have hlen := List.getElem?_eq_none_iff.mp hev
    have hst : r.2.stateBefore (j + 1) = r.2.stateBefore j := by
      unfold Model.Run.stateBefore
      rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
    rw [hst]
    exact .nil _
  | some ev =>
    rw [r.2.stateBefore_succ hev]
    cases ev with
    | tick v t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← tickLog_state]
        exact LogChain.tick (r := r) y _ t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _
    | deliver v o t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← deliverLog_state]
        exact LogChain.deliver (r := r) y _ o t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _
    | restart v t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← restartLog_state]
        dsimp [restartLog, entries, Goldilocks.Node.restart, List.map]
        exact .cons rfl (fun _ h => nomatch h) (.nil _)
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _

/-- An FG entry changes nothing. -/
theorem LogChain.fg_eq {α : Type} {sp : Goldilocks.AC.ACParams} {f : State sp.n → α}
    {a b} {es : List (LogEntry sp)} (h : LogChain sp f a es b)
    {e : LogEntry sp} (he : e ∈ es) {g} (hg : e.cut = .fg g) : f e.acPost = f e.acPre := by
  induction h with
  | nil => cases he
  | cons _ hfg _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact hfg _ hg
    · exact ih he

/-- Fold an indexed invariant of the fields forward along the entries, from index `q`. -/
theorem LogChain.forward {α : Type} {sp : Goldilocks.AC.ACParams} {f : State sp.n → α}
    {P : Nat → α → Prop} {a b} {es : List (LogEntry sp)} (h : LogChain sp f a es b)
    (q : Nat) (h0 : P q a)
    (step : ∀ p e, es[p]? = some e → P (q + p) (f e.acPre) → P (q + p + 1) (f e.acPost)) :
    P (q + es.length) b ∧ ∀ p e, es[p]? = some e → P (q + p) (f e.acPre) := by
  induction h generalizing q with
  | nil => exact ⟨h0, fun _ _ he => nomatch he⟩
  | @cons a e es ls hae _ _ ih =>
    have hpre : P q (f e.acPre) := by subst hae; exact h0
    have hq : ∀ p, q + 1 + p = q + (p + 1) := fun p => by omega
    obtain ⟨hend, hall⟩ := ih (q + 1) (step 0 e rfl hpre) fun p e' he' hp => by
      rw [hq p] at hp ⊢
      exact step (p + 1) e' he' hp
    refine ⟨by rw [List.length_cons, ← hq]; exact hend, fun p e' he' => ?_⟩
    cases p with
    | zero => cases he'; exact hpre
    | succ p => rw [← hq]; exact hall p e' he'

end Consensus.EpbsGoldilocks
