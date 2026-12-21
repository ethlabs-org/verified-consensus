module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Lemmas.Model.EventInd
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # One induction over an ePBS event

An engine event of a node is a ladder of folds: a delivery or a tick runs duties, a duty acts and
releases candidates, a release records the object, and a receive or retry duty processes queued
objects part by part. An invariant is carried up this ladder once, here.

* **Engine steps** (`EventInd`). The invariant sees the node, the objects released, the calls made
  and the candidates still to be released. It is proved for recording a candidate, for skipping one
  that is refused, for a duty and for the gossip.
* **Handler steps** (`Steps`). An invariant of the local state and the calls made is proved for
  `noteProposals`, `ingest`, `release` and a few updates of single fields. It then holds after
  `retry`, `process`, `recordOwn` and every duty, so it is an `EventInd` (`Steps.eventInd`), and it
  holds from cut to cut (`Steps.next_cut`).

No proof here opens `ingest`: how an object is handled is the client's obligation. -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

/-! ## Engine steps -/

section Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V}

/-- The calls of the ePBS operations. A delivery only queues, so `process` makes none. -/
noncomputable def stepCalls (L₀ : Local ep (Model.pubOf E)) :
    Model.StepCalls (Model.protoOf (epbsFamily ep) E) (LogEntry (params L₀)) where
  record L o ds d := (recordOwnLog L o ds d).2
  act L d := (actLog L d).2
  process _ _ _ := []
  restore k L t := entries L .restart (Goldilocks.Node.restart k L.node t)

section Fields

variable (L₀ L : Local ep (Model.pubOf E))

@[simp] theorem stepCalls_record (o ds d) :
    (stepCalls (E := E) L₀).record L o ds d = (recordOwnLog L o ds d).2 := by rfl

@[simp] theorem stepCalls_act (d) : (stepCalls (E := E) L₀).act L d = (actLog L d).2 := by rfl

@[simp] theorem stepCalls_process (o ds) : (stepCalls (E := E) L₀).process L o ds = [] := by rfl

@[simp] theorem stepCalls_restore (k t) : (stepCalls (E := E) L₀).restore k L t =
    entries L .restart (Goldilocks.Node.restart k L.node t) := by rfl

end Fields

variable (ρ : Model.Run (epbsFamily ep) E) (y : V) (L₀ : Local ep (Model.pubOf E))

theorem releaseAllLog_calls (d : Option Duty) : ∀ (nd : EngineNode ep E) cs,
    (releaseAllLog ρ y d nd cs).2 = ρ.releaseCalls (stepCalls L₀) d nd cs := by
  intro nd cs
  induction cs generalizing nd with
  | nil => exact (ρ.releaseCalls_nil (stepCalls L₀) d nd).symm
  | cons c cs ih =>
    refine Eq.trans ?_ (ρ.releaseCalls_cons (stepCalls L₀) d nd c cs).symm
    unfold releaseAllLog
    dsimp only
    split
    · erw [ih, recordOwnLog_state]; rfl
    · exact ih nd

theorem dutyStepLog_calls (nd : EngineNode ep E) (d : Duty) :
    (dutyStepLog ρ y nd d).2 = ρ.dutyCalls (stepCalls L₀) y nd d := by
  refine Eq.trans ?_ (ρ.dutyCalls_eq (stepCalls L₀) y nd d).symm
  unfold dutyStepLog
  dsimp only
  split
  · erw [releaseAllLog_calls ρ y L₀, actLog_state]; rfl
  · rfl

theorem runDutiesLog_calls (nd : EngineNode ep E) (ds : List Duty) :
    (runDutiesLog ρ y nd ds).2 = ρ.dutiesCalls (stepCalls L₀) y nd ds := by
  unfold runDutiesLog foldLog
  suffices ∀ (ds : List Duty) (nd : EngineNode ep E) R (ℓ : List (LogEntry (params L₀))),
      (ds.foldl (fun (r : (EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) ×
          List (LogEntry (params L₀))) d =>
        let u := (fun (r : EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) d =>
          let u := dutyStepLog ρ y r.1 d
          ((u.1.1, r.2 ++ u.1.2), u.2)) r.1 d
        (u.1, r.2 ++ u.2)) ((nd, R), ℓ)).2 = ℓ ++ ρ.dutiesCalls (stepCalls L₀) y nd ds by
    simpa using this ds nd [] []
  intro ds
  induction ds with
  | nil =>
    intro nd R ℓ
    exact (List.append_nil ℓ).symm.trans
      (congrArg (ℓ ++ ·) (ρ.dutiesCalls_nil (stepCalls L₀) y nd).symm)
  | cons d ds ih =>
    intro nd R ℓ
    rw [List.foldl_cons]
    refine (ih _ _ _).trans ?_
    simp only [dutyStepLog_state, dutyStepLog_calls ρ y L₀, List.append_assoc]
    exact congrArg (ℓ ++ ·) (ρ.dutiesCalls_cons (stepCalls L₀) y nd d ds).symm

theorem tickLog_calls (nd : EngineNode ep E) (t : Time) :
    (tickLog ρ nd y t).2 = ρ.tickCalls (stepCalls L₀) y nd t := by
  refine Eq.trans ?_ (ρ.tickCalls_eq (stepCalls L₀) y nd t).symm
  unfold tickLog
  dsimp only
  split
  · refine Eq.trans ?_ (ρ.turnCalls_eq (stepCalls L₀) y _ _ t).symm
    dsimp only
    erw [releaseAllLog_calls ρ y L₀, runDutiesLog_calls ρ y L₀, runDutiesLog_state]
    rfl
  · rfl

theorem deliverLog_calls (nd : EngineNode ep E) (o) (t : Time) :
    (deliverLog ρ nd y o t).2 = ρ.deliverCalls (stepCalls L₀) y nd o t := by
  refine Eq.trans ?_ (ρ.deliverCalls_eq (stepCalls L₀) y nd o t).symm
  refine Eq.trans ?_ (ρ.turnCalls_eq (stepCalls L₀) y _ _ t).symm
  unfold deliverLog
  dsimp only
  erw [releaseAllLog_calls ρ y L₀, runDutiesLog_calls ρ y L₀, runDutiesLog_state]
  rfl

/-- The engine induction for ePBS, with the obligations stated on the logged operations. -/
theorem eventInd_of_log {ρ : Model.Run (epbsFamily ep) E} {y : V}
    {L₀ : Local ep (Model.pubOf E)}
    {Due : (Model.protoOf (epbsFamily ep) E).Duty → Prop}
    {J : EngineNode ep E → List (Model.protoOf (epbsFamily ep) E).Object →
      List (LogEntry (params L₀)) → List (Model.protoOf (epbsFamily ep) E).Object → Prop}
    (record : ∀ nd R ℓ c cs d, Model.Accepts (Model.protoOf (epbsFamily ep) E) nd.seen c →
      J nd R ℓ (c :: cs) → J ⟨(recordOwnLog nd.st c
      (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c) d).1, nd.seen ++ [c]⟩
      (R ++ [c]) (ℓ ++ (recordOwnLog nd.st c
        (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c) d).2) cs)
    (skip : ∀ nd R ℓ c cs, ¬ Model.Accepts (Model.protoOf (epbsFamily ep) E) nd.seen c →
      J nd R ℓ (c :: cs) → J nd R ℓ cs)
    (act : ∀ nd R ℓ d, Due d → ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).role d) →
      J nd R ℓ [] → J ⟨(actLog nd.st d).1.1, nd.seen⟩ R (ℓ ++ (actLog nd.st d).2)
        (ρ.signedCandidate y d (actLog nd.st d).1.2))
    (gossip : ∀ nd R ℓ t, J nd R ℓ [] →
      J nd R ℓ (Model.gossipCandidates (Model.protoOf (epbsFamily ep) E) nd.st t)) :
    ρ.EventInd (stepCalls L₀) y Due J where
  record nd R ℓ c cs d ha hJ :=
    cast (congrArg (fun L => J ⟨L, nd.seen ++ [c]⟩ (R ++ [c]) _ cs) (recordOwnLog_state _ _ _ _)) <|
      record nd R ℓ c cs d ha hJ
  skip := skip
  act nd R ℓ d hD hd hJ :=
    cast (congrArg (fun x : _ × _ => J ⟨x.1, nd.seen⟩ R _ (ρ.signedCandidate y d x.2))
      (actLog_state _ _)) <| act nd R ℓ d hD hd hJ
  gossip := gossip

end Engine

/-! ## Handler steps -/

section Handler

variable {ep : EpbsParams} {p : Model.Public}

open Classical in
/-- Each handler step keeps `I`, a property of the local state and of the calls made since `L₀`.
`Ok o ds` is what a client needs of an object and the digests it comes with. -/
structure Steps (L₀ : Local ep p) (Ok : Object p.n → List (Item p.n × Nat) → Prop)
    (I : Local ep p → List (LogEntry (params L₀)) → Prop) : Prop where
  note : ∀ L ℓ os ds, I L ℓ → I (noteProposals L os ds) ℓ
  ingest : ∀ L ℓ o ds origin, Ok o ds → I L ℓ →
    I (ingestLog L o ds origin).1 (ℓ ++ (ingestLog L o ds origin).2)
  release : ∀ L ℓ, I L ℓ → I (release L) ℓ
  /-- A retry takes an entry from the queue. -/
  pop : ∀ L ℓ e, I L ℓ → I {L with pending := L.pending.erase e} ℓ
  /-- A receive duty sets the clock and takes the inbox. -/
  take : ∀ L ℓ t, I L ℓ → I {L with time := t, inbox := []} ℓ
  /-- A draining duty empties the outbox and the forwards. -/
  drain : ∀ L ℓ, I L ℓ → I {L with outbox := [], forwards := []} ℓ
  /-- The duties that handle no object. -/
  own : ∀ L ℓ d, (∀ t, d ≠ .receive t) → d ≠ .retry → I L ℓ →
    I (actLog L d).1.1 (ℓ ++ (actLog L d).2)

/-- The invariant gives `Ok` for every queued object. -/
structure Supplies {L₀ : Local ep p} (Ok : Object p.n → List (Item p.n × Nat) → Prop)
    (I : Local ep p → List (LogEntry (params L₀)) → Prop) : Prop where
  pending : ∀ L ℓ, I L ℓ → ∀ e ∈ L.pending, Ok e.1 e.2
  inbox : ∀ L ℓ, I L ℓ → ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, Ok x e.2

variable {L₀ : Local ep p} {Ok : Object p.n → List (Item p.n × Nat) → Prop}
  {I I' : Local ep p → List (LogEntry (params L₀)) → Prop}

theorem Steps.and (h : Steps L₀ Ok I) (h' : Steps L₀ Ok I') :
    Steps L₀ Ok fun L ℓ => I L ℓ ∧ I' L ℓ where
  note L ℓ os ds := .imp (h.note L ℓ os ds) (h'.note L ℓ os ds)
  ingest L ℓ o ds g ho := .imp (h.ingest L ℓ o ds g ho) (h'.ingest L ℓ o ds g ho)
  release L ℓ := .imp (h.release L ℓ) (h'.release L ℓ)
  pop L ℓ e := .imp (h.pop L ℓ e) (h'.pop L ℓ e)
  take L ℓ t := .imp (h.take L ℓ t) (h'.take L ℓ t)
  drain L ℓ := .imp (h.drain L ℓ) (h'.drain L ℓ)
  own L ℓ d h₁ h₂ := .imp (h.own L ℓ d h₁ h₂) (h'.own L ℓ d h₁ h₂)

theorem Supplies.and (h : Supplies Ok I') : Supplies Ok fun L ℓ => I L ℓ ∧ I' L ℓ :=
  ⟨fun L ℓ hI => h.pending L ℓ hI.2, fun L ℓ hI => h.inbox L ℓ hI.2⟩

theorem Steps.retry (h : Steps L₀ Ok I) (s : Supplies Ok I) (k : Nat) :
    ∀ L ℓ, I L ℓ → I (retryLog k L).1 (ℓ ++ (retryLog k L).2) := by
  classical
  induction k with
  | zero => intro L ℓ hI; simpa [retryLog] using hI
  | succ k ih =>
    intro L ℓ hI
    unfold retryLog
    split
    · simpa using hI
    · rename_i e he
      have ho := s.pending L ℓ hI e (List.mem_of_find?_eq_some he)
      simpa only [List.append_assoc] using
        ih _ _ (h.release _ _ (h.ingest _ _ _ _ (.retry e.1) ho (h.pop L ℓ e hI)))

private theorem foldLog_ind {α : Type}
    (f : Local ep p → α → Local ep p × List (LogEntry (params L₀))) (xs : List α)
    (hf : ∀ L ℓ, ∀ x ∈ xs, I L ℓ → I (f L x).1 (ℓ ++ (f L x).2)) {L : Local ep p}
    {ℓ : List (LogEntry (params L₀))} (hI : I L ℓ) :
    I (foldLog f L xs).1 (ℓ ++ (foldLog f L xs).2) := by
  unfold foldLog
  suffices ∀ (r : Local ep p × List (LogEntry (params L₀))), I r.1 (ℓ ++ r.2) →
      let u := xs.foldl (fun r x => let u := f r.1 x; (u.1, r.2 ++ u.2)) r
      I u.1 (ℓ ++ u.2) from this (L, []) (by simpa using hI)
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro r hr
    exact ih (fun L ℓ x hx => hf L ℓ x (List.mem_cons_of_mem _ hx)) _
      (by simpa only [List.append_assoc] using hf r.1 _ x List.mem_cons_self hr)

theorem Steps.process (h : Steps L₀ Ok I) (s : Supplies Ok I) {L : Local ep p} {ℓ}
    {o : Object p.n} {ds : List (Item p.n × Nat)} (origin : Origin p.n)
    (ho : ∀ x ∈ o.parts, Ok x ds) (hI : I L ℓ) :
    I (processLog L o ds origin).1 (ℓ ++ (processLog L o ds origin).2) := by
  unfold processLog
  refine foldLog_ind _ _ (fun L ℓ x hx hI => ?_) (h.note L ℓ o.parts ds hI)
  simpa only [List.append_assoc] using h.retry s _ _ _
    (h.release _ _ (h.ingest L ℓ x ds origin (ho x (List.mem_reverse.mp hx)) hI))

theorem Steps.recordOwn (h : Steps L₀ Ok I) (s : Supplies Ok I) {L : Local ep p} {ℓ}
    {o : Object p.n} {ds : List (Item p.n × Nat)} (d : Option Duty) (ho : Ok o ds) (hI : I L ℓ) :
    I (recordOwnLog L o ds d).1 (ℓ ++ (recordOwnLog L o ds d).2) := by
  unfold recordOwnLog
  simpa only [List.append_assoc] using h.retry s _ _ _
    (h.release _ _ (h.ingest _ ℓ o ds (.own d o true) ho (h.note L ℓ [o] ds hI)))

/-- **Every duty keeps the invariant.** -/
theorem Steps.act (h : Steps L₀ Ok I) (s : Supplies Ok I) {L : Local ep p} {ℓ} (d : Duty)
    (hI : I L ℓ) : I (actLog L d).1.1 (ℓ ++ (actLog L d).2) := by
  by_cases hr : d = .retry
  · subst hr
    exact h.drain _ _ (h.retry s _ L ℓ hI)
  by_cases ht : ∃ t, d = .receive t
  · obtain ⟨t, rfl⟩ := ht
    exact h.drain _ _ (foldLog_ind (fun (u : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
      processLog u x.1 x.2 (.duty (.receive t))) L.inbox
      (fun _ _ x hx hI' => h.process s _ (s.inbox L ℓ hI x hx) hI') (h.take L ℓ t hI))
  · exact h.own L ℓ d (fun t he => ht ⟨t, he⟩) hr hI

end Handler

/-! ## From handlers to events -/

section Lift

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V}
  {ρ : Model.Run (epbsFamily ep) E} {y : V} {nd₀ : EngineNode ep E}
  {Ok : Object (Model.pubOf E).n → List (Item (Model.pubOf E).n × Nat) → Prop}
  {I : Local ep (Model.pubOf E) → List (LogEntry (params nd₀.st)) → Prop}

variable (ρ Ok) in
/-- The digests that the engine passes with an object are `Ok` for each of its parts. -/
def DigestsOk : Prop := ∀ o x : (Model.protoOf (epbsFamily ep) E).Object, x ∈ o.parts →
  Ok x (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash o)

variable (ρ Ok) in
theorem digestsOk_iff : DigestsOk ρ Ok ↔ ∀ o x : (Model.protoOf (epbsFamily ep) E).Object,
    x ∈ o.parts → Ok x (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash o) := Iff.rfl

theorem Steps.eventInd (h : Steps nd₀.st Ok I) (s : Supplies Ok I) (hd : DigestsOk ρ Ok)
    (Due : Duty → Prop) :
    Model.Run.EventInd ρ (stepCalls nd₀.st) y Due fun nd _ ℓ _ => I nd.st ℓ :=
  eventInd_of_log (J := fun nd _ ℓ _ => I nd.st ℓ)
    (fun nd _ ℓ c _ d _ hI => h.recordOwn (L := nd.st) (ℓ := ℓ) s d
      (hd c c (by obtain ⟨a, m, cs⟩ := c; exact List.mem_cons_self)) hI)
    (fun _ _ _ _ _ _ hI => hI)
    (fun nd _ ℓ d _ _ hI => h.act (L := nd.st) (ℓ := ℓ) s d hI)
    (fun _ _ _ _ hI => hI)

end Lift

end Consensus.EpbsGoldilocks.CallLog

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- The event log is the list of calls that the generic induction collects. -/
theorem CallLog.eventLog_calls (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    eventLog r y k = r.2.eventCalls (stepCalls (r.2.stateBefore k y).st) y k := by
  unfold eventLog
  cases he : r.2.events[k]? with
  | none => exact (Model.Run.eventCalls_none he).symm
  | some e =>
    cases e with
    | tick v t =>
      refine Eq.trans ?_ (Model.Run.eventCalls_tick he).symm
      exact ite_congr rfl (fun _ => tickLog_calls r.2 y _ _ t) fun _ => rfl
    | deliver v o t =>
      refine Eq.trans ?_ (Model.Run.eventCalls_deliver he).symm
      exact ite_congr rfl (fun _ => deliverLog_calls r.2 y _ _ o t) fun _ => rfl
    | restart v t =>
      refine Eq.trans ?_ (Model.Run.eventCalls_restart he).symm
      rfl

/-- **From cut to cut.** An invariant that the handler steps keep, and that survives the updates
which start a tick, a delivery and a restart, holds at the next cut with the calls of the event. -/
theorem CallLog.Steps.next_cut {r : (epbsSystem ep V).Run} {y : V} {k : Nat}
    {Ok : Object (Fintype.card V) → List (Item (Fintype.card V) × Nat) → Prop}
    {I : Local ep (Model.pubOf r.1) → List (LogEntry (params (Reads.atCut r y k))) → Prop}
    (h : Steps (Reads.atCut r y k) Ok I) (s : Supplies Ok I) (hd : DigestsOk r.2 Ok)
    (hI : I (Reads.atCut r y k) [])
    (clock : ∀ t tx, I ((Model.protoOf (epbsFamily ep) r.1).clock (Reads.atCut r y k) t tx) [])
    (deliver : ∀ o, I ((Model.protoOf (epbsFamily ep) r.1).process (Reads.atCut r y k) o
      (Model.digests (P := Model.protoOf (epbsFamily ep) r.1) r.2.hash o)) [])
    (restart : ∀ t, I (restartLog r.2 (r.2.stateBefore k y) y t).1.st
      (restartLog r.2 (r.2.stateBefore k y) y t).2) :
    I (Reads.atCut r y (k + 1)) (eventLog r y k) := by
  have hind : Model.Run.EventInd r.2 (stepCalls (r.2.stateBefore k y).st) y (fun _ => True)
      fun nd _ ℓ _ => I nd.st ℓ := h.eventInd s hd _
  rw [eventLog_calls]
  exact hind.next_cut (fun _ _ _ => trivial) (fun _ _ _ => trivial) hI (fun t => clock t _)
    deliver restart

end Consensus.EpbsGoldilocks

end
