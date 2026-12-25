module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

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

`Steps` takes the handling of one object as a single step. A property that links an object to its
calls needs it (`logStep_next`, `ItemLogged`): `LocalStep` first marks the object seen and then
makes its call, and such a property fails in between. `WrapNew` uses it because it shares the proof
about queued digests with `ItemLogged`. For every other property use `LocalStep`.

No proof here opens `ingest`: how an object is handled is the client's obligation. -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

/-! ## Engine steps -/

section Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V}
  (ρ : Model.Run (epbsFamily ep) E) (y : V)

/-- `J nd R ℓ cs`: at the node `nd`, after releasing `R` and making the calls `ℓ` since `nd₀`, with
the candidates `cs` still to be released. The duties of `D` keep it. -/
structure EventInd (D : Duty → Prop) (nd₀ : EngineNode ep E)
    (J : EngineNode ep E → List (Model.protoOf (epbsFamily ep) E).Object →
      List (LogEntry (params nd₀.st)) → List (Model.protoOf (epbsFamily ep) E).Object → Prop) :
    Prop where
  record : ∀ nd R ℓ c cs d, J nd R ℓ (c :: cs) → J ⟨(recordOwnLog nd.st c
    (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c) d).1, nd.seen ++ [c]⟩
    (R ++ [c]) (ℓ ++ (recordOwnLog nd.st c
      (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c) d).2) cs
  skip : ∀ nd R ℓ c cs, Model.releasable nd.seen c = false → J nd R ℓ (c :: cs) → J nd R ℓ cs
  act : ∀ nd R ℓ d, D d → J nd R ℓ [] →
    J ⟨(actLog nd.st d).1.1, nd.seen⟩ R (ℓ ++ (actLog nd.st d).2)
      (ρ.signedCandidate y d ((actLog nd.st d).1.2.map Wire.withRole))
  gossip : ∀ nd R ℓ t, J nd R ℓ [] →
    J nd R ℓ (Model.gossipCandidates (Model.protoOf (epbsFamily ep) E) nd.st t)

variable {ρ y} {D : Duty → Prop} {nd₀ : EngineNode ep E}
  {J : EngineNode ep E → List (Model.protoOf (epbsFamily ep) E).Object →
    List (LogEntry (params nd₀.st)) → List (Model.protoOf (epbsFamily ep) E).Object → Prop}

theorem EventInd.releaseAll (h : EventInd ρ y D nd₀ J) (d : Option Duty) :
    ∀ cs nd R ℓ, J nd R ℓ cs → J (releaseAllLog ρ y d nd cs).1.1
      (R ++ (releaseAllLog ρ y d nd cs).1.2) (ℓ ++ (releaseAllLog ρ y d nd cs).2) [] := by
  intro cs
  induction cs with
  | nil => intro nd R ℓ hJ; simpa [releaseAllLog] using hJ
  | cons c cs ih =>
    intro nd R ℓ hJ
    unfold releaseAllLog
    dsimp only
    split
    · simpa only [List.append_assoc, List.singleton_append] using
        ih _ _ _ (h.record nd R ℓ c cs d hJ)
    · rename_i hb
      exact ih _ _ _ (h.skip nd R ℓ c cs (Bool.eq_false_iff.mpr hb) hJ)

theorem EventInd.duty (h : EventInd ρ y D nd₀ J) {d : Duty} (hd : D d) {nd R ℓ}
    (hJ : J nd R ℓ []) :
    J (dutyStepLog ρ y nd d).1.1 (R ++ (dutyStepLog ρ y nd d).1.2)
      (ℓ ++ (dutyStepLog ρ y nd d).2) [] := by
  unfold dutyStepLog
  dsimp only
  split
  · simpa only [List.append_assoc] using
      h.releaseAll (some d) _ _ _ _ (h.act nd R ℓ d hd hJ)
  · simpa using hJ

theorem EventInd.duties (h : EventInd ρ y D nd₀ J) (ds : List Duty) (hds : ∀ d ∈ ds, D d) :
    ∀ (r : (EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) ×
        List (LogEntry (params nd₀.st))), J r.1.1 r.1.2 r.2 [] →
      let u := ds.foldl (fun (r : (EngineNode ep E ×
          List (Model.protoOf (epbsFamily ep) E).Object) × List (LogEntry (params nd₀.st))) d =>
        let u := dutyStepLog ρ y r.1.1 d
        ((u.1.1, r.1.2 ++ u.1.2), r.2 ++ u.2)) r
      J u.1.1 u.1.2 u.2 [] := by
  induction ds with
  | nil => exact fun _ h => h
  | cons d ds ih =>
    exact fun r hJ => ih (fun d h => hds d (List.mem_cons_of_mem _ h)) _
      (h.duty (hds d List.mem_cons_self) hJ)

/-- **A tick** of an awake node carries the invariant from its clocked start to its end. -/
theorem EventInd.tick {nd : EngineNode ep E} {t : Time} (hw : E.awake y t = true)
    (h : EventInd ρ y D nd J) (hD : ∀ d ∈ (Model.protoOf (epbsFamily ep) E).duties t, D d)
    (h₀ : J ⟨(Model.protoOf (epbsFamily ep) E).clock nd.st t
      (Model.mempool ρ.inbox y t), nd.seen⟩ [] [] []) :
    J (tickLog ρ nd y t).1.1 (tickLog ρ nd y t).1.2 (tickLog ρ nd y t).2 [] := by
  unfold tickLog
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
  exact h.releaseAll none _ _ _ _ (h.gossip _ _ _ t (h.duties _ hD ((_, []), []) h₀))

/-- **A delivery** carries the invariant from the node that queued the object to its end. -/
theorem EventInd.deliver {nd : EngineNode ep E} {o : (Model.protoOf (epbsFamily ep) E).Object}
    {t : Time} (h : EventInd ρ y D nd J)
    (hD : ∀ d ∈ (Model.protoOf (epbsFamily ep) E).deliverDuties t, D d)
    (h₀ : J ⟨(Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash o), nd.seen ++ [o]⟩ [] [] []) :
    J (deliverLog ρ nd y o t).1.1 (deliverLog ρ nd y o t).1.2 (deliverLog ρ nd y o t).2 [] := by
  unfold deliverLog
  exact h.releaseAll none _ _ _ _ (h.gossip _ _ _ t (h.duties _ hD ((_, []), []) h₀))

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
  /-- The node records the payload of its own envelope. -/
  sample : ∀ L ℓ x g, I L ℓ →
    let r := Goldilocks.Node.onMessage L.key L.node L.time (.observation x)
    I (publish L none r) (ℓ ++ entries L g r)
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
  sample L ℓ x g := .imp (h.sample L ℓ x g) (h'.sample L ℓ x g)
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

theorem foldLog_ind {α : Type}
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
    I (recordOwnLog L o ds d).1 (ℓ ++ (recordOwnLog L o ds d).2) :=
  recordOwnLog_ind (Q := fun U ℓ' => I U (ℓ ++ ℓ'))
    (h.ingest _ ℓ o ds (.own d o true) ho (h.note L ℓ [o] ds hI)) (fun U _ hU => h.release U _ hU)
    (fun k U _ hU => by simpa only [List.append_assoc] using h.retry s k U _ hU)
    fun U _ e _ _ hU => by simpa only [List.append_assoc] using h.sample U _ _ _ hU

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

theorem Steps.eventInd (h : Steps nd₀.st Ok I) (s : Supplies Ok I) (hd : DigestsOk ρ Ok) :
    EventInd ρ y (fun _ => True) nd₀ fun nd _ ℓ _ => I nd.st ℓ where
  record _ _ _ c _ d hI := h.recordOwn s d
    (hd c c (by obtain ⟨a, m, cs⟩ := c; exact List.mem_cons_self)) hI
  skip _ _ _ _ _ _ hI := hI
  act _ _ _ d _ hI := h.act s d hI
  gossip _ _ _ _ hI := hI

end Lift

end Consensus.EpbsGoldilocks.CallLog

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- What the next cut, the releases `R` of `y` and the log are, by the kind of the event. -/
theorem CallLog.next_cut_released {r : (epbsSystem ep V).Run} {y : V} {k : Nat}
    {I : Local ep (Model.pubOf r.1) → List (Model.protoOf (epbsFamily ep) r.1).Object →
      List (LogEntry (params (Reads.atCut r y k))) → Prop}
    (same : I (Reads.atCut r y k) [] [])
    (tick : ∀ t, r.2.events[k]? = some (.tick y t) →
      let z := tickLog r.2 (r.2.stateBefore k y) y t
      I z.1.1.st z.1.2 z.2)
    (deliver : ∀ o t, r.2.events[k]? = some (.deliver y o t) →
      let z := deliverLog r.2 (r.2.stateBefore k y) y o t
      I z.1.1.st z.1.2 z.2)
    (restart : ∀ t, r.2.events[k]? = some (.restart y t) →
      I (restartLog r.2 (r.2.stateBefore k y) y t).1.st []
        (restartLog r.2 (r.2.stateBefore k y) y t).2) :
    ∃ R, I (Reads.atCut r y (k + 1)) R (eventLog r y k) ∧
      ∀ t, r.2.SendsAt y k t → r.2.releasesAt k = R := by
  unfold Reads.atCut eventLog Model.Run.SendsAt Model.Run.releasesAt at *
  cases he : r.2.events[k]? with
  | none =>
    have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
      simp [Model.Run.stateBefore, List.take_add_one, he]
    rw [hw]
    exact ⟨[], same, fun _ _ => rfl⟩
  | some e =>
    rw [r.2.stateBefore_succ he]
    by_cases hy : y = e.node
    · cases e <;> obtain rfl := hy <;>
        simp only [Model.Run.step, Function.update_self, ite_true] at *
      · rw [← tickLog_state]
        exact ⟨_, tick _ he, fun _ _ => rfl⟩
      · rw [← deliverLog_state]
        exact ⟨_, deliver _ _ he, fun _ _ => rfl⟩
      · exact ⟨[], restart _ he, fun _ _ => rfl⟩
    · refine ⟨[], ?_, ?_⟩
      · cases e <;> simp only [Model.Event.node] at hy <;>
          simpa only [Model.Run.step, Function.update_of_ne hy, ite_eq_right hy] using same
      · rintro t (h | ⟨o, h⟩) <;> cases h <;> exact (hy rfl).elim

/-- What the log and the next cut are, by the kind of the event. -/
theorem CallLog.next_cut_cases {r : (epbsSystem ep V).Run} {y : V} {k : Nat}
    {I : Local ep (Model.pubOf r.1) → List (LogEntry (params (Reads.atCut r y k))) → Prop}
    (same : I (Reads.atCut r y k) [])
    (tick : ∀ t, r.2.events[k]? = some (.tick y t) →
      I (tickLog r.2 (r.2.stateBefore k y) y t).1.1.st (tickLog r.2 (r.2.stateBefore k y) y t).2)
    (deliver : ∀ o t, r.2.events[k]? = some (.deliver y o t) →
      I (deliverLog r.2 (r.2.stateBefore k y) y o t).1.1.st
        (deliverLog r.2 (r.2.stateBefore k y) y o t).2)
    (restart : ∀ t, r.2.events[k]? = some (.restart y t) →
      I (restartLog r.2 (r.2.stateBefore k y) y t).1.st
        (restartLog r.2 (r.2.stateBefore k y) y t).2) :
    I (Reads.atCut r y (k + 1)) (eventLog r y k) :=
  let ⟨_, h, _⟩ := next_cut_released (I := fun U _ ℓ => I U ℓ) same tick deliver restart
  h

omit [DecidableEq V] in
theorem CallLog.tickLog_of_asleep {E : Env V} {ρ : Model.Run (epbsFamily ep) E}
    {nd : EngineNode ep E} {y : V} {t : Time} (h : ¬ E.awake y t = true) : tickLog ρ nd y t =
      ((⟨(Model.protoOf (epbsFamily ep) E).clock nd.st t (Model.mempool ρ.inbox y t), nd.seen⟩,
        []), []) := by
  unfold tickLog
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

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
  have hind : EventInd r.2 y _ (r.2.stateBefore k y) fun nd _ ℓ _ => I nd.st ℓ :=
    h.eventInd s hd
  refine next_cut_cases (r := r) (I := I) hI (fun t _ => ?_)
    (fun o _ _ => hind.deliver (fun _ _ => trivial) (deliver o)) fun t _ => restart t
  by_cases hw : r.1.awake y t = true
  · exact hind.tick hw (fun _ _ => trivial) (clock t _)
  · rw [tickLog_of_asleep hw]
    exact clock t _

end Consensus.EpbsGoldilocks

end
