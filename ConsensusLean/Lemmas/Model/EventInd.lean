module
public import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # One induction over an engine event

A tick or a delivery is a ladder of folds: it runs duties, a duty acts and releases candidates, and
a release records the object. `StepCalls` says which component calls each protocol operation makes,
and the logged folds collect them in order. `EventInd` carries an invariant up the ladder once. -/

namespace Consensus.Model

/-- The component calls that each operation of a protocol makes, in order. The clock makes none. -/
structure StepCalls {pub : Public} {Out : Type} (P : Protocol pub Out) (C : Type) where
  record : P.State → P.Object → List (P.Item × Nat) → Option P.Duty → List C
  act : P.State → P.Duty → List C
  process : P.State → P.Object → List (P.Item × Nat) → List C
  restore : Key pub → P.State → Time → List C

/-- The engine releases `c`: what it carries is seen and its dependencies are held. -/
def Accepts {pub : Public} {Out : Type} (P : Protocol pub Out) (seen : List P.Object)
    (c : P.Object) : Prop :=
  (releasable seen c && P.dependencies.ready (closure seen) c) = true

theorem accepts_iff {pub : Public} {Out : Type} (P : Protocol pub Out) (seen : List P.Object)
    (c : P.Object) : Accepts P seen c ↔
      releasable seen c = true ∧ P.dependencies.ready (closure seen) c = true := by
  simp [Accepts]

namespace Run

variable {V : Type} [Fintype V] {O : OutputSchema} {F : ProtocolFamily O} {E : Env V}
  {C : Type} (rho : Run F E) (L : StepCalls (protoOf F E) C) (v : V)

/-- The calls of `releaseAll`; `d` is the duty whose candidates are released, `none` for gossip. -/
def releaseCalls (d : Option (protoOf F E).Duty) :
    Node (protoOf F E) → List (protoOf F E).Object → List C
  | _, [] => []
  | nd, c :: cs =>
    if releasable nd.seen c && (protoOf F E).dependencies.ready (closure nd.seen) c then
      L.record nd.st c (digests rho.hash c) d ++ releaseCalls d
        ⟨(protoOf F E).recordOwn nd.st c (digests rho.hash c), nd.seen ++ [c]⟩ cs
    else releaseCalls d nd cs

theorem releaseCalls_nil (d : Option (protoOf F E).Duty) (nd : Node (protoOf F E)) :
    rho.releaseCalls L d nd [] = [] := by rfl

theorem releaseCalls_cons (d : Option (protoOf F E).Duty) (nd : Node (protoOf F E))
    (c : (protoOf F E).Object) (cs : List (protoOf F E).Object) :
    rho.releaseCalls L d nd (c :: cs) =
      if releasable nd.seen c && (protoOf F E).dependencies.ready (closure nd.seen) c then
        L.record nd.st c (digests rho.hash c) d ++ rho.releaseCalls L d
          ⟨(protoOf F E).recordOwn nd.st c (digests rho.hash c), nd.seen ++ [c]⟩ cs
      else rho.releaseCalls L d nd cs := by rfl

open Classical in
/-- The calls of one duty. -/
noncomputable def dutyCalls (nd : Node (protoOf F E)) (d : (protoOf F E).Duty) : List C :=
  if rho.ownKey v ∈ rho.sel ((protoOf F E).role d) then
    L.act nd.st d ++ rho.releaseCalls L (some d) ⟨((protoOf F E).act nd.st d).1, nd.seen⟩
      (rho.signedCandidate v d ((protoOf F E).act nd.st d).2)
  else []

/-- The calls of a list of duties. -/
noncomputable def dutiesCalls :
    Node (protoOf F E) → List (protoOf F E).Duty → List C
  | _, [] => []
  | nd, d :: ds => rho.dutyCalls L v nd d ++ dutiesCalls (rho.dutyStep v nd d).1 ds

/-- The calls of the duties `ds` and the gossip after them. -/
noncomputable def turnCalls (nd : Node (protoOf F E)) (ds : List (protoOf F E).Duty)
    (t : Time) : List C :=
  rho.dutiesCalls L v nd ds ++ rho.releaseCalls L none (rho.runDuties v nd ds).1
    (gossipCandidates (protoOf F E) (rho.runDuties v nd ds).1.st t)

/-- The calls of a tick. -/
noncomputable def tickCalls (nd : Node (protoOf F E)) (t : Time) : List C :=
  if E.awake v t then
    rho.turnCalls L v ⟨(protoOf F E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩
      ((protoOf F E).duties t) t
  else []

/-- The calls of a delivery. -/
noncomputable def deliverCalls (nd : Node (protoOf F E)) (o : (protoOf F E).Object)
    (t : Time) : List C :=
  L.process nd.st o (digests rho.hash o) ++
    rho.turnCalls L v ⟨(protoOf F E).process nd.st o (digests rho.hash o), nd.seen ++ [o]⟩
      ((protoOf F E).deliverDuties t) t

open Classical in
theorem dutyCalls_eq (nd : Node (protoOf F E)) (d : (protoOf F E).Duty) :
    rho.dutyCalls L v nd d = if rho.ownKey v ∈ rho.sel ((protoOf F E).role d) then
      L.act nd.st d ++ rho.releaseCalls L (some d) ⟨((protoOf F E).act nd.st d).1, nd.seen⟩
        (rho.signedCandidate v d ((protoOf F E).act nd.st d).2) else [] := by rfl

theorem dutiesCalls_nil (nd : Node (protoOf F E)) : rho.dutiesCalls L v nd [] = [] := by rfl

theorem dutiesCalls_cons (nd : Node (protoOf F E)) (d : (protoOf F E).Duty)
    (ds : List (protoOf F E).Duty) : rho.dutiesCalls L v nd (d :: ds) =
      rho.dutyCalls L v nd d ++ rho.dutiesCalls L v (rho.dutyStep v nd d).1 ds := by rfl

theorem turnCalls_eq (nd : Node (protoOf F E)) (ds : List (protoOf F E).Duty) (t : Time) :
    rho.turnCalls L v nd ds t = rho.dutiesCalls L v nd ds ++
      rho.releaseCalls L none (rho.runDuties v nd ds).1
        (gossipCandidates (protoOf F E) (rho.runDuties v nd ds).1.st t) := by rfl

theorem tickCalls_eq (nd : Node (protoOf F E)) (t : Time) :
    rho.tickCalls L v nd t = if E.awake v t then
      rho.turnCalls L v ⟨(protoOf F E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩
        ((protoOf F E).duties t) t else [] := by rfl

theorem deliverCalls_eq (nd : Node (protoOf F E)) (o : (protoOf F E).Object) (t : Time) :
    rho.deliverCalls L v nd o t = L.process nd.st o (digests rho.hash o) ++
      rho.turnCalls L v ⟨(protoOf F E).process nd.st o (digests rho.hash o), nd.seen ++ [o]⟩
        ((protoOf F E).deliverDuties t) t := by rfl

/-- `J nd R ℓ cs`: at the node `nd`, after releasing `R` and making the calls `ℓ` in this event,
with the candidates `cs` still to be released. `Due` holds of the duties the event may run. -/
structure EventInd (Due : (protoOf F E).Duty → Prop)
    (J : Node (protoOf F E) → List (protoOf F E).Object → List C →
      List (protoOf F E).Object → Prop) : Prop where
  record : ∀ nd R ℓ c cs d, Accepts (protoOf F E) nd.seen c → J nd R ℓ (c :: cs) →
    J ⟨(protoOf F E).recordOwn nd.st c (digests rho.hash c), nd.seen ++ [c]⟩ (R ++ [c])
      (ℓ ++ L.record nd.st c (digests rho.hash c) d) cs
  skip : ∀ nd R ℓ c cs, ¬ Accepts (protoOf F E) nd.seen c → J nd R ℓ (c :: cs) → J nd R ℓ cs
  act : ∀ nd R ℓ d, Due d → rho.ownKey v ∈ rho.sel ((protoOf F E).role d) → J nd R ℓ [] →
    J ⟨((protoOf F E).act nd.st d).1, nd.seen⟩ R (ℓ ++ L.act nd.st d)
      (rho.signedCandidate v d ((protoOf F E).act nd.st d).2)
  gossip : ∀ nd R ℓ t, J nd R ℓ [] → J nd R ℓ (gossipCandidates (protoOf F E) nd.st t)

variable {rho L v} {Due : (protoOf F E).Duty → Prop}
  {J : Node (protoOf F E) → List (protoOf F E).Object → List C → List (protoOf F E).Object → Prop}

theorem EventInd.mono {Due' : (protoOf F E).Duty → Prop} (h : EventInd rho L v Due J)
    (hd : ∀ d, Due' d → Due d) : EventInd rho L v Due' J :=
  { h with act := fun nd R ℓ d hd' => h.act nd R ℓ d (hd d hd') }

theorem EventInd.releaseAll (h : EventInd rho L v Due J) (d : Option (protoOf F E).Duty) :
    ∀ cs nd R ℓ, J nd R ℓ cs →
      J (Model.releaseAll (protoOf F E) rho.hash (rho.ownKey v) nd cs).1
        (R ++ (Model.releaseAll (protoOf F E) rho.hash (rho.ownKey v) nd cs).2)
        (ℓ ++ rho.releaseCalls L d nd cs) [] := by
  intro cs
  induction cs with
  | nil => intro nd R ℓ hJ; simpa [Model.releaseAll, releaseCalls] using hJ
  | cons c cs ih =>
    intro nd R ℓ hJ
    unfold Model.releaseAll releaseCalls
    split <;> rename_i hc
    · simpa only [List.append_assoc, List.singleton_append] using
        ih _ _ _ (h.record nd R ℓ c cs d hc hJ)
    · exact ih _ _ _ (h.skip nd R ℓ c cs hc hJ)

theorem EventInd.duty (h : EventInd rho L v Due J) {d : (protoOf F E).Duty} (hd : Due d) {nd R ℓ}
    (hJ : J nd R ℓ []) : J (rho.dutyStep v nd d).1 (R ++ (rho.dutyStep v nd d).2)
      (ℓ ++ rho.dutyCalls L v nd d) [] := by
  by_cases hk : rho.ownKey v ∈ rho.sel ((protoOf F E).role d)
  · simpa only [dutyStep, dutyCalls, hk, ↓reduceIte, List.append_assoc] using
      h.releaseAll (some d) _ _ _ _ (h.act nd R ℓ d hd hk hJ)
  · simpa [dutyStep, dutyCalls, hk] using hJ

theorem EventInd.duties (h : EventInd rho L v Due J) :
    ∀ (ds : List (protoOf F E).Duty), (∀ d ∈ ds, Due d) → ∀ nd R ℓ, J nd R ℓ [] →
      J (rho.runDuties v nd ds).1 (R ++ (rho.runDuties v nd ds).2)
        (ℓ ++ rho.dutiesCalls L v nd ds) [] := by
  classical
  intro ds
  induction ds with
  | nil => intro _ nd R ℓ hJ; simpa [runDuties, dutiesCalls] using hJ
  | cons d ds ih =>
    intro hds nd R ℓ hJ
    have := ih (fun d hd => hds d (List.mem_cons_of_mem _ hd)) _ _ _
      (h.duty (hds d List.mem_cons_self) hJ)
    rw [rho.runDuties_cons v nd d ds]
    simpa only [dutiesCalls, List.append_assoc] using this

/-- Duties and the gossip after them. -/
theorem EventInd.turn (h : EventInd rho L v Due J) (ds : List (protoOf F E).Duty)
    (hds : ∀ d ∈ ds, Due d) (t : Time) {nd R ℓ} (hJ : J nd R ℓ []) :
    J (Model.releaseAll (protoOf F E) rho.hash (rho.ownKey v) (rho.runDuties v nd ds).1
        (gossipCandidates (protoOf F E) (rho.runDuties v nd ds).1.st t)).1
      (R ++ ((rho.runDuties v nd ds).2 ++ (Model.releaseAll (protoOf F E) rho.hash (rho.ownKey v)
        (rho.runDuties v nd ds).1
          (gossipCandidates (protoOf F E) (rho.runDuties v nd ds).1.st t)).2))
      (ℓ ++ rho.turnCalls L v nd ds t) [] := by
  simpa only [turnCalls, List.append_assoc] using
    h.releaseAll none _ _ _ _ (h.gossip _ _ _ t (h.duties ds hds nd R ℓ hJ))

/-- **A tick** of an awake node carries the invariant from its clocked start to its end. -/
theorem EventInd.tick {t : Time} (hw : E.awake v t = true)
    (h : EventInd rho L v (· ∈ (protoOf F E).duties t) J) {nd : Node (protoOf F E)}
    (h₀ : J ⟨(protoOf F E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩ [] [] []) :
    J (rho.tick nd v t).1 (rho.tick nd v t).2 (rho.tickCalls L v nd t) [] := by
  simpa only [Run.tick, tickCalls, hw, ↓reduceIte, List.nil_append] using
    h.turn _ (fun _ hd => hd) t h₀

/-- **A delivery** carries the invariant from the node that processed the object to its end. -/
theorem EventInd.deliver {t : Time} (h : EventInd rho L v (· ∈ (protoOf F E).deliverDuties t) J)
    {nd : Node (protoOf F E)} {o : (protoOf F E).Object}
    (h₀ : J ⟨(protoOf F E).process nd.st o (digests rho.hash o), nd.seen ++ [o]⟩ []
      (L.process nd.st o (digests rho.hash o)) []) :
    J (rho.deliver nd v o t).1 (rho.deliver nd v o t).2 (rho.deliverCalls L v nd o t) [] := by
  simpa only [Run.deliver, deliverCalls, List.nil_append] using h.turn _ (fun _ hd => hd) t h₀

open Classical in
/-- The calls that `v` makes at the event of index `k`. -/
noncomputable def eventCalls [DecidableEq V] (rho : Run F E)
    (L : StepCalls (protoOf F E) C) (v : V) (k : Nat) : List C :=
  match rho.events[k]? with
  | some (.tick w t) => if v = w then rho.tickCalls L v (rho.stateBefore k v) t else []
  | some (.deliver w o t) => if v = w then rho.deliverCalls L v (rho.stateBefore k v) o t else []
  | some (.restart w t) =>
    if v = w then L.restore (rho.ownKey v) (rho.stateBefore k v).st t else []
  | none => []

theorem eventCalls_none [DecidableEq V] {k : Nat} (he : rho.events[k]? = none) :
    rho.eventCalls L v k = [] := by simp [eventCalls, he]

open Classical in
theorem eventCalls_tick [DecidableEq V] {k : Nat} {w : V} {t : Time}
    (he : rho.events[k]? = some (.tick w t)) : rho.eventCalls L v k =
      if v = w then rho.tickCalls L v (rho.stateBefore k v) t else [] := by simp [eventCalls, he]

open Classical in
theorem eventCalls_deliver [DecidableEq V] {k : Nat} {w : V} {o : (protoOf F E).Object} {t : Time}
    (he : rho.events[k]? = some (.deliver w o t)) : rho.eventCalls L v k =
      if v = w then rho.deliverCalls L v (rho.stateBefore k v) o t else [] := by
  simp [eventCalls, he]

open Classical in
theorem eventCalls_restart [DecidableEq V] {k : Nat} {w : V} {t : Time}
    (he : rho.events[k]? = some (.restart w t)) : rho.eventCalls L v k =
      if v = w then L.restore (rho.ownKey v) (rho.stateBefore k v).st t else [] := by
  simp [eventCalls, he]

/-- **From cut to cut.** An invariant of the node and its calls that survives the updates which
start a tick, a delivery and a restart holds at the next cut with the calls of the event. -/
theorem EventInd.next_cut [DecidableEq V] {I : Node (protoOf F E) → List C → Prop} {k : Nat}
    (h : EventInd rho L v Due fun nd _ ℓ _ => I nd ℓ)
    (htick : ∀ t, ∀ d ∈ (protoOf F E).duties t, Due d)
    (hdel : ∀ t, ∀ d ∈ (protoOf F E).deliverDuties t, Due d)
    (idle : I (rho.stateBefore k v) [])
    (clock : ∀ t, I ⟨(protoOf F E).clock (rho.stateBefore k v).st t (mempool rho.inbox v t),
      (rho.stateBefore k v).seen⟩ [])
    (process : ∀ o, I ⟨(protoOf F E).process (rho.stateBefore k v).st o (digests rho.hash o),
      (rho.stateBefore k v).seen ++ [o]⟩
        (L.process (rho.stateBefore k v).st o (digests rho.hash o)))
    (restart : ∀ t, I ⟨(protoOf F E).restore (rho.ownKey v)
        ((protoOf F E).durable (rho.stateBefore k v).st) t, (rho.stateBefore k v).seen⟩
      (L.restore (rho.ownKey v) (rho.stateBefore k v).st t)) :
    I (rho.stateBefore (k + 1) v) (rho.eventCalls L v k) := by
  unfold eventCalls
  cases he : rho.events[k]? with
  | none =>
    have hw : rho.stateBefore (k + 1) = rho.stateBefore k := by
      simp [stateBefore, List.take_add_one, he]
    rw [hw]
    exact idle
  | some e =>
    rw [rho.stateBefore_succ he]
    cases e with
    | tick w t =>
      by_cases hv : v = w
      · subst hv
        simp only [step, Function.update_self, ite_true]
        cases hw : E.awake v t with
        | true => exact (h.mono fun d hd => htick t d hd).tick hw (clock t)
        | false => rw [rho.tick_of_asleep _ v t hw]; simpa [tickCalls, hw] using clock t
      · simpa only [step, Function.update_of_ne hv, hv, ite_false] using idle
    | deliver w o t =>
      by_cases hv : v = w
      · subst hv
        simp only [step, Function.update_self, ite_true]
        exact (h.mono fun d hd => hdel t d hd).deliver (process o)
      · simpa only [step, Function.update_of_ne hv, hv, ite_false] using idle
    | restart w t =>
      by_cases hv : v = w
      · subst hv
        simp only [step, Function.update_self, ite_true]
        exact restart t
      · simpa only [step, Function.update_of_ne hv, hv, ite_false] using idle

end Run

end Consensus.Model

end
