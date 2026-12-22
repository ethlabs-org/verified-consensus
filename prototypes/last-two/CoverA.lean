import ConsensusLean.Spec.Model.Conditions
import C.ModelR.Conditions
import C.ModelA.Conditions
/-! The role of a message comes from `act`: every old run is a new run. -/
open Consensus
open Consensus.Model (Public Key Obj Msg Event pubOf Membership)
open Consensus.ModelR
namespace CoverA
variable {O : OutputSchema}
/-- An old protocol, in the new form. -/
abbrev conv {pub : Public} {Out : Type} (P : ModelR.Protocol pub Out) : ModelA.Protocol pub Out where
  State := P.State
  Role := P.Role
  Duty := P.Duty
  Item := P.Item
  Body := P.Body
  decRole := P.decRole
  decItem := P.decItem
  decBody := P.decBody
  cntItem := P.cntItem
  checks := P.checks
  selSpec := P.selSpec
  role := P.role
  participationRole := P.participationRole
  duties := P.duties
  deliverDuties := P.deliverDuties
  init := P.init
  clock := P.clock
  gossip := P.gossip
  process := P.process
  recordOwn := P.recordOwn
  out := P.out
  conflicts := P.conflicts
  slow := P.slow
  act s d := ((P.act s d).1, (P.act s d).2.map fun mc => (P.candidateRole d mc.1, mc.1, mc.2))
  restart := P.restart
abbrev convF (F : ModelR.ProtocolFamily O) : ModelA.ProtocolFamily O := fun pub => conv (F pub)

variable {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- The old run `r`, as a run of the new model. -/
abbrev runB (r : Run F E) :
    ModelA.Run (convF F) E where
  faultyAt := r.faultyAt
  faultyAt_mono := r.faultyAt_mono
  horizon := r.horizon
  events := r.events
  key := r.key
  sel := r.sel
  submit := r.submit
  relay := r.relay
  hash := r.hash
  proof := r.proof

variable (r : Run F E)

/-- A node of today's run, as one of the new run. -/
abbrev nd (n : Node (protoOf F E)) : ModelA.Node (ModelA.protoOf (convF F) E) := ⟨n.st, n.seen⟩

theorem release_eq (k : Key (pubOf E)) (cs : List (protoOf F E).Object) :
    ∀ n : Node (protoOf F E),
      ModelA.releaseAll (ModelA.protoOf (convF F) E) r.hash k (nd n) cs =
        (nd (releaseAll (protoOf F E) r.hash k n cs).1, (releaseAll (protoOf F E) r.hash k n cs).2) := by
  induction cs with
  | nil => intro n; rfl
  | cons c cs ih =>
    intro n
    have hold : releaseAll (protoOf F E) r.hash k n (c :: cs) =
        if releasable n.seen c then
          let q := releaseAll (protoOf F E) r.hash k
            ⟨(protoOf F E).recordOwn n.st c (digests r.hash c), n.seen ++ [c]⟩ cs
          (q.1, c :: q.2)
        else releaseAll (protoOf F E) r.hash k n cs := rfl
    have hnew : ModelA.releaseAll (ModelA.protoOf (convF F) E) r.hash k (nd n) (c :: cs) =
        if releasable n.seen c then
          let q := ModelA.releaseAll (ModelA.protoOf (convF F) E) r.hash k
            (nd ⟨(protoOf F E).recordOwn n.st c (digests r.hash c), n.seen ++ [c]⟩) cs
          (q.1, c :: q.2)
        else ModelA.releaseAll (ModelA.protoOf (convF F) E) r.hash k (nd n) cs := rfl
    rw [hold, hnew]
    by_cases h : releasable n.seen c = true
    · rw [ite_eq_left h, ite_eq_left h]; dsimp only; rw [ih]
    · rw [ite_eq_right h, ite_eq_right h, ih]

theorem signed_eq (v : V) (d : (protoOf F E).Duty)
    (l : List (Msg (protoOf F E).Item (protoOf F E).Body × List (protoOf F E).Object)) :
    (runB r).signedCandidate v d (l.map fun mc => ((protoOf F E).candidateRole d mc.1, mc.1, mc.2)) =
      r.signedCandidate v d l := by
  by_cases h : r.ownKey v ∈ r.sel ((protoOf F E).role d)
  · refine (ite_eq_left h).trans (Eq.trans ?_ (ite_eq_left h).symm)
    exact List.filterMap_map ..
  · exact (ite_eq_right h).trans (ite_eq_right h).symm

theorem duty_eq (v : V) (d : (protoOf F E).Duty) (n : Node (protoOf F E)) :
    (runB r).dutyStep v (nd n) d = (nd (r.dutyStep v n d).1, (r.dutyStep v n d).2) := by
  by_cases h : r.ownKey v ∈ r.sel ((protoOf F E).role d)
  · have ho : r.dutyStep v n d = releaseAll (protoOf F E) r.hash (r.ownKey v)
        ⟨((protoOf F E).act n.st d).1, n.seen⟩ (r.signedCandidate v d ((protoOf F E).act n.st d).2) :=
      ite_eq_left h
    have hn : (runB r).dutyStep v (nd n) d =
        ModelA.releaseAll (ModelA.protoOf (convF F) E) r.hash (r.ownKey v)
        (nd ⟨((protoOf F E).act n.st d).1, n.seen⟩)
        ((runB r).signedCandidate v d (((protoOf F E).act n.st d).2.map
          fun mc => ((protoOf F E).candidateRole d mc.1, mc.1, mc.2))) := ite_eq_left h
    rw [ho, hn, signed_eq, release_eq]
  · have ho : r.dutyStep v n d = (n, []) := ite_eq_right h
    have hn : (runB r).dutyStep v (nd n) d = (nd n, []) := ite_eq_right h
    rw [ho, hn]

theorem duties_eq (v : V) (ds : List (protoOf F E).Duty) (n : Node (protoOf F E)) :
    (runB r).runDuties v (nd n) ds =
      (nd (r.runDuties v n ds).1, (r.runDuties v n ds).2) := by
  suffices h : ∀ (ds : List (protoOf F E).Duty) (x : Node (protoOf F E) × List (protoOf F E).Object),
      ds.foldl (fun q d => let s := (runB r).dutyStep v q.1 d; (s.1, List.append q.2 s.2))
        (nd x.1, x.2) =
      (nd (ds.foldl (fun q d => let s := r.dutyStep v q.1 d; (s.1, List.append q.2 s.2)) x).1,
        (ds.foldl (fun q d => let s := r.dutyStep v q.1 d; (s.1, List.append q.2 s.2)) x).2) from
    h ds (n, [])
  intro ds
  induction ds with
  | nil => intro x; rfl
  | cons d ds ih =>
    intro x
    refine Eq.trans ?_ (ih ((r.dutyStep v x.1 d).1, List.append x.2 (r.dutyStep v x.1 d).2))
    exact congrArg (fun s : ModelA.Node (ModelA.protoOf (convF F) E) × List (protoOf F E).Object =>
      ds.foldl (fun q d => let s := (runB r).dutyStep v q.1 d; (s.1, List.append q.2 s.2))
        (s.1, List.append x.2 s.2)) (duty_eq r v d x.1)

/-- Duties, then gossip. -/
theorem finish_eq (v : V) (ds : List (protoOf F E).Duty) (n : Node (protoOf F E)) (t : Time) :
    (let q := (runB r).runDuties v (nd n) ds
     let g := ModelA.releaseAll (ModelA.protoOf (convF F) E) r.hash (r.ownKey v) q.1
       (ModelA.gossipCandidates (ModelA.protoOf (convF F) E) q.1.st t)
     (g.1, List.append q.2 g.2)) =
    (let q := r.runDuties v n ds
     let g := releaseAll (protoOf F E) r.hash (r.ownKey v) q.1 (gossipCandidates (protoOf F E) q.1.st t)
     (nd g.1, List.append q.2 g.2)) := by
  rw [duties_eq]
  exact congrArg (fun g : ModelA.Node (ModelA.protoOf (convF F) E) × List (protoOf F E).Object =>
    (g.1, List.append (r.runDuties v n ds).2 g.2)) (release_eq r _ _ _)

theorem tick_eq (n : Node (protoOf F E)) (v : V) (t : Time) :
    (runB r).tick (nd n) v t = (nd (r.tick n v t).1, (r.tick n v t).2) := by
  by_cases h : E.awake v t = true
  · refine Eq.trans (ite_eq_left h) (Eq.trans (finish_eq r v ((protoOf F E).duties t)
      ⟨(protoOf F E).clock n.st t (mempool r.inbox v t), n.seen⟩ t) ?_)
    exact congrArg (fun q : Node (protoOf F E) × List (protoOf F E).Object => (nd q.1, q.2))
      (show _ = r.tick n v t from (ite_eq_left h).symm)
  · refine Eq.trans (ite_eq_right h) ?_
    exact congrArg (fun q : Node (protoOf F E) × List (protoOf F E).Object => (nd q.1, q.2))
      (show _ = r.tick n v t from (ite_eq_right h).symm)

theorem deliver_eq (n : Node (protoOf F E)) (v : V) (o : (protoOf F E).Object) (t : Time) :
    (runB r).deliver (nd n) v o t = (nd (r.deliver n v o t).1, (r.deliver n v o t).2) :=
  finish_eq r v ((protoOf F E).deliverDuties t)
    ⟨(protoOf F E).process n.st o (digests r.hash o), List.append n.seen [o]⟩ t


/-- Every node is in the same state and has seen the same objects at every cut. -/
theorem states_eq (i : Nat) (v : V) :
    (runB r).stateBefore i v = nd (r.stateBefore i v) := by
  have upd : ∀ (w : V → Node (protoOf F E)) (v : V) (x : Node (protoOf F E)),
      Function.update (fun v => nd (w v)) v (nd x) = fun u => nd (Function.update w v x u) := by
    intro w v x; funext u
    by_cases hu : u = v
    · subst hu; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne hu]
  have hstep : ∀ (w : V → Node (protoOf F E)) (e : Event V (protoOf F E).Object),
      (runB r).step (fun v => nd (w v)) e = fun v => nd (r.step w e v) := by
    intro w e
    cases e with
    | tick v t =>
      exact (congrArg (fun q : ModelA.Node (ModelA.protoOf (convF F) E) × List (protoOf F E).Object =>
        Function.update (fun v => nd (w v)) v q.1) (tick_eq r (w v) v t)).trans (upd w v _)
    | deliver v o t =>
      exact (congrArg (fun q : ModelA.Node (ModelA.protoOf (convF F) E) × List (protoOf F E).Object =>
        Function.update (fun v => nd (w v)) v q.1) (deliver_eq r (w v) v o t)).trans
          (upd w v _)
    | restart v t =>
      exact upd w v ⟨(protoOf F E).restart (r.ownKey v) (w v).st t, (w v).seen⟩
  have hinit : (runB r).initWorld = fun v => nd (r.initWorld v) := rfl
  have fold : ∀ (es : List (Event V (protoOf F E).Object)) (w : V → Node (protoOf F E)),
      es.foldl (runB r).step (fun v => nd (w v)) =
        fun v => nd (es.foldl r.step w v) := by
    intro es
    induction es with
    | nil => intro w; rfl
    | cons e es ih =>
      intro w
      exact (congrArg (fun x => es.foldl (runB r).step x) (hstep w e)).trans (ih _)
  have hall : (runB r).stateBefore i = fun v => nd (r.stateBefore i v) :=
    (congrArg (fun x => (r.events.take i).foldl (runB r).step x) hinit).trans (fold _ _)
  exact congrFun hall v

end CoverA
namespace CoverA
section At
variable {O : OutputSchema} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
theorem at_none {F : ProtocolFamily O} (r : Run F E) {i : Nat} (h : r.events[i]? = none) :
    r.releasesAt i = [] := by unfold Run.releasesAt; rw [h]
theorem at_tick {F : ProtocolFamily O} (r : Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.tick v t))) :
    r.releasesAt i = (r.tick (r.stateBefore i v) v t).2 := by unfold Run.releasesAt; rw [h]
theorem at_deliver {F : ProtocolFamily O} (r : Run F E) {i : Nat} {v : V} {o} {t : Time} (h : r.events[i]? = (some (.deliver v o t))) :
    r.releasesAt i = (r.deliver (r.stateBefore i v) v o t).2 := by unfold Run.releasesAt; rw [h]
theorem at_restart {F : ProtocolFamily O} (r : Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.restart v t))) :
    r.releasesAt i = [] := by unfold Run.releasesAt; rw [h]
theorem atB_none {F : ModelA.ProtocolFamily O} (r : ModelA.Run F E) {i : Nat} (h : r.events[i]? = none) :
    r.releasesAt i = [] := by unfold ModelA.Run.releasesAt; rw [h]
theorem atB_tick {F : ModelA.ProtocolFamily O} (r : ModelA.Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.tick v t))) :
    r.releasesAt i = (r.tick (r.stateBefore i v) v t).2 := by unfold ModelA.Run.releasesAt; rw [h]
theorem atB_deliver {F : ModelA.ProtocolFamily O} (r : ModelA.Run F E) {i : Nat} {v : V} {o} {t : Time} (h : r.events[i]? = (some (.deliver v o t))) :
    r.releasesAt i = (r.deliver (r.stateBefore i v) v o t).2 := by unfold ModelA.Run.releasesAt; rw [h]
theorem atB_restart {F : ModelA.ProtocolFamily O} (r : ModelA.Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.restart v t))) :
    r.releasesAt i = [] := by unfold ModelA.Run.releasesAt; rw [h]
end At
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (r : Run F E)
/-- Every event sends the same messages. -/
theorem releases_eq (i : Nat) : (runB r).releasesAt i = r.releasesAt i := by
  have hs := states_eq r i
  cases h : r.events[i]? with
  | none => exact (atB_none (runB r) h).trans (at_none r h).symm
  | some e =>
    cases e with
    | tick v t =>
      refine (atB_tick (runB r) h).trans (Eq.trans ?_ (at_tick r h).symm)
      exact (congrArg (fun n => ((runB r).tick n v t).2) (hs v)).trans
        (congrArg Prod.snd (tick_eq r _ v t))
    | deliver v o t =>
      refine (atB_deliver (runB r) h).trans (Eq.trans ?_ (at_deliver r h).symm)
      exact (congrArg (fun n => ((runB r).deliver n v o t).2) (hs v)).trans
        (congrArg Prod.snd (deliver_eq r _ v o t))
    | restart v t => exact (atB_restart (runB r) h).trans (at_restart r h).symm

/-- What nodes read, what they have seen, and the communication log are the same. -/
theorem observed_eq : (∀ g v i, (runB r).readIdx g v i = r.readIdx g v i) ∧
    (∀ v i, (runB r).ViewIdx v i = r.ViewIdx v i) ∧
    (runB r).log = r.log := by
  refine ⟨fun g v i => ?_, fun v i => ?_, ?_⟩
  · exact congrArg (fun n : ModelA.Node (ModelA.protoOf (convF F) E) => (protoOf F E).out g n.st)
      (states_eq r i v)
  · exact congrArg (fun n : ModelA.Node (ModelA.protoOf (convF F) E) =>
      {o : (protoOf F E).Object | o ∈ closure n.seen}) (states_eq r i v)
  · have hrel : (runB r).releases = r.releases := by
      funext v o t
      exact congrArg (fun f : Nat → List (protoOf F E).Object => ∃ i, r.SendsAt v i t ∧ o ∈ f i)
        (funext (releases_eq r))
    exact congrArg (fun q => (⟨q, r.receives, r.inbox, (protoOf F E).slow⟩ :
      CommLog V (protoOf F E).Object)) hrel

/-- **A valid run of the old model is valid in the new model.** -/
theorem valid_eq (hv : r.ExecutionValid) : (runB r).ExecutionValid := by
  refine ⟨hv.horizon_nonneg, hv.sorted, hv.nodup, hv.in_horizon, hv.honest_only, hv.tick_total,
    hv.tick_awake, hv.deliver_awake, hv.restart_at_wake, hv.wake_restart, ?_, hv.selValid,
    hv.credentials⟩
  intro i w o t hi o' ho' u hu hh
  obtain ⟨j, t', hj, hs, hr⟩ := hv.unforgeable i w o t hi o' ho' u hu hh
  exact ⟨j, t', hj, hs, by rw [releases_eq r]; exact hr⟩

end CoverA
#print axioms CoverA.valid_eq
#print axioms CoverA.observed_eq
#print axioms CoverA.states_eq
