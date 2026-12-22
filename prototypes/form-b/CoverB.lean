import B.Conditions
import ConsensusLean.Instances.Goldilocks.Family
import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
import B.Goldilocks
import B.Epbs
import Lean
/-! # Every run covered today is covered by form B

`Consensus.Model` is today's model and `Consensus.ModelB` the same model with membership proofs. -/
open Lean Elab Tactic Meta in
/-- Close `a = b` by reflexivity, checked by the kernel alone. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)
  replaceMainGoal []
open Consensus Consensus.Model
namespace CoverB

variable {O : OutputSchema}

/-- One of today's protocols, with its vote authentication read off membership proofs. -/
abbrev conv {pub : Public} {Out : Type} (P : Protocol pub Out)
    (io : ModelB.Membership pub.n P.Role P.Body → VoteIO P.Token P.Role P.VoteData pub.n) :
    ModelB.Protocol pub Out where
  State := P.State
  Role := P.Role
  Duty := P.Duty
  Item := P.Item
  Body := P.Body
  Durable := P.Durable
  decRole := P.decRole
  decItem := P.decItem
  decBody := P.decBody
  cntItem := P.cntItem
  checks := P.voteBody
  selSpec := P.selSpec
  role := P.role
  candidateRole := P.candidateRole
  participationRole := P.participationRole
  duties := P.duties
  deliverDuties := P.deliverDuties
  init k m := P.init k (fun r => (m.own r).isSome) (io m)
  clock := P.clock
  act := P.act
  gossip := P.gossip
  process := P.process
  recordOwn := P.recordOwn
  durable := P.durable
  restore := P.restore
  out := P.out
  conflicts := P.conflicts
  isFGAtt := P.isFGAtt

/-- The same for a family. -/
abbrev IO (F : ProtocolFamily O) := (pub : Public) →
  ModelB.Membership pub.n (F pub).Role (F pub).Body →
    VoteIO (F pub).Token (F pub).Role (F pub).VoteData pub.n
abbrev convF (F : ProtocolFamily O) (io : IO F) : ModelB.ProtocolFamily O := fun pub => conv (F pub) (io pub)

variable {F : ProtocolFamily O} {io : IO F} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- Today's run `r`, with the membership proofs `proof` in place of its token issuer and verifier. -/
abbrev runB (r : Run F E) (proof : (protoOf F E).Role → Fin (Fintype.card V) → (protoOf F E).Body → Nat) :
    ModelB.Run (convF F io) E where
  faultyAt := r.faultyAt
  faultyAt_mono := r.faultyAt_mono
  horizon := r.horizon
  events := r.events
  key := r.key
  sel := r.sel
  submit := r.submit
  relay := r.relay
  hash := r.hash
  proof := proof

variable (r : Run F E) (proof : (protoOf F E).Role → Fin (Fintype.card V) → (protoOf F E).Body → Nat)

/-- A node of today's run, as one of the new run. -/
abbrev nd (n : Node (protoOf F E)) : ModelB.Node (ModelB.protoOf (convF F io) E) := ⟨n.st, n.seen⟩

theorem release_eq (k : Key (pubOf E)) (cs : List (protoOf F E).Object) :
    ∀ n : Node (protoOf F E),
      ModelB.releaseAll (ModelB.protoOf (convF F io) E) r.hash k (nd n) cs =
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
    have hnew : ModelB.releaseAll (ModelB.protoOf (convF F io) E) r.hash k (nd n) (c :: cs) =
        if releasable n.seen c then
          let q := ModelB.releaseAll (ModelB.protoOf (convF F io) E) r.hash k
            (nd ⟨(protoOf F E).recordOwn n.st c (digests r.hash c), n.seen ++ [c]⟩) cs
          (q.1, c :: q.2)
        else ModelB.releaseAll (ModelB.protoOf (convF F io) E) r.hash k (nd n) cs := rfl
    rw [hold, hnew]
    by_cases h : releasable n.seen c = true
    · rw [ite_eq_left h, ite_eq_left h]; dsimp only; rw [ih]
    · rw [ite_eq_right h, ite_eq_right h, ih]

theorem duty_eq (v : V) (d : (protoOf F E).Duty) (n : Node (protoOf F E)) :
    (runB (io := io) r proof).dutyStep v (nd n) d = (nd (r.dutyStep v n d).1, (r.dutyStep v n d).2) := by
  by_cases h : r.ownKey v ∈ r.sel ((protoOf F E).role d)
  · have ho : r.dutyStep v n d = releaseAll (protoOf F E) r.hash (r.ownKey v)
        ⟨((protoOf F E).act n.st d).1, n.seen⟩ (r.signedCandidate v d ((protoOf F E).act n.st d).2) :=
      ite_eq_left h
    have hn : (runB (io := io) r proof).dutyStep v (nd n) d =
        ModelB.releaseAll (ModelB.protoOf (convF F io) E) r.hash (r.ownKey v)
        (nd ⟨((protoOf F E).act n.st d).1, n.seen⟩)
        (r.signedCandidate v d ((protoOf F E).act n.st d).2) := ite_eq_left h
    rw [ho, hn, release_eq]
  · have ho : r.dutyStep v n d = (n, []) := ite_eq_right h
    have hn : (runB (io := io) r proof).dutyStep v (nd n) d = (nd n, []) := ite_eq_right h
    rw [ho, hn]

theorem duties_eq (v : V) (ds : List (protoOf F E).Duty) (n : Node (protoOf F E)) :
    (runB (io := io) r proof).runDuties v (nd n) ds =
      (nd (r.runDuties v n ds).1, (r.runDuties v n ds).2) := by
  suffices h : ∀ (ds : List (protoOf F E).Duty) (x : Node (protoOf F E) × List (protoOf F E).Object),
      ds.foldl (fun q d => let s := (runB (io := io) r proof).dutyStep v q.1 d; (s.1, List.append q.2 s.2))
        (nd (io := io) x.1, x.2) =
      (nd (ds.foldl (fun q d => let s := r.dutyStep v q.1 d; (s.1, List.append q.2 s.2)) x).1,
        (ds.foldl (fun q d => let s := r.dutyStep v q.1 d; (s.1, List.append q.2 s.2)) x).2) from
    h ds (n, [])
  intro ds
  induction ds with
  | nil => intro x; rfl
  | cons d ds ih =>
    intro x
    refine Eq.trans ?_ (ih ((r.dutyStep v x.1 d).1, List.append x.2 (r.dutyStep v x.1 d).2))
    exact congrArg (fun s : ModelB.Node (ModelB.protoOf (convF F io) E) × List (protoOf F E).Object =>
      ds.foldl (fun q d => let s := (runB (io := io) r proof).dutyStep v q.1 d; (s.1, List.append q.2 s.2))
        (s.1, List.append x.2 s.2)) (duty_eq r proof v d x.1)

/-- Duties, then gossip. -/
theorem finish_eq (v : V) (ds : List (protoOf F E).Duty) (n : Node (protoOf F E)) (t : Time) :
    (let q := (runB (io := io) r proof).runDuties v (nd n) ds
     let g := ModelB.releaseAll (ModelB.protoOf (convF F io) E) r.hash (r.ownKey v) q.1
       (ModelB.gossipCandidates (ModelB.protoOf (convF F io) E) q.1.st t)
     (g.1, List.append q.2 g.2)) =
    (let q := r.runDuties v n ds
     let g := releaseAll (protoOf F E) r.hash (r.ownKey v) q.1 (gossipCandidates (protoOf F E) q.1.st t)
     (nd g.1, List.append q.2 g.2)) := by
  rw [duties_eq]
  exact congrArg (fun g : ModelB.Node (ModelB.protoOf (convF F io) E) × List (protoOf F E).Object =>
    (g.1, List.append (r.runDuties v n ds).2 g.2)) (release_eq r _ _ _)

theorem tick_eq (n : Node (protoOf F E)) (v : V) (t : Time) :
    (runB (io := io) r proof).tick (nd n) v t = (nd (r.tick n v t).1, (r.tick n v t).2) := by
  by_cases h : E.awake v t = true
  · refine Eq.trans (ite_eq_left h) (Eq.trans (finish_eq (io := io) r proof v ((protoOf F E).duties t)
      ⟨(protoOf F E).clock n.st t (mempool r.inbox v t), n.seen⟩ t) ?_)
    exact congrArg (fun q : Node (protoOf F E) × List (protoOf F E).Object => (nd (io := io) q.1, q.2))
      (show _ = r.tick n v t from (ite_eq_left h).symm)
  · refine Eq.trans (ite_eq_right h) ?_
    exact congrArg (fun q : Node (protoOf F E) × List (protoOf F E).Object => (nd (io := io) q.1, q.2))
      (show _ = r.tick n v t from (ite_eq_right h).symm)

theorem deliver_eq (n : Node (protoOf F E)) (v : V) (o : (protoOf F E).Object) (t : Time) :
    (runB (io := io) r proof).deliver (nd n) v o t = (nd (r.deliver n v o t).1, (r.deliver n v o t).2) :=
  finish_eq (io := io) r proof v ((protoOf F E).deliverDuties t)
    ⟨(protoOf F E).process n.st o (digests r.hash o), List.append n.seen [o]⟩ t

variable (hio : ∀ v, io (pubOf E) ((runB (io := io) r proof).membership v) = r.voteIO v)
include hio

/-- Every node is in the same state and has seen the same objects at every cut. -/
theorem states_eq (i : Nat) (v : V) :
    (runB (io := io) r proof).stateBefore i v = nd (r.stateBefore i v) := by
  have upd : ∀ (w : V → Node (protoOf F E)) (v : V) (x : Node (protoOf F E)),
      Function.update (fun v => nd (io := io) (w v)) v (nd x) = fun u => nd (Function.update w v x u) := by
    intro w v x; funext u
    by_cases hu : u = v
    · subst hu; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne hu]
  have hstep : ∀ (w : V → Node (protoOf F E)) (e : Event V (protoOf F E).Object),
      (runB (io := io) r proof).step (fun v => nd (w v)) e = fun v => nd (r.step w e v) := by
    intro w e
    cases e with
    | tick v t =>
      exact (congrArg (fun q : ModelB.Node (ModelB.protoOf (convF F io) E) × List (protoOf F E).Object =>
        Function.update (fun v => nd (io := io) (w v)) v q.1) (tick_eq r proof (w v) v t)).trans (upd w v _)
    | deliver v o t =>
      exact (congrArg (fun q : ModelB.Node (ModelB.protoOf (convF F io) E) × List (protoOf F E).Object =>
        Function.update (fun v => nd (io := io) (w v)) v q.1) (deliver_eq r proof (w v) v o t)).trans
          (upd w v _)
    | restart v t =>
      exact upd w v ⟨(protoOf F E).restore (r.ownKey v) ((protoOf F E).durable (w v).st) t, (w v).seen⟩
  have hinit : (runB (io := io) r proof).initWorld = fun v => nd (r.initWorld v) := by
    funext v
    have hm : (fun q => (((runB (io := io) r proof).membership v).own q).isSome) =
        fun q => decide (r.ownKey v ∈ r.sel q) := by
      funext q
      change (if r.ownKey v ∈ r.sel q then some _ else none).isSome = _
      by_cases h : r.ownKey v ∈ r.sel q <;> simp [h]
    have h2 : (protoOf F E).init (r.ownKey v)
        (fun q => (((runB (io := io) r proof).membership v).own q).isSome)
        (io (pubOf E) ((runB (io := io) r proof).membership v)) =
        (protoOf F E).init (r.ownKey v) (fun q => decide (r.ownKey v ∈ r.sel q)) (r.voteIO v) := by
      rw [hm, hio v]
    exact congrArg (fun st => (⟨st, []⟩ : ModelB.Node (ModelB.protoOf (convF F io) E))) h2
  have fold : ∀ (es : List (Event V (protoOf F E).Object)) (w : V → Node (protoOf F E)),
      es.foldl (runB (io := io) r proof).step (fun v => nd (w v)) =
        fun v => nd (es.foldl r.step w v) := by
    intro es
    induction es with
    | nil => intro w; rfl
    | cons e es ih =>
      intro w
      exact (congrArg (fun x => es.foldl (runB (io := io) r proof).step x) (hstep w e)).trans (ih _)
  have hall : (runB (io := io) r proof).stateBefore i = fun v => nd (r.stateBefore i v) :=
    (congrArg (fun x => (r.events.take i).foldl (runB (io := io) r proof).step x) hinit).trans (fold _ _)
  exact congrFun hall v

end CoverB
namespace CoverB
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
theorem atB_none {F : ModelB.ProtocolFamily O} (r : ModelB.Run F E) {i : Nat} (h : r.events[i]? = none) :
    r.releasesAt i = [] := by unfold ModelB.Run.releasesAt; rw [h]
theorem atB_tick {F : ModelB.ProtocolFamily O} (r : ModelB.Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.tick v t))) :
    r.releasesAt i = (r.tick (r.stateBefore i v) v t).2 := by unfold ModelB.Run.releasesAt; rw [h]
theorem atB_deliver {F : ModelB.ProtocolFamily O} (r : ModelB.Run F E) {i : Nat} {v : V} {o} {t : Time} (h : r.events[i]? = (some (.deliver v o t))) :
    r.releasesAt i = (r.deliver (r.stateBefore i v) v o t).2 := by unfold ModelB.Run.releasesAt; rw [h]
theorem atB_restart {F : ModelB.ProtocolFamily O} (r : ModelB.Run F E) {i : Nat} {v : V} {t : Time} (h : r.events[i]? = (some (.restart v t))) :
    r.releasesAt i = [] := by unfold ModelB.Run.releasesAt; rw [h]
end At
variable {O : OutputSchema} {F : ProtocolFamily O} {io : IO F} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (r : Run F E)
  (proof : (protoOf F E).Role → Fin (Fintype.card V) → (protoOf F E).Body → Nat)
  (hio : ∀ v, io (pubOf E) ((runB (io := io) r proof).membership v) = r.voteIO v)
include hio
/-- Every event sends the same messages. -/
theorem releases_eq (i : Nat) : (runB (io := io) r proof).releasesAt i = r.releasesAt i := by
  have hs := states_eq r proof hio i
  cases h : r.events[i]? with
  | none => exact (atB_none (runB (io := io) r proof) h).trans (at_none r h).symm
  | some e =>
    cases e with
    | tick v t =>
      refine (atB_tick (runB (io := io) r proof) h).trans (Eq.trans ?_ (at_tick r h).symm)
      exact (congrArg (fun n => ((runB (io := io) r proof).tick n v t).2) (hs v)).trans
        (congrArg Prod.snd (tick_eq r proof _ v t))
    | deliver v o t =>
      refine (atB_deliver (runB (io := io) r proof) h).trans (Eq.trans ?_ (at_deliver r h).symm)
      exact (congrArg (fun n => ((runB (io := io) r proof).deliver n v o t).2) (hs v)).trans
        (congrArg Prod.snd (deliver_eq r proof _ v o t))
    | restart v t => exact (atB_restart (runB (io := io) r proof) h).trans (at_restart r h).symm

/-- What nodes read, what they have seen, and the communication log are the same. -/
theorem observed_eq : (∀ g v i, (runB (io := io) r proof).readIdx g v i = r.readIdx g v i) ∧
    (∀ v i, (runB (io := io) r proof).ViewIdx v i = r.ViewIdx v i) ∧
    (runB (io := io) r proof).log = r.log := by
  refine ⟨fun g v i => ?_, fun v i => ?_, ?_⟩
  · exact congrArg (fun n : ModelB.Node (ModelB.protoOf (convF F io) E) => (protoOf F E).out g n.st)
      (states_eq r proof hio i v)
  · exact congrArg (fun n : ModelB.Node (ModelB.protoOf (convF F io) E) =>
      {o : (protoOf F E).Object | o ∈ closure n.seen}) (states_eq r proof hio i v)
  · have hrel : (runB (io := io) r proof).releases = r.releases := by
      funext v o t
      exact congrArg (fun f : Nat → List (protoOf F E).Object => ∃ i, r.SendsAt v i t ∧ o ∈ f i)
        (funext (releases_eq r proof hio))
    exact congrArg (fun q => (⟨q, r.receives, r.inbox, (protoOf F E).isFGAtt⟩ :
      CommLog V (protoOf F E).Object)) hrel

/-- **A valid run today is valid in form B.** -/
theorem valid_eq (hv : r.ExecutionValid) : (runB (io := io) r proof).ExecutionValid := by
  refine ⟨hv.horizon_nonneg, hv.sorted, hv.nodup, hv.in_horizon, hv.honest_only, hv.tick_total,
    hv.tick_awake, hv.deliver_awake, hv.restart_at_wake, hv.wake_restart, ?_, hv.selValid,
    hv.credentials.2⟩
  intro i w o t hi o' ho' u hu hh
  obtain ⟨j, t', hj, hs, hr⟩ := hv.unforgeable i w o t hi o' ho' u hu hh
  exact ⟨j, t', hj, hs, by rw [releases_eq r proof hio]; exact hr⟩

end CoverB

namespace CoverB.Gold
open Consensus.Goldilocks Consensus.Goldilocks.AsChainShape
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- Goldilocks reads its vote authentication off membership proofs. The proof is about the vote body with
the proof itself left out (`0`). -/
noncomputable abbrev io (S : Setup) : IO (goldilocksFamily S) := fun pub m =>
  ⟨fun k q d z => decide ((goldilocksFamily S pub).claim d = some (k, q)) && m.check k q (.vote d 0) z,
    fun q d => (m.own q).map fun f => f (.vote d 0)⟩

/-- The proof for a vote is today's token for that vote. -/
def proof {S : Setup} (r : Run (goldilocksFamily S) E) :
    (protoOf (goldilocksFamily S) E).Role → Fin (Fintype.card V) →
      (protoOf (goldilocksFamily S) E).Body → Nat := fun q k b => match b with
  | .vote d _ => r.issue (k, q, d)
  | _ => (0 : Nat)

/-- Every node gets the same vote authentication as today. -/
theorem io_eq {S : Setup} (r : Run (goldilocksFamily S) E) (hv : r.VoteVerification) (v : V) :
    io S (pubOf E) ((runB (io := io S) r (proof r)).membership v) = r.voteIO v := by
  have hcheck : (io S (pubOf E) ((runB (io := io S) r (proof r)).membership v)).check =
      (r.voteIO v).check := by
    funext k q d z
    refine Bool.eq_iff_iff.2 (Iff.trans ?_ (hv.2 k q d z).symm)
    have h : ∀ (a b : Prop) [Decidable a] [Decidable b], (decide a && decide b) = true ↔ a ∧ b := by
      intro a b _ _; simp
    exact h ((goldilocksFamily S (pubOf E)).claim d = some (k, q)) (k ∈ r.sel q ∧ z = r.issue (k, q, d))
  have hown : (io S (pubOf E) ((runB (io := io S) r (proof r)).membership v)).own =
      (r.voteIO v).own := by
    funext q d
    change (if r.ownKey v ∈ r.sel q then some (proof r q (r.ownKey v)) else none).map _ =
      if r.ownKey v ∈ r.sel q then some (r.issue (r.ownKey v, q, d)) else none
    by_cases h : r.ownKey v ∈ r.sel q
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  exact congr (congrArg VoteIO.mk hcheck) hown

/-- **Goldilocks, every setup**: a valid run today is valid in form B, with the same events, states,
messages, reads and views. -/
theorem cover {S : Setup} (r : Run (goldilocksFamily S) E) (hv : r.ExecutionValid) :
    let n := runB (io := io S) r (proof r)
    n.ExecutionValid ∧ n.events = r.events ∧ (∀ i v, n.stateBefore i v = nd (r.stateBefore i v)) ∧
      (∀ i, n.releasesAt i = r.releasesAt i) ∧ n.log = r.log ∧
      (∀ g v i, n.readIdx g v i = r.readIdx g v i) ∧ ∀ v i, n.ViewIdx v i = r.ViewIdx v i :=
  have hio := io_eq r hv.credentials.1
  have ho := observed_eq r (proof r) hio
  ⟨valid_eq r _ hio hv, rfl, states_eq r _ hio, releases_eq r _ hio, ho.2.2, ho.1, ho.2.1⟩

/-- The new text of the family is today's, with its vote authentication read off membership proofs. -/
theorem family_eq (S : Setup) : Consensus.GoldilocksB.goldilocksFamily S = convF (goldilocksFamily S) (io S) := by
  funext pub; kernel_rfl
end CoverB.Gold

namespace CoverB.Epbs
open Consensus.EpbsGoldilocks
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- ePBS checks no membership itself: its vote-data type is empty. -/
noncomputable abbrev io (ep : EpbsParams) : IO (epbsFamily ep) := fun _ _ =>
  ⟨fun _ _ d _ => d.elim, fun _ d => d.elim⟩

/-- **ePBS, every parameter set**: a valid run today is valid in form B, with the same events, states,
messages, reads and views, whatever the proofs. -/
theorem cover {ep : EpbsParams} (r : Run (epbsFamily ep) E) (hv : r.ExecutionValid) (proof) :
    let n := runB (io := io ep) r proof
    n.ExecutionValid ∧ n.events = r.events ∧ (∀ i v, n.stateBefore i v = nd (r.stateBefore i v)) ∧
      (∀ i, n.releasesAt i = r.releasesAt i) ∧ n.log = r.log ∧
      (∀ g v i, n.readIdx g v i = r.readIdx g v i) ∧ ∀ v i, n.ViewIdx v i = r.ViewIdx v i :=
  have hio : ∀ v, io ep (pubOf E) ((runB (io := io ep) r proof).membership v) = r.voteIO v := fun v =>
    congr (congrArg VoteIO.mk (funext fun _ => funext fun _ => funext fun d => d.elim))
      (funext fun _ => funext fun d => d.elim)
  have ho := observed_eq r proof hio
  ⟨valid_eq r _ hio hv, rfl, states_eq r _ hio, releases_eq r _ hio, ho.2.2, ho.1, ho.2.1⟩

theorem family_eq (ep : EpbsParams) :
    Consensus.EpbsGoldilocksB.epbsFamily ep = convF (epbsFamily ep) (io ep) := by
  funext pub; kernel_rfl
end CoverB.Epbs
#print axioms CoverB.Gold.cover
#print axioms CoverB.Epbs.cover
#print axioms CoverB.Gold.family_eq
#print axioms CoverB.Epbs.family_eq
