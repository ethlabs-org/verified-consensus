module
public import ConsensusLean.Spec.Model.Run

@[expose] public section

/-! # When slashing protection would fire (L1)

Slashing protection (`protects`) rejects an own-signed candidate that conflicts with itself or
with an own-signed object the node has seen. The engine does not apply it: whether honest code
signs a conflicting pair is the protocol's business. `guardRefusalsAt i` lists the candidates of
event `i` that `protects` rejects at their turn in release, in the order and against the `seen`
log the engine uses (`Run.tick`, `Run.deliver`), whether or not the release check
(`releasable`) passes. `GuardIdle` says no event has such a candidate: the protocol's
own rules keep its honest nodes from signing a conflicting pair, which is how a protocol
establishes non-framing (`Shape.GuardIdleAlways`). -/

namespace Consensus.Model

/-- Slashing protection, generic over the protocol's `conflicts`: a candidate
signed by the own key `k` fails it if it conflicts with itself or, in either
order, with an object signed by `k` in the closure of `seen`. Other candidates
pass (engine candidates are own-signed or unsigned). The engine does not apply
it; `Run.GuardIdle` states that every candidate passes. -/
def protects {pub : Public} {Out : Type} (P : Protocol pub Out) (k : Key pub)
    (seen : List P.Object) (c : P.Object) : Bool :=
  if c.signer? = some k then
    !(P.conflicts c c) &&
      (closure seen).all fun o => o.signer? != some k || !(P.conflicts c o || P.conflicts o c)
  else true

/-- The candidates `cs` that slashing protection rejects when the node with own key `k` releases
them in order from node `nd`, as `releaseAll` does: each candidate is checked by `protects` against
the `seen` log at its turn, which holds the candidates released before it, whether or not the
candidate is `releasable`. -/
def guardRefusals {pub : Public} {Out : Type} (P : Protocol pub Out) (hash : P.Item → Nat)
    (k : Key pub) : Node P → List P.Object → List P.Object
  | _, [] => []
  | nd, c :: cs =>
    (if protects P k nd.seen c then [] else [c]) ++
      guardRefusals P hash k (releaseAll P hash k nd [c]).1 cs

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
  {E : Env V}

namespace Run

variable (rho : Run F E)

/-- The candidates of duty `d` of node `v` at node `nd` that slashing protection rejects: the
candidates `dutyStep` releases from, each checked with `protects` at its turn. An unselected
duty has none. -/
def dutyRefusals (v : V) (nd : Node (protoOf F E)) (d : (protoOf F E).Duty) :
    List (protoOf F E).Object :=
  if rho.ownKey v ∈ rho.sel ((protoOf F E).role d) then
    let a := (protoOf F E).act nd.st d
    guardRefusals (protoOf F E) rho.hash (rho.ownKey v) ⟨a.1, nd.seen⟩ (rho.signedCandidate v d a.2)
  else []

/-- The refused candidates of the duties `ds` of node `v`, run one after the other from node `nd`
as `runDuties` runs them. -/
def runDutiesRefusals (v : V) : Node (protoOf F E) → List (protoOf F E).Duty →
    List (protoOf F E).Object
  | _, [] => []
  | nd, d :: ds => rho.dutyRefusals v nd d ++ runDutiesRefusals v (rho.dutyStep v nd d).1 ds

/-- The refused candidates of a tick (`Run.tick`): of its duties from the post-clock node, then of
the gossip from the node they leave. An asleep tick has none. -/
def tickRefusals (nd : Node (protoOf F E)) (v : V) (t : Time) : List (protoOf F E).Object :=
  let nd₁ : Node (protoOf F E) := ⟨(protoOf F E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩
  if E.awake v t then
    let r := rho.runDuties v nd₁ ((protoOf F E).duties t)
    rho.runDutiesRefusals v nd₁ ((protoOf F E).duties t) ++
      guardRefusals (protoOf F E) rho.hash (rho.ownKey v) r.1
        (gossipCandidates (protoOf F E) r.1.st t)
  else []

/-- The refused candidates of an accepted arrival (`Run.deliver`): of the delivery duties from the
processed node, then of the gossip from the node they leave. -/
def deliverRefusals (nd : Node (protoOf F E)) (v : V) (o : (protoOf F E).Object) (t : Time) :
    List (protoOf F E).Object :=
  let nd₁ : Node (protoOf F E) :=
    ⟨(protoOf F E).process nd.st o (digests rho.hash o), nd.seen ++ [o]⟩
  let r := rho.runDuties v nd₁ ((protoOf F E).deliverDuties t)
  rho.runDutiesRefusals v nd₁ ((protoOf F E).deliverDuties t) ++
    guardRefusals (protoOf F E) rho.hash (rho.ownKey v) r.1
      (gossipCandidates (protoOf F E) r.1.st t)

/-- The candidates that slashing protection rejects at the event at index `i`, from the world
before it (a restart has none). -/
def guardRefusalsAt (i : Nat) : List (protoOf F E).Object :=
  match rho.events[i]? with
  | some (.tick v t) => rho.tickRefusals (rho.stateBefore i v) v t
  | some (.deliver v o t) => rho.deliverRefusals (rho.stateBefore i v) v o t
  | _ => []

/-- **Slashing protection would never fire** on run `rho`: no event has an own-signed candidate
that conflicts with itself or with the node's own signatures, so the engine releases what it would
release with the guard. -/
def GuardIdle : Prop := ∀ i, rho.guardRefusalsAt i = []

end Run

end Consensus.Model

end
