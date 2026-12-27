module
public import ConsensusLean.Milestones.Shape.Compile
public import ConsensusLean.Instances.Goldilocks.Spec.Engine.Adapter

@[expose] public section

/-! # A node as a chain shape

`Ops` lists the steps of an engine node; this file puts them into a `ChainShape`. -/

namespace Consensus.Goldilocks.NodeAsChainShape

open Blocks Shape
open Model (Public Msg)

variable {K I B O : Type} [DecidableEq I]

/-- Shape operations with a fixed wire type and an explicit state type. -/
structure Ops (n : Nat) (K I B O State : Type) where
  init : Fin n → (ShapeRole K → Bool) → State
  clock : State → Time → State
  propose : State → Slot → State × Option (ParentRef × I × List (ShapeObj n K I B))
  pollPropose : State → Time → State × Option (ParentRef × Nat × I × List (ShapeObj n K I B))
  poll : State → Time → State × Option (B × List (ShapeObj n K I B))
  pollBatch : State → Time → State × List (B × List (ShapeObj n K I B))
  gossip : State → Time → List (Msg (Header I) B × List (ShapeObj n K I B))
  process : State → ShapeObj n K I B → List (Header I × Nat) → State
  recordOwn : State → ShapeObj n K I B → List (Header I × Nat) → State
  restore : Fin n → State → Time → State
  out : O → State → Chain I

/-- Assemble a polling and slot-proposing chain shape. -/
def shape {pub : Public} [Countable I] [DecidableEq B] (k : Skeleton pub.n)
    {S : Type} (g : Ops pub.n k.Kind I B O S)
    (role : ShapeDuty k.Kind → Msg (Header I) B → Option (ShapeRole k.Kind))
    (conflict : ShapeObj pub.n k.Kind I B → ShapeObj pub.n k.Kind I B → Bool)
    (fg : ShapeObj pub.n k.Kind I B → Prop) : ChainShape pub O I where
  skel := k
  State := S
  Body := B
  Durable := S
  decBody := inferInstance
  candidateRole := role
  init := g.init
  clock := g.clock
  propose := g.propose
  act := fun st _ _ => (st, none)
  pollPropose := g.pollPropose
  poll := g.poll
  pollBatch := g.pollBatch
  gossip := g.gossip
  process := g.process
  recordOwn := g.recordOwn
  durable := id
  restore := g.restore
  out := g.out
  conflicts := conflict
  slow := fg

/-- Lift nonempty-node operations to a public shape. At zero keys it sends and reads nothing. -/
def familyOps {n : Nat} {S : (1 ≤ n) → Type}
    (G : (hn : 1 ≤ n) → Ops n K I B O (S hn)) :
    Ops n K I B O ((hn : 1 ≤ n) → S hn) where
  init k m hn := (G hn).init k m
  clock st t hn := (G hn).clock (st hn) t
  propose st s :=
    if hn : 1 ≤ n then (fun _ => ((G hn).propose (st hn) s).1, ((G hn).propose (st hn) s).2)
    else (st, none)
  pollPropose st t :=
    if hn : 1 ≤ n then
      (fun _ => ((G hn).pollPropose (st hn) t).1, ((G hn).pollPropose (st hn) t).2)
    else (st, none)
  poll st t :=
    if hn : 1 ≤ n then (fun _ => ((G hn).poll (st hn) t).1, ((G hn).poll (st hn) t).2)
    else (st, none)
  pollBatch st t :=
    if hn : 1 ≤ n then (fun _ => ((G hn).pollBatch (st hn) t).1, ((G hn).pollBatch (st hn) t).2)
    else (st, [])
  gossip st t := if hn : 1 ≤ n then (G hn).gossip (st hn) t else []
  process st o hs hn := (G hn).process (st hn) o hs
  recordOwn st o hs hn := (G hn).recordOwn (st hn) o hs
  restore k d t hn := (G hn).restore k (d hn) t
  out g st := if hn : 1 ≤ n then (G hn).out g (st hn) else []

end Consensus.Goldilocks.NodeAsChainShape

end
