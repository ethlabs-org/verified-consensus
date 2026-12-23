module
public import ConsensusLean.Instances.Goldilocks.TableRule.Spec
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State
public import ConsensusLean.Spec.Model.Protocol

@[expose] public section

/-! # Where a protocol holds its Goldilocks node, and the chains of that node

Goldilocks and ePBS share it. The validator sets that a node shows (`TableRule/View`) are read from
these chains. -/

namespace Consensus.Goldilocks.TableRule
noncomputable section
open Model FG

/-! ## The chains of a node -/

section Node
variable {P : Params} {A : NodeAC P}

/-- The chain of the accepted block with root `r`, genesis excluded. -/
def chainOf (st : NodeState A) (r : Nat) : List (FGBlock P.n) := (st.fg.σ r).chain

/-- The finalized chain. -/
def finalChain (st : NodeState A) : List (FGBlock P.n) := chainOf st st.fg.F.root

/-- The chain of the head that the available chain gives the node at time `t`. -/
def headChain (st : NodeState A) (t : Time) : List (FGBlock P.n) :=
  chainOf st (A.head st.ac st.fg.toFrame t).root

/-- The store accepted a block whose chain is `c`. -/
def Accepted (st : NodeState A) (c : List (FGBlock P.n)) : Prop :=
  ∃ B, st.fg.blocks B.root = some B ∧ B.parent.isSome ∧ chainOf st B.root = c

/-- The child `b` of `c` contains a passing test: the signers that the transition counts for a
pending finality pair, for the target or for progress are a quorum. -/
def PassingTest (M : Mechanism) (P : Params) (c : List (FGBlock P.n)) (b : FGBlock P.n) : Prop :=
  ∃ s, M.run P.fg c = some s ∧
    let μ := b.atts.foldl ChainState.processAtt { s.1 with s := b.slot }
    ((∃ p ∈ μ.pending, Passes (M.tables P.fg c) (μ.fin p.1)) ∨ Passes (M.tables P.fg c) μ.target ∨
      Passes (M.tables P.fg c) μ.prog)

end Node

/-- Where the state of a protocol holds its Goldilocks node, and the node's clock. This is not a
report that a claim may choose: each protocol has one host, defined by naming the fields of its
state, and its headline is stated at that host. -/
structure Host {O : OutputSchema} (F : ProtocolFamily O) (pub : Public) where
  P : Params
  A : NodeAC P
  node : (F pub).State → NodeState A
  now : (F pub).State → Time

end
end Consensus.Goldilocks.TableRule
end
