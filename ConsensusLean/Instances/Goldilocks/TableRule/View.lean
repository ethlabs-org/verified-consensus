module
public import ConsensusLean.Spec.Dynamic.Correct
public import ConsensusLean.Instances.Goldilocks.TableRule.Statement

@[expose] public section

/-! # The validator sets of a Goldilocks node

A step is a block on its parent chain. It is decided with the tables of the parent chain. A node has
taken it when its store accepted the block, and it is final when the finalized chain contains it and
a test in it passed. A next step is any block on the head's chain. -/

namespace Consensus.Goldilocks.TableRule
noncomputable section
open Model FG

variable {O : OutputSchema} {F : ProtocolFamily O}

/-- The validator sets of the node that `N` finds in a protocol's state, counting with `M`. -/
def Host.view {pub : Public} (M : Mechanism) (N : Host F pub) : Dynamic.SetView F pub where
  Step := List (FGBlock N.P.n) × FGBlock N.P.n
  sets s := M.tables N.P.fg s.1
  taken st s := Accepted (N.node st) (s.1 ++ [s.2])
  final st s := s.1 ++ [s.2] <+: finalChain (N.node st) ∧ PassingTest M N.P s.1 s.2
  requests st := requests (finalChain (N.node st))
  next st s := s.1 = headChain (N.node st) (N.now st)

/-- The node counts with `M`, among all validators: so `view M` shows the sets that it really
uses. -/
def Host.CountsWith {pub : Public} (N : Host F pub) (M : Mechanism) : Prop :=
  N.P.n = pub.n ∧ N.P.fg.quorum = M.quorum N.P.fg

/-- The same at every number of validators; without validators there is nothing to show. -/
def views (M : Mechanism) (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub) (pub : Public) :
    Dynamic.SetView F pub :=
  if hn : 1 ≤ pub.n then (N pub hn).view M else
    { Step := Empty, sets := fun _ => [], taken := fun _ _ => False, final := fun _ _ => False
      requests := fun _ => [], next := fun _ _ => False }

end
end Consensus.Goldilocks.TableRule
end
