module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State

@[expose] public section

/-! # The certificates of a height

A block finalizes a pending pair, justifies its height, or leaves it by a timeout. Each is a quorum
of the rule at the chain up to the block. -/

namespace Consensus.Goldilocks.FG

/-- The state in which `B` is counted: its attestations are added, its height events have not
run. -/
def FGParams.counting (gp : FGParams) (σ : ChainState gp.n) (B : FGBlock gp.n) : ChainState gp.n :=
  B.atts.foldl ChainState.processAtt { σ with s := B.slot }

/-- The block `B` on the chain `c` finalizes the pair `(j, x)` with the signers `A`. The chain has
already left height `j`, so the rule may be a later one than the one that left `j`. -/
def FGParams.FinalizesBy (gp : FGParams) (c : List (FGBlock gp.n)) (B : FGBlock gp.n) (j x : Nat)
    (A : Finset (Fin gp.n)) : Prop :=
  ∃ σ σ', gp.chainState c = some σ ∧ gp.stateTransition σ B = some σ' ∧ gp.quorum.On (c ++ [B]) A ∧
    (j, x) ∈ σ.pending ∧ A = (gp.counting σ B).fin j ∧ σ'.hF = j ∧ σ'.F = x

/-- The block `B` on the chain `c` justifies height `j`, whose entry is `x`, by the target set. -/
def FGParams.JustifiesBy (gp : FGParams) (c : List (FGBlock gp.n)) (B : FGBlock gp.n) (j x : Nat)
    (A : Finset (Fin gp.n)) : Prop :=
  ∃ σ σ', gp.chainState c = some σ ∧ gp.stateTransition σ B = some σ' ∧ gp.quorum.On (c ++ [B]) A ∧
    σ.h = j ∧ σ.Th = x ∧ σ'.hj = j ∧ A = (gp.counting σ B).target

/-- The block `B` on the chain `c` leaves height `j`, whose entry is `x`: it justifies, or it times
out by the progress set. -/
def FGParams.LeavesBy (gp : FGParams) (c : List (FGBlock gp.n)) (B : FGBlock gp.n) (j x : Nat)
    (A : Finset (Fin gp.n)) : Prop :=
  gp.JustifiesBy c B j x A ∨
  ∃ σ σ', gp.chainState c = some σ ∧ gp.stateTransition σ B = some σ' ∧ gp.quorum.On (c ++ [B]) A ∧
    σ.h = j ∧ σ.Th = x ∧ σ'.h = j + 1 ∧ σ'.hj ≠ j ∧ A = (gp.counting σ B).prog

end Consensus.Goldilocks.FG

end
