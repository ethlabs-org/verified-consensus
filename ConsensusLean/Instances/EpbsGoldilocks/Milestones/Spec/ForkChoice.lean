module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice

@[expose] public section

/-! # Reads and conditions of the head walk that only proofs and tests use

The walk itself is in `Spec/ForkChoice`; no certified statement reads this file. -/

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {α : Type}

/-- Both roles use the same strict freeze on the existing four-delay clock. -/
noncomputable def mergedRead (sp : Goldilocks.AC.ACParams) (origin : Nat) (pool : Pool n α)
    (decls : List (Declaration n α)) (stamp : Ballot n α → Goldilocks.AC.ETime)
    (verifiedAssigned resolved : Ballot n α → Prop) : Declaration n α :=
  let cut := Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (origin + 1))
  (Pool.read pool origin cut stamp).merge origin decls verifiedAssigned resolved

namespace ForkChoice

/-- At the next slot, neither an origin sample nor a wildcard supplies direct support. -/
def directSplit (B : Beacon n) (ptc : PtcCount n)
    (viable : Node → Prop) (signed : Envelope n → Prop) (digest : Nat → Nat) : Prop :=
  viable ⟨B.root, .full⟩ ∧ FullHeld signed digest B ∧ directMajority B ptc

/-- The waiver looks up the beacon's parent root, not the beacon carrying the payload. -/
def parentViable (Φ : Frame n) (B : Beacon n) : Prop :=
  ∃ P ∈ Φ.viableHeads, B.parent = some P.root

end ForkChoice

end Consensus.EpbsGoldilocks

end
