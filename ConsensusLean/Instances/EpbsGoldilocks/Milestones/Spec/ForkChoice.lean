module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice

@[expose] public section

/-! # Conditions of the head walk that only tests use

The walk itself is in `Spec/ForkChoice`; no certified statement reads this file. -/

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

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
