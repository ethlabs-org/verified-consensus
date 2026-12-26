module
public import ConsensusLeanTest.Layers.Modules.Feature.Finality

@[expose] public section

/-! # Finality with a changing validator set

The votes and the offence are those of `Feature/Finality`. But who may vote for a block is now read
from the chain that ends in it, and a quorum is two thirds of these. -/

namespace Consensus.Layers.Modules.Finality

variable {V B : Type} [PartialOrder B] (f : Finality V B) (members : B → Set V)

/-- Two thirds of the members on the chain of `p.2` voted for the pair. -/
def Quorum (votes : Set (V × Nat × B)) (p : Nat × B) : Prop :=
  2 * (members p.2).ncard ≤ 3 * {v ∈ members p.2 | (v, p) ∈ votes}.ncard

/-- **The rules**, with these quorums. -/
structure ChangingRules : Prop where
  tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b
  leave : ∀ b h, 1 ≤ h → h < f.height b → ∃ T ≤ b, Quorum members (f.leaving b) (h, T)
  finalize : ∀ b h T, f.final b = some (h, T) → 1 ≤ h ∧ h < f.height b ∧ T ≤ b ∧
    Quorum members (f.leaving b) (h, T) ∧ Quorum members (f.finalizing b) (h, T)

end Consensus.Layers.Modules.Finality
end
