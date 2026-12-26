module
public import ConsensusLeanTest.Layers.Modules.Feature.ChangingSet

@[expose] public section

/-! # What has to be proved about finality with a changing validator set -/

namespace Consensus.Layers.Modules.Finality

/-- **Accountable safety while the set changes.** Two finalized blocks on different chains name two
blocks `T` and `T'` for which quorums voted at one height. The more members `T` and `T'` share, the
more of them have committed the offence: a third if the two sets are the same, and possibly nobody
if they share two thirds or less. -/
def AccountableChanging : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] (f : Finality V B)
  (members : B → Set V), f.ChangingRules members → ∀ b b' p p', f.final b = some p →
    f.final b' = some p' → ¬ OneChain p.2 p'.2 → ∃ T T', T ≠ T' ∧
      2 * (members T).ncard + 2 * (members T').ncard ≤
        3 * (members T ∪ members T').ncard + 3 * {v ∈ members T ∩ members T' | f.Offends v}.ncard

end Consensus.Layers.Modules.Finality
end
