module
public import ConsensusLeanTest.Layers.Steps.ValidatorSet.Obligations

public section

/-! # The obligations give accountable safety with a changing set -/

namespace Consensus.Layers.Steps.ValidatorSet

open Finality

theorem accountable (h : ConflictShows) (hm : WeightsMeet) {V B : Type} [Finite V]
    [PartialOrder B] : Accountable V B := by
  intro f sets hf ho hc
  obtain ⟨b, b', n, T, T', S, S', h1, h2, hS, hS', hsub⟩ := h V B f _ hf hc
  obtain ⟨w, hw, hw'⟩ := ho b b' n T T' h1 h2
  exact ⟨T, w, hw, hm V w S S' _ (hS.2 w hw) (hS'.2 w hw') hsub⟩

end Consensus.Layers.Steps.ValidatorSet
end
