module
public import ConsensusLeanTest.Layers.Chain.Weight
public import ConsensusLeanTest.Layers.Finality.Gadget

@[expose] public section

/-! # Finality with a validator set that changes

The chain that is voted on decides who may vote on it. `sets T` are the validator sets, given as
weights, that decide the votes for block `T`: those to leave a height with it, and those to finalize
it. If a chain counts by its current and its last set, and can move on between these two counts,
only the set that both counts share belongs to `sets T`. A vote passes with two thirds of the weight
in each of them. The rules are those of `Finality.Gadget`. -/

namespace Consensus.Layers.ValidatorSet

open Chain Finality

variable {V B : Type} [PartialOrder B]

/-- Two thirds in every set of the block. -/
def twoThirdsOfEach (sets : B → Set (V → Nat)) (T : B) (S : Set V) : Prop :=
  (sets T).Nonempty ∧ ∀ w ∈ sets T, 2 * weight w Set.univ ≤ 3 * weight w S

/-- **The condition on how sets change**: two blocks for which one height can be left have a set in
common. A rule for changing sets has to ensure this, for example by changing them only with
finality. -/
def Overlap (f : Record V B) (sets : B → Set (V → Nat)) : Prop := ∀ b b' h T T',
  Record.Passed (twoThirdsOfEach sets) (f.leaving b) (h, T) →
    Record.Passed (twoThirdsOfEach sets) (f.leaving b') (h, T') → (sets T ∩ sets T').Nonempty

/-- **Accountable safety**: if two finalized blocks are not on one chain, a third of the weight of
one of the sets that decided has committed the offence. -/
def Accountable (V B : Type) [PartialOrder B] : Prop :=
  ∀ (f : Record V B) (sets : B → Set (V → Nat)), f.Rules (twoThirdsOfEach sets) → Overlap f sets →
    f.Conflict → ∃ T, ∃ w ∈ sets T, weight w Set.univ ≤ 3 * weight w {v | f.Offends v}

end Consensus.Layers.ValidatorSet
end
