module
public import ConsensusLeanTest.Layers.Combined.TodayWeights
public import ConsensusLeanTest.Layers.Framed.Obligations

@[expose] public section

/-! # Still to be proved for weights in today's Goldilocks on paper

The chain part needs nothing new: the laws of `Framed`, of today's locks and of the walk are stated
for any size that adds up, and weights add up (`Weights.WeightsCount`). The laws that take limits
from finality hold for any rule for what is enough (`Framed.FromEnough`, `Framed.RootStays`). So
what is left is about finality itself. -/

namespace Consensus.Layers.TodayWeights

open Chain Finality Framed ValidatorSet

/-- **Nothing is disputed** if branches overlap and few offend: at the first dispute the two sides
have a weighting in common, and in it a third would have offended. -/
def NoDispute : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] (f : Record V B)
  (sets : B → Set (V → Nat)), f.Rules (twoThirdsOfEach sets) → Overlap f sets →
    FewOffend f sets → ∀ h, Undisputed f (twoThirdsOfEach sets) h

/-- **One fixed weighting for all chains overlaps with itself.** -/
def FixedOverlap : Prop := ∀ (V B : Type) [PartialOrder B] (f : Record V B) (u : V → Nat),
  Overlap f fun _ => {u}

/-- **With weight 1 for everybody this is `Combined/Today`**: the same protocol, the same runs, and
the same conditions. So the claims here give those there. -/
def WeightOne : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k c : Nat),
  let one : V → Nat := fun _ => 1
  let sets : B → Set (V → Nat) := fun _ => {one}
  (∀ (committee : Nat → Set V) (rank : B → Nat) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B),
    goldilocks k c (fun _ => one) committee rank Φ dom =
      Today.goldilocks k c committee rank Φ dom) ∧
  (∀ committee rank r f justified K honest,
    Runs k c (fun _ => one) sets committee rank r f justified K honest ↔
      Today.Runs k c committee rank r f justified K honest) ∧
  (∀ (committee : Nat → Set V) (r : Run V B),
    FewOthers (fun _ => one) committee r ↔ Today.FewOthers committee r) ∧
  (∀ f : Record V B, (Overlap f sets ∧ FewOffend f sets) ↔
    3 * {v | f.Offends v}.ncard < Nat.card V) ∧
  (Claims V B k c → Today.Claims V B k c)

/-- **`Overlap` is needed.** There is a record that keeps the rules, in which nobody offends and two
finalized blocks are not on one chain: two branches with one weighting each, and not the same. -/
def OverlapNeeded : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B)
  (f : Record V B) (sets : B → Set (V → Nat)), f.Rules (twoThirdsOfEach sets) ∧ f.Conflict ∧
    (∀ v, ¬ f.Offends v) ∧ ∀ T, ∃ u, sets T = {u} ∧ 0 < weight u Set.univ

/-- **There is a run in which weights decide**, all slots are good, and nobody offends. In slot 1 a
block has a majority by weight and not by number, and a node has it as its result. And a node knows
two chains that leave one height with different blocks, and the two blocks have different
weightings: the votes that are enough for the one would not be enough for the other. -/
def WeightsAct : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (w : Nat → V → Nat) (sets : B → Set (V → Nat)) (committee : Nat → Set V) (rank : B → Nat)
  (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B),
    Runs 2 2 w sets committee rank r f justified K Set.univ ∧
    (∀ s, r.Good (goldilocks 2 2 w committee rank (fun v t => (K v t).limits f) r.domain).toCount
      s) ∧
    FewOthers w committee r ∧ Overlap f sets ∧ FewOffend f sets ∧
    (∃ v A, r.result v 1 = some A ∧
      ¬ Majority (fun _ S => S.ncard) 1 (r.look v 1 2 10).resolved (r.seen v 1 6) A) ∧
    ∃ v t, ∃ b ∈ r.has v t, ∃ b' ∈ r.has v t, ∃ h T T',
      Record.Passed (twoThirdsOfEach sets) (f.leaving b) (h, T) ∧
      Record.Passed (twoThirdsOfEach sets) (f.leaving b') (h, T') ∧
      ¬ twoThirdsOfEach sets T {v | (v, h, T') ∈ f.leaving b'}

end Consensus.Layers.TodayWeights
end
