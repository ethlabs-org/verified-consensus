module
public import ConsensusLeanTest.Layers.Combined.TodayLocks
public import ConsensusLeanTest.Layers.Framed.Level

@[expose] public section

/-! # Today's Goldilocks on paper

The features of the other levels together: slow and fast locks, locks that a node gives up, limits
from finality, and the head by a walk in which validators that voted twice count for all blocks. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **The protocol of the chain**, given the limits `Φ v s` of each node in each slot. -/
noncomputable def goldilocks (k c : Nat) (committee : Nat → Set V) (rank : B → Nat)
    (Φ : V → Nat → Limits B) : Parts V B :=
  let count := fun (_ : Nat) (A : Set V) => A.ncard
  (byWalkIn count rank Φ).with ((locks count committee k c).within Φ) oneProposal

/-- The others are fewer than half of the committee in every slot. -/
def FewOthers (committee : Nat → Set V) (r : Run V B) : Prop :=
  ∀ s, 2 * (r.others s).ncard < (committee s).ncard

/-- **A run of the level**: the rules of the chain, of finality, and of what nodes know, with more
than a third of the validators honest. -/
structure Runs (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B)
    (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) :
    Prop where
  ranks : rank.Injective
  chain : r.Follows (goldilocks k c committee rank fun v s => (K v s).limits f)
  finality : f.Rules (twoThirds V B)
  tied : Tied f justified K (goldilocks k c committee rank fun v s => (K v s).limits f) r honest
  enough : 3 * honestᶜ.ncard < 2 * Nat.card V

/-- **What is claimed**: the guarantees of a chain in limits. The output survives an outage if the
others are few. As in `FastLocks` and `Framed`, nothing is claimed about recovery. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V),
      Runs k c committee rank r f justified K honest →
        Guarantees f K (goldilocks k c committee rank fun v s => (K v s).limits f) r k
          (outages := FewOthers committee r)

end Consensus.Layers.Today
end
