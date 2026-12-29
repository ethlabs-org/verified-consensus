module
public import ConsensusLeanLayers.Combined.TodayLocks
public import ConsensusLeanLayers.Framed.Level
public import ConsensusLeanLayers.TwoProposers.Ballot

@[expose] public section

/-! # Today's Goldilocks on paper

**Not certified**: what we certify is in `Challenge.lean` (`layers/DESIGN.md`).

The features of the other levels together: slow and fast locks, locks that a node gives up, limits
from finality, and the head by a walk in which validators that voted twice count for all blocks. A
faulty proposer may make two proposals, and nodes treat them as in `twoProposals`. A voter looks for
its head only among blocks that came before the vote freeze or with a proposal (`Run.domain`),
unless it may stop at none of these.

Left out: optimistic locks and weights. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **The protocol of the chain**, given the limits `Φ v t` of each node at each time, and the vote
domain `dom v s` of node `v` in slot `s + 1`. -/
noncomputable def goldilocks (k c : Nat) (committee : Nat → Set V) (rank : B → Nat)
    (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) : Parts V B :=
  let count := fun (_ : Nat) (A : Set V) => A.ncard
  (byWalkIn count rank Φ dom).with ((locks count committee k c).within Φ) twoProposals

/-- The others are fewer than half of the committee in every slot from `g` on. -/
def FewOthers (committee : Nat → Set V) (r : Run V B) (g : Nat := 0) : Prop :=
  Chain.FewOthers (fun _ A => A.ncard) committee r.others g

/-- **A run of the level**: the rules of the chain, of finality, and of what nodes know, with more
than a third of the validators honest. -/
structure Runs (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B)
    (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) :
    Prop where
  ranks : rank.Injective
  chain : r.Follows (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain)
  finality : f.Rules (twoThirds V B)
  tied : Tied f justified K
    ((goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain).locked r) r honest
  enough : 3 * honestᶜ.ncard < 2 * Nat.card V

/-- **What is claimed**: the guarantees of a chain in limits. The output survives an outage if the
others are few. Recovery asks for more than good slots: `TodayRecovery` states it. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V),
      Runs k c committee rank r f justified K honest →
        Guarantees f K (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain) r k
          (outages := FewOthers committee r) (frozen := True)

end Consensus.Layers.Today
end
