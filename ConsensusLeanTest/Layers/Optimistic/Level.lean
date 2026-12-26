module
public import ConsensusLeanTest.Layers.Combined.Today
public import ConsensusLeanTest.Layers.Optimistic.Rule

@[expose] public section

/-! # Today's Goldilocks on paper, with optimistic confirmation

`Combined.Today` and one feature more, which is on by default today. It needs the head of that
level, in which validators that voted twice count for every block.

Left out: weights. -/

namespace Consensus.Layers.Optimistic

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- No locks of its own: within limits, all that is left is that the limits move locks. -/
def none : Locks V B := { writes := fun _ _ _ => ∅ }

/-- **The protocol of the chain**, as `Today.goldilocks`, with the optimistic locks `q`. -/
noncomputable def goldilocks (k c : Nat) (committee : Nat → Set V) (rank : B → Nat)
    (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) : Parts V B :=
  let count := fun (_ : Nat) (A : Set V) => A.ncard
  (byWalkIn count rank Φ dom).withQuick ((Today.locks count committee k c).within Φ)
    (none.within Φ) q twoProposals

/-- **A run of the level.** Beside the rule for optimistic locks, all is as in `Today.Runs`. An
optimistic lock expires like any fast lock. -/
structure Runs (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B)
    (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V)
    (q : Quick V B) : Prop where
  ranks : rank.Injective
  chain : r.Follows (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q)
  quick : let count := fun (_ : Nat) (A : Set V) => A.ncard
    let Φ := fun v t => (K v t).limits f
    q.Rule ((Today.locks count committee k c).within Φ) (none.within Φ) count committee (addsUp k c)
      (fun v t => (Φ v t).Fits) twoProposals r
  finality : f.Rules (twoThirds V B)
  tied : Tied f justified K
    (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q) r honest
  enough : 3 * honestᶜ.ncard < 2 * Nat.card V

/-- **What is claimed**: all that `Today.Claims` says, and that the early output is safe, fast, and
in keeping with what was confirmed before an outage. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B),
      let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q
      let few := Today.FewOthers committee r
      Runs k c committee rank r f justified K honest q →
        Guarantees f K P r k (outages := few) (frozen := True) ∧
          q.Safe (r.outcome P) k 0 ∧ (few → q.Survives (r.outcome P) k k) ∧
            (3 * {v | f.Offends v}.ncard < Nat.card V →
              q.Live P.size committee (r.outcome P) k 0)

end Consensus.Layers.Optimistic
end
