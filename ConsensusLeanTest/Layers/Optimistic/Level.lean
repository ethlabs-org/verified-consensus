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

/-- **At a time node `w` holds a lock** on `T` or on a block above it, also an optimistic one. A
node can sign for finality at every full delay. So it can sign with an optimistic lock already 1
delay into its slot, when many voted early. -/
def _root_.Consensus.Layers.Chain.Quick.locked (q : Quick V B) (P : Parts V B) (r : Run V B)
    (w : V) (time : Nat) (T : B) : Prop :=
  P.locked r w time T ∨ time % 4 = 1 ∧ ∃ L ∈ q w ((time - 1) / 4) 2, T ≤ L.block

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
    (q.locked (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q) r) r honest
  /-- **An honest validator votes to finalize a block only when a chain has justified it**: a node
  knows a chain with enough votes to leave the height with this block. -/
  finalizes : ∀ v t, ∀ b ∈ r.has v t, ∀ h T, ∀ u ∈ honest, (u, h, T) ∈ f.finalizing b →
    ∃ t' < t, ∃ w, ∃ b' ∈ r.has w t', Record.Passed (twoThirds V B) (f.leaving b') (h, T)
  /-- **What a node had when it wrote an optimistic lock reaches the others** in a good slot, even
  if it falls asleep right after. If it stays awake, `Run.Good.relay` says so already. -/
  reaches : ∀ s, r.Good (byWalkIn (fun _ (A : Set V) => A.ncard) rank
      (fun v t => (K v t).limits f) r.domain) s →
    ∀ v, (q v s 2).Nonempty → ∀ w ∈ r.up s 3, Backed (r.seen v s 2) (r.seen w s 3) ∧
      ∀ b ∈ r.has v (4 * s + 2), (K w (4 * s + 3)).root ≤ b → b ∈ r.has w (4 * s + 3)
  enough : 3 * honestᶜ.ncard < 2 * Nat.card V

/-- **What is claimed**, if the others are fewer than half of the committee in every slot: all that
`Today.Claims` says, and that the early output is safe, fast, and in keeping with what was confirmed
before an outage.

In a slot on time the others are always so few. The condition is about the slot after the last good
one: a voter can write an optimistic lock on the votes of its own slot just before it votes. With
three quarters of a committee, faulty members alone could move such a voter off the chain. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B),
      let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q
      Runs k c committee rank r f justified K honest q → Today.FewOthers committee r →
        Guarantees f K P r k (frozen := True) ∧
          q.Safe (r.outcome P) k 0 ∧ q.Survives (r.outcome P) k k ∧
            (3 * {v | f.Offends v}.ncard < Nat.card V →
              q.Live P.size committee (r.outcome P) k 0)

end Consensus.Layers.Optimistic
end
