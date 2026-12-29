module
public import ConsensusLeanLayers.Combined.Today
public import ConsensusLeanLayers.Optimistic.Rule

@[expose] public section

/-! # Today's Goldilocks on paper, with optimistic confirmation

`Combined.Today` and one feature more, which is on by default today. It needs the head of that
level, in which validators that voted twice count for every block.

Left out: weights. -/

namespace Consensus.Layers.Optimistic

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **The protocol of the chain**, as `Today.goldilocks`, with the early confirmations `q`. An
optimistic lock expires like any fast lock. -/
noncomputable def goldilocks (k c : Nat) (committee : Nat → Set V) (rank : B → Nat)
    (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (q : Quick V B) : Parts V B :=
  let count := fun (_ : Nat) (A : Set V) => A.ncard
  (byWalkIn count rank Φ dom).withQuick (Today.locks count committee k c) Φ (Fresh.fast k c) q
    twoProposals

/-- **At a time node `w` holds a lock** on `T` or on a block above it, also an optimistic one. A
node can sign for finality at every full delay. So it can sign with an optimistic lock already 1
delay into its slot, when many voted early. -/
def _root_.Consensus.Layers.Chain.Quick.locked (q : Quick V B) (P : Parts V B) (r : Run V B)
    (w : V) (time : Nat) (T : B) : Prop :=
  P.locked r w time T ∨ time % 4 = 1 ∧ ∃ x ∈ q.all w ((time - 1) / 4), T ≤ x.block

/-- **What node `w` can sign with at a time**: a lock that it holds, or an optimistic one right at
the start of its slot. A validator that is its whole committee can do the second. It proposes a
block, votes for it, confirms it on this one vote, and signs, all at once. -/
def _root_.Consensus.Layers.Chain.Quick.signs (q : Quick V B) (P : Parts V B) (r : Run V B)
    (w : V) (time : Nat) (T : B) : Prop :=
  q.locked P r w time T ∨ time % 4 = 0 ∧ ∃ x ∈ q.all w (time / 4), T ≤ x.block

/-- **What finality told node `v` at a moment** between the times `t` and `t'`. The node is at `N`:
it knows at least the blocks that it had at `t`, and at most those that it has at `t'`. Its root and
its justified pair come from what it knows then, as in `Framed.Tied`. -/
structure Between (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (r : Run V B) (v : V) (t t' : Nat) (N : Known B) : Prop where
  blocks : r.has v t ⊆ N.chains ∧ N.chains ⊆ r.has v t'
  below : ∀ b ∈ N.chains, ∀ a ≤ b, a ∈ N.chains
  climbs : (K v t).root ≤ N.root ∧ N.root ≤ (K v t').root
  root : N.root = ⊥ ∨ ∃ b ∈ N.chains, ∃ h, f.final b = some (h, N.root)
  pair : ∀ p, N.justified = some p → ∃ b ∈ N.chains, justified b = some p

/-- **What a node knows when it confirms early, and what it signs then**, for a chain with any
protocol `P`. -/
structure Timed (committee : Nat → Set V) (P : Parts V B) (q : Quick V B) (r : Run V B)
    (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) :
    Prop where
  /-- **At each write a node goes by what it knows then**: after the start of the slot, and at most
  1 delay into it for the writes before its vote, and 2 delays for the others. A vote is resolved if
  the node has its block, and this block extends its root. -/
  moments : ∀ v s d, d = 1 ∨ d = 2 → ∀ w ∈ q v s d, ∃ N,
    Between f justified K r v (4 * s) (4 * s + d) N ∧ w.limits = N.limits f ∧
      w.votes.resolved = {x ∈ w.votes.all | x.2 ∈ N.chains ∧ N.root ≤ x.2}
  /-- **What a voter knows when it votes rests on no early confirmation of its slot.** For a voter
  that votes early, "1 delay into the slot" means "when it votes", as in `Run.early`: what it gets
  later in this delay is not in `has`. Only who is the whole committee can sign with such a
  confirmation at the start of the slot, and it votes before that. Other nodes may have its vote for
  finality on a chain already, 1 delay into the slot. -/
  first : ∀ s, ∀ v ∈ r.voters s, ∀ b ∈ r.has v (4 * s + 1), ∀ h T, ∀ u ∈ honest,
    (u, h, T) ∈ f.leaving b → ∃ t' ≤ 4 * s, ∃ w, q.locked P r w t' T ∨ T ≤ (K w t').root
  /-- **An honest validator votes to finalize a block only when a chain has justified it.** When it
  signs, at time `t'`, it knows a chain `b'` with enough votes to leave the height with this block.
  The honest ones among them were signed before `t'`, for a block below a lock or a root of that
  time. The chain `b'` lies below a lock or the root of the signer, so it is older than any vote
  that was signed at the start of this slot with an optimistic lock (`Quick.signs`). Nobody else
  need know this chain yet, nor need the signer have known it when it voted for a head.

  **There is one exception**, where the lock is as old as the signature: 1 delay into a slot whose
  others are half of its committee or more. The committee can be a single member, who signs at the
  start of the slot with what it has just confirmed alone, turns faulty at once, and gives its vote
  to another block. -/
  finalizes : ∀ v t, ∀ b ∈ r.has v t, ∀ h T, ∀ u ∈ honest, (u, h, T) ∈ f.finalizing b →
    ∃ t' < t, ∃ b', Record.Passed (twoThirds V B) (f.leaving b') (h, T) ∧
      ∀ x ∈ honest, (x, h, T) ∈ f.leaving b' →
        ∃ t'', (t'' < t' ∨ t'' = t' ∧ ∃ s, t' = 4 * s + 1 ∧
          (committee s).ncard ≤ 2 * (r.others s).ncard) ∧
            ∃ w, q.locked P r w t'' T ∨ T ≤ (K w t'').root

/-- **A run of the level.** Beside early confirmations, all is as in `Today.Runs`. -/
structure Runs (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B)
    (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V)
    (q : Quick V B) : Prop extends
    Timed committee (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q) q r f
      justified K honest where
  ranks : rank.Injective
  chain : r.Follows (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q)
  quick : let count := fun (_ : Nat) (A : Set V) => A.ncard
    q.Rule (Today.locks count committee k c) (fun v t => (K v t).limits f) (Fresh.fast k c) count
      committee twoProposals r
  finality : f.Rules (twoThirds V B)
  tied : Tied f justified K
    (q.signs (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q) r) r honest
  enough : 3 * honestᶜ.ncard < 2 * Nat.card V

/-- **What is claimed**, if the others are fewer than half of the committee in every slot: all that
`Today.Claims` says, and that the early output is safe, fast, and in keeping with what was confirmed
before an outage. In a good slot also what the writers had must reach the others (`Quick.outcome`).

In a slot on time the others are always so few. The condition is about the slot after the last good
one: a voter can write an optimistic lock on the votes of its own slot just before it votes. With
three quarters of a committee, faulty members alone could move such a voter off the chain. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B),
      let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q
      let o := q.outcome P r
      Runs k c committee rank r f justified K honest q → Today.FewOthers committee r →
        Guarantees f K P r k (frozen := True) (o := o) ∧
          q.Safe o k 0 ∧ q.Live P.size committee o k 0 ∧ q.Survives o k k

end Consensus.Layers.Optimistic
end
