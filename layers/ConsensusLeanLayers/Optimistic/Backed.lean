module
public import ConsensusLeanLayers.Framed.Backed
public import ConsensusLeanLayers.Optimistic.Level

@[expose] public section

/-! # Early confirmation for any quorum rule

`Optimistic/Level` for any quorum rule (`Framed/Backed`), such as one that a chain gives and
changes. **All claims about its runs hold for these too**: each run here is one there, in which
everybody voted for what a chain decided (`BackedRuns.toRuns` in `Check/Backed`). So no claim is
stated twice. -/

namespace Consensus.Layers.Optimistic

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **`Timed` for any quorum rule**, where nobody is taken for honest. -/
structure BackedTimed (committee : Nat → Set V) (P : Parts V B) (q : Quick V B) (r : Run V B)
    (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (enough : B → Set V → Prop) : Prop extends
    Timed committee P q r f justified K ∅ where
  /-- **What a voter knows when it votes rests on no early confirmation of its slot**, as in
  `Timed.first`: a block on which enough votes decided is below a lock or a root from before. -/
  voted : ∀ s, ∀ v ∈ r.voters s, ∀ b ∈ r.has v (4 * s + 1), ∀ p, f.Decided justified enough b p →
    ∃ t' ≤ 4 * s, ∃ w, q.locked P r w t' p.2 ∨ p.2 ≤ (K w t').root
  /-- **A finalized block was justified first**, as in `Timed.finalizes`. So it is below a lock or a
  root of a time two steps before a node has the chain on which it is final: one step for the votes
  that justified it, and one for those that finalized it. The exception is that of
  `Timed.finalizes`. -/
  finalized : ∀ v t, ∀ b ∈ r.has v t, ∀ p, f.final b = some p →
    ∃ t' < t, ∃ t'', (t'' < t' ∨ t'' = t' ∧ ∃ s, t' = 4 * s + 1 ∧
      (committee s).ncard ≤ 2 * (r.others s).ncard) ∧
        ∃ w, q.locked P r w t'' p.2 ∨ p.2 ≤ (K w t'').root

/-- **A run of the level for any quorum rule.** -/
structure BackedRuns (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B)
    (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (enough : B → Set V → Prop) (q : Quick V B) : Prop extends
    BackedTimed committee (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q) q
      r f justified K enough where
  ranks : rank.Injective
  chain : r.Follows (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q)
  quick : let count := fun (_ : Nat) (A : Set V) => A.ncard
    q.Rule (Today.locks count committee k c) (fun v t => (K v t).limits f) (Fresh.fast k c) count
      committee twoProposals r
  finality : f.Rules enough
  tied : Backed f justified K
    (q.signs (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q) r) r enough

end Consensus.Layers.Optimistic
end
