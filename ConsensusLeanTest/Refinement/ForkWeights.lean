module
public import ConsensusLeanTest.Refinement.Weights
import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # Reading the dynasty from the chain being counted

An experiment, not used by any other module. A rule proposed for EIP-8453: weigh the votes of a slot
by a dynasty read from a block's own chain, not from every block that a node holds. Such a reading
is the same at every node, whatever other blocks each of them holds. What matters is whose chain:

* `own_chain_conflict`: if each candidate is weighed by its own chain, two siblings can both have a
  majority, from the same votes at every node.
* `step_carries`, `step_unique`, `step_wins`: if the children of a block are all weighed by the
  chain of that block, the parent, then a majority for one child at one node is a majority at each
  next voter, no other child has one, and every other child is lighter.
* `walk_reaches`: so a voter that starts on the confirmed chain and takes the heaviest child at
  each block reaches the confirmed block, if each step from there on was checked.

No theorem here mentions the arrival of blocks that show a dynasty. The votes must still arrive. -/

namespace Consensus.Goldilocks.Test.ForkWeights
open Weights

variable {V B : Type*} [Finite V]

/-- What a node counts for one slot: the voters it has heard, and the supporters of each block. -/
structure Tally (V B : Type*) where
  pool : Set V
  sup : B → Set V

/-- A child `C` of `X` has a majority under the weights that `X`'s own chain gives. `w X` depends on
the block `X` and not on the node. -/
def Step (w : B → V → ℕ) (t : Tally V B) (X C : B) : Prop := Majority (w X) t.pool (t.sup C)

variable {w : B → V → ℕ} {t t' : Tally V B} {X C D : B}

/-- **A checked step is a majority for the next voter `t'`** that holds the counted votes and has
heard nobody else. -/
theorem step_carries (h : Step w t X C) (hs : t.sup C ⊆ t'.sup C) (hp : t'.pool ⊆ t.pool)
    (hv : t'.sup C ⊆ t'.pool) : Step w t' X C := by
  have h1 := wt_mono (w X) hp
  have h2 := wt_mono (w X) hs
  have h3 := h.2
  exact ⟨hv, by omega⟩

/-- **Two children never both have a majority** in one tally, since a counted voter supports one. -/
theorem step_unique (h : Step w t X C) (h' : Step w t X D) : (t.sup C ∩ t.sup D).Nonempty :=
  robust_meet (S := {w X}) (S' := {w X}) (by rintro _ rfl; exact h) (by rintro _ rfl; exact h')
    ⟨w X, rfl, rfl⟩

/-- Every other child is strictly lighter. -/
theorem step_wins (h : Step w t X C) (hD : t.sup D ⊆ t.pool) (hd : Disjoint (t.sup C) (t.sup D)) :
    wt (w X) (t.sup D) < wt (w X) (t.sup C) := by
  have h1 := wt_disjoint (w X) hd
  have h2 := wt_mono (w X) (Set.union_subset h.1 hD)
  have h3 := h.2
  omega

/-- **The voter's walk reaches the confirmed block.** `path 0, …, path k` is the chain from the
block where the voter starts to the confirmed one, and `next` takes a child that no other child
outweighs. -/
theorem walk_reaches {child : B → B → Prop} {next : B → B} {path : ℕ → B} {k : ℕ}
    (hnext : ∀ X C, child X C → child X (next X) ∧ wt (w X) (t.sup C) ≤ wt (w X) (t.sup (next X)))
    (hpath : ∀ i < k, child (path i) (path (i + 1)))
    (hstep : ∀ i < k, Step w t (path i) (path (i + 1)))
    (hsub : ∀ C, t.sup C ⊆ t.pool)
    (hone : ∀ X C D, child X C → child X D → C ≠ D → Disjoint (t.sup C) (t.sup D)) :
    next^[k] (path 0) = path k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => hpath i (by omega))
      fun i hi => hstep i (by omega)]
    by_contra hne
    obtain ⟨hc, hle⟩ := hnext _ _ (hpath k (by omega))
    have := step_wins (hstep k (by omega)) (hsub _)
      (hone _ _ _ (hpath k (by omega)) hc (Ne.symm hne))
    omega

/-- **Weighing each candidate by its own chain is not enough.** Four voters, all honest, two for
each of two siblings, and the same votes at every node. The sibling `true` is on a chain in which
validator 0 has a second seat, the sibling `false` on one in which validator 2 has it. Both have a
majority. -/
theorem own_chain_conflict : ∃ (w : Bool → Fin 4 → ℕ) (sup : Bool → Finset (Fin 4)),
    Disjoint (sup true) (sup false) ∧ ∀ C, (∑ v, w C v) < 2 * ∑ v ∈ sup C, w C v :=
  ⟨fun C => if C then ![2, 1, 1, 1] else ![1, 1, 2, 1], fun C => if C then {0, 1} else {2, 3},
    by decide, by decide⟩

end Consensus.Goldilocks.Test.ForkWeights
end
