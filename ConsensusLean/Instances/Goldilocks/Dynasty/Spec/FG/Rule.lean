module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.State
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # The dynasty as a quorum rule

A dynasty changes only which signer sets are quorums. `dynastyQuorum` reads the installed
previous and current tables from the replay of the parent's chain and requires two thirds of
each.

To know the tables for a block, read its parent's chain (roots, slots, attestations, inputs);
the transaction ledger alone does not determine them. A block *rotates* when it advances the
height and the chain's finalized block has a slot no earlier than the previous rotation block.
A rotation block captures every request on the chain up to and including itself. After `k`
rotations the current table is the capture of rotation `k - 1` and the previous table that of
rotation `k - 2`; where there is no such rotation it is genesis. -/

namespace Consensus.Goldilocks.Dynasty

/-- A block as the registry reads it; the parent link and the AC payload are not read. -/
def liftBlock {n : Nat} (B : FG.FGBlock n) : FGBlock n :=
  { toFGBlock := B, parent := 0 }

/-- The configuration that a chain installs for its next block. -/
noncomputable def installedCfg (gp : FG.FGParams) (epochOf : Nat → Nat)
    (c : List (FG.FGBlock gp.n)) : Option (Cfg gp.n CanonApp) :=
  (replay { gp with registry := canonicalRegistry gp.n epochOf } (c.map liftBlock)).map (·.cfg)

theorem quorum_mono {n : Nat} {p : Snapshot (Fin n)} {S T : Finset (Fin n)} (h : S ⊆ T)
    (hS : quorum p S) : quorum p T :=
  ⟨hS.1, hS.2.trans (Nat.mul_le_mul_left 3
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _))⟩

/-- The dynasty's quorum rule: two thirds of both tables that the parent's chain `c` installs.
A refused chain has no quorum. -/
noncomputable def dynastyQuorum (gp : FG.FGParams) (epochOf : Nat → Nat) :
    FG.QuorumRule gp.n where
  pass c A := match installedCfg gp epochOf c with
    | some T => decide (dualQuorum T A)
    | none => false
  mono {c S T} h hS := by
    cases hT : installedCfg gp epochOf c with
    | none => simp [hT] at hS
    | some U =>
      simp only [hT, decide_eq_true_eq] at hS ⊢
      exact ⟨quorum_mono h hS.1, quorum_mono h hS.2⟩
  not_empty c := by
    cases installedCfg gp epochOf c with
    | none => rfl
    | some U =>
      simp only [decide_eq_false_iff_not]
      rintro ⟨⟨h0, h⟩, -⟩
      simp only [mass, Finset.sum_empty] at h
      omega

end Consensus.Goldilocks.Dynasty
end
