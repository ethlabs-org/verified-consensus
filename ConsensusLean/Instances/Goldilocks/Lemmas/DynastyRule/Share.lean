module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Captures
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Runs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What shared proofs use about the dynasty rule

`faulty_fail` (sleepy, outage), `honest_pass` (healthy), and `third_shared`: two quorums of one
table share a third of its weight. -/

namespace Consensus.Goldilocks.DynastyRule
open FG

variable (gp : FGParams)

/-- The rule on a chain that is not refused. -/
theorem quorum_on {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables} (h : run gp c = some p)
    (A : Finset (Fin gp.n)) : (quorum gp).On c A ↔ p.2.Passes A := by
  unfold QuorumRule.On
  rw [quorum_pass, h]
  exact decide_eq_true_iff

/-- **Healthy**: with less than a third of both tables in `F`, everybody else is a quorum. -/
theorem honest_pass {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
    (h : run gp c = some p) {F : Finset (Fin gp.n)}
    (hF : ∀ C ∈ p.2.installed, Valset.Below (C.weights gp.n) F (1 / 3)) :
    (quorum gp).On c (Finset.univ \ F) := by
  refine (quorum_on gp h _).mpr (Tables.passes_iff.mpr fun C hC => ?_)
  obtain ⟨h0, hb⟩ := hF C hC
  have he : mass (C.weights gp.n) (Finset.univ \ F) + mass (C.weights gp.n) F =
      total (C.weights gp.n) := Finset.sum_sdiff (Finset.subset_univ F)
  have h3 : 3 * mass (C.weights gp.n) F < total (C.weights gp.n) := by
    have : (3 : ℚ) * mass (C.weights gp.n) F < total (C.weights gp.n) := by linarith
    exact_mod_cast this
  exact ⟨h0, by omega⟩

/-- **Sleepy and outage**: if `F` is short of two thirds in one of the two tables, or that table
has no weight, then `F` is not a quorum. -/
theorem faulty_fail {c : List (FGBlock gp.n)} {p : ChainState gp.n × Tables}
    (h : run gp c = some p) {F : Finset (Fin gp.n)}
    (hF : ∃ C ∈ p.2.installed, total (C.weights gp.n) = 0 ∨
      3 * mass (C.weights gp.n) F < 2 * total (C.weights gp.n)) : ¬ (quorum gp).On c F := by
  intro hq
  obtain ⟨C, hC, hF⟩ := hF
  have := Tables.passes_iff.mp ((quorum_on gp h F).mp hq) C hC
  omega

/-- Two quorums of one table share a third of its weight. -/
theorem third_shared {n : Nat} {T : Capture} {A B : Finset (Fin n)}
    (hA : 2 * total (T.weights n) ≤ 3 * mass (T.weights n) A)
    (hB : 2 * total (T.weights n) ≤ 3 * mass (T.weights n) B) :
    total (T.weights n) ≤ 3 * mass (T.weights n) (A ∩ B) := by
  have hu : mass (T.weights n) (A ∪ B) + mass (T.weights n) (A ∩ B) =
      mass (T.weights n) A + mass (T.weights n) B := Finset.sum_union_inter
  have hle : mass (T.weights n) (A ∪ B) ≤ total (T.weights n) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  omega

end Consensus.Goldilocks.DynastyRule
end
