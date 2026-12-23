module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.WindowAnchorsUpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalWindowDefs
public import Mathlib.Tactic.FinCases

public section

/-! # The fields of a final window from four honest anchors, under growing faults

`finalWindow_data_of_honest_anchors_gap_at`: on the canonical growing trace, a `FinalWindowDataAt`
at the slots `start + [0, c, 2c, 3c]`, with the readiness and carrier fields as explicit
premises. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation

open AC (Payload)

open Blocks Shape

variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
variable {hold : Time}

/-- **`FinalWindowDataAt` from four honest anchors at gap `c`**, at the slots
`start + [0, c, 2c, 3c]`, with `2 ≤ c` and `3c ≤ δt`. Derived: `slots`, `proposals`, `accepted`,
`ordered`, `chain`; `fresh` from `hq`, `bounded` from `hD`. Explicit: `hready` (`ready`) and
`hcarrier` (`carrierProcessed`). -/
theorem finalWindow_data_of_honest_anchors_gap_at (Q : FinalQueryAt S A V)
    {proposer : Nat → Fin Q.params.n}
    {dg : Digest (List (FG.Att Q.params.n)) (Payload Q.params.n)} {g ΔF a b : Time}
    {cm : Time → Finset (Fin Q.params.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo Q.trace Q.keys proposer dg g ΔF a b cm βK hold)
    {c : Nat}
    (hc2 : 2 ≤ c) (h3c : 3 * c ≤ S.δt) (start : Nat)
    {P : Fin 4 → AC.Blk Q.params.n (List (FG.Att Q.params.n))}
    (hP : ∀ i, Healing.Growing.HonestProposalRun Q.trace Q.keys proposer
      (start + ![0, c, 2 * c, 3 * c] i) (P i))
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts start)
    (hb : Q.params.ts (start + 3 * c) ≤ b)
    (hq : Q.query < Q.params.toParams.slotTime start)
    (hD : Q.params.toParams.slotTime (start + 3 * c) ≤ Q.deadline)
    (hready : ∀ i, Regimes.Growing.ReadyAt Q.trace Q.keys
      ((Sys (goldilocks S) V).cDur (K S A) Q.run) (P i).proposer
      (Q.params.toParams.slotTime (start + ![0, c, 2 * c, 3 * c] i)))
    (hcarrier : ∀ y, Regimes.Growing.ReadyAt Q.trace Q.keys
      ((Sys (goldilocks S) V).cDur (K S A) Q.run) y Q.deadline →
      ∃ j, Q.trace.BlockCallAt y j (P 3) ∧ Q.trace.time j ≤ Q.deadline) :
    ∃ W : FinalWindowDataAt S A V Q, W.start = start ∧ W.gap = c ∧ W.block = P := by
  have hoff : ∀ i j : Fin 4, i < j →
      ![0, c, 2 * c, 3 * c] i + 2 ≤ ![0, c, 2 * c, 3 * c] j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  have hle : ∀ i : Fin 4, ![0, c, 2 * c, 3 * c] i ≤ 3 * c := by
    intro i; fin_cases i <;> simp <;> omega
  have hsl := fun i => honestProposalRun_slot_at (hP i)
  choose cut hcut using fun i => proposesAt_of_honestProposalRun_at hp.run (hP i)
  have hmem := fun i => proposer_mem_of_proposesAt_at hp.run (hP i) (hcut i)
  have hpr := fun i => (hcut i).2.1
  have ht := fun i => (hcut i).2.2.trans (congrArg _ (hsl i))
  have hmono := Q.params.toParams.slotTime_strictMono
  refine ⟨⟨start, c, hc2, h3c, P, cut, hsl, fun i => (hpr i).symm ▸ hcut i, fun i => (hpr i).symm ▸
    (accept_of_proposesAt_at hp.run hp.noColl (hmem i) (hcut i)).1, fun i => ht i ▸ hready i,
    (ht 0).symm ▸ hq, fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, hcarrier⟩, rfl, rfl, rfl⟩
  · by_contra h
    have := hp.run.time_mono (Nat.le_of_not_gt h)
    rw [ht i, ht j] at this
    exact absurd (hmono (by have := hoff i j hij; omega)) (not_lt.2 this)
  · rw [ht i]
    exact (hmono.monotone (Nat.add_le_add_left (hle i) start)).trans hD
  · rcases hij.eq_or_lt with rfl | hlt
    · exact .refl
    have := hoff i j hlt
    exact anchors_chain_upTo_at hp (hP i) (hR.trans ((AC.ts_le_iff _).2 (by omega))) (hP j)
      (by omega) (((AC.ts_le_iff _).2 (by have := hle j; omega)).trans hb) (by omega)

end Consensus.Goldilocks.Obligations.Growing

end
