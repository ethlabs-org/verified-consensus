module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportRenewal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportCall
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportJoined
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.SelectedReport

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

/-- Renewals supply an actual report at the reader's source call. The report
cut is explicit: no adjacency to an earlier update or attestation is assumed. -/
theorem projectedTrace_report_of_renewals_at (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {i u : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    (hcall : ell.call = .toFG)
    (hjoin : AC.joined (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state y
          i) ((projectedTrace S epochOf rho hn).time i))
    {A : Blk (S.params (pubOf E) hn)}
    (hlo : (S.params (pubOf E) hn).ts (u + 1 : Nat) +
      2 * (S.params (pubOf E) hn).Δ < (projectedTrace S epochOf rho hn).time i)
    (hrenew : ∀ r, u ≤ r → (S.params (pubOf E) hn).ts r +
        6 * (S.params (pubOf E) hn).Δ < (projectedTrace S epochOf rho hn).time i →
      ∃ j D CV, AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC y j r D CV ∧
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {z | rho.key z ∉ rho.faultyAt t})) A D ∧
        ∃ B X l, B ∈ ell.frame.viableTree ell.frame.tree ∧
          l ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).locks ∧
          X ∈ ell.frame.tree ∧ X.root = l.block ∧
          (ell.frame.viableAncestor X).root = B.root ∧ l.fast = true ∧ r ≤ l.slot ∧
          Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
            (fun t => {z | rho.key z ∉ rho.faultyAt t})) A B) :
    ∃ R, AC.ToFGAt (projectedTrace S epochOf rho hn).projAC y i ell R ∧
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) A R := by
  obtain ⟨B, hB, hAB⟩ :=
    projectedTrace_candidate_of_renewals S epochOf rho hn hv hcol hy hlo hrenew
  obtain ⟨R, hR, hBR⟩ := Healing.Growing.native_candidate_report
    (projectedTrace_acRun S epochOf rho hn hv rfl hcol) hy hc hcall hjoin hB
  exact ⟨R, hR, hAB.trans hBR⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
