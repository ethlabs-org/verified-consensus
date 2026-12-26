module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Proposes

public section

/-! # `HonestPass` covers a proposer's own block on the ePBS trace

`HonestPass` speaks only about calls that the trace marks as a node's own proposal. If the trace
marked no such call, `HonestPass` would hold on every ePBS run and say nothing. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks FGProjection.RunCuts

open Classical in
/-- **`HonestPass` says of every honest proposal that the honest validators are a quorum for
it.** -/
theorem honestPass_counts_own_block {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
    (h : HonestPass (runTrace rho hn) (honestAt rho) rho.horizon) {i : Nat}
    {B Y : Beacon (Fintype.card V)} (hB : HonestProposal (ep := ep) ⟨E, rho⟩ i B)
    (hY : Y ∈ ((runTrace rho hn).state B.proposer (offs rho hn i)).fg.tree)
    (hp : B.parent = some Y.root) :
    (clock ep (pubOf E) hn).toParams.quorum.On
      ((((runTrace rho hn).state B.proposer (offs rho hn i)).fg.σ Y.root).chain.append [B.fgView])
      (Finset.univ.filter (· ∈ honestAt rho (4 * E.ΔAC * B.slot))) := by
  have hX := HonestProposal.proposesAt rho hn hv hc hB
  have ht : (runTrace rho hn).time (offs rho hn i) = 4 * E.ΔAC * B.slot := hX.2.2
  have hy : B.proposer ∈ honestAt rho (4 * E.ΔAC * B.slot) := (mem_honestAt rho).2 fun hf =>
    hB.2 (rho.faultyAt_mono (le_add_of_nonneg_right E.ΔAC_pos.le) hf)
  have := h _ _ B Y (ht ▸ hy) (ht ▸ (hv.in_horizon _ (List.mem_of_getElem? hB.1.1)).2) hX hY hp
  rwa [ht] at this

end Consensus.EpbsGoldilocks
end
