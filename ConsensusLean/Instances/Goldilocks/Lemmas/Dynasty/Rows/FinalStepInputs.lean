module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedOwnOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.RoundPlacement
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {cap : Capability}

/-- An honest proposal observation has an earlier successful own source with
the same stored view, even when the observed caller refuses a duplicate. -/
theorem final_honest_proposal_source (Q : HealthyQueryAt S A V cfg cap)
    {u : Nat} {z : Fin (Fintype.card V)} {k : Nat} {B : Blk Q.params}
    (hp : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B) :
    ∃ q, q + 1 ≤ k ∧
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace z q (q + 1) B ∧
      Q.trace.time (q + 1) = Q.params.toParams.slotTime u ∧
      B ∈ (Q.trace.state z (q + 1 + 1)).fg.tree ∧
      B ∈ (Q.trace.state z (k + 1)).fg.tree ∧
      (Q.trace.state z (q + 1 + 1)).fg.σ B.root =
        (Q.trace.state z (k + 1)).fg.σ B.root := by
  let policy := cfg.epochOf
  have hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts B.slot) := by
    intro hf
    apply hp.honest
    apply Q.run.2.faultyAt_mono (show Q.params.ts B.slot ≤
      Q.params.toParams.slotTime u + Q.params.Δ by
        rw [hp.slot]; exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  obtain ⟨q, hqk, ho, ht⟩ := Simulation.projectedTrace_proposes_ownProposalAt_before
    S policy Q.run.2 Q.hn Q.valid Q.noCollision hp.proposes hz
  obtain ⟨_, _, _, _, _, _, _, _, _, hB, _⟩ :=
    ownProposalAt_placement S policy Q.run.2 Q.hn Q.valid Q.noCollision ho (ht ▸ hz)
  have hm := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have ht' : Q.trace.time k = Q.params.ts B.slot := hp.proposes.2.2
  have ht0 := ht' ▸ Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid k
  have G := heldStoreGeometry S policy Q.run.2 Q.hn (Q.params.ts B.slot)
    Q.valid Q.noCollision
  have hb := G.tree_mono z (k + 1) (Q.params.ts B.slot) ht0 le_rfl
    (fun r hr => (hm (show r ≤ k by omega)).trans_eq ht') hz
    (q + 1 + 1) (by omega) hB
  refine ⟨q, hqk, ho, ?_, hB, hb, ?_⟩
  · change Q.trace.time (q + 1) = Q.params.ts u
    simpa only [hp.slot] using ht
  · exact G.shared_state z (q + 1 + 1) (Q.params.ts B.slot) z (k + 1)
      (Q.params.ts B.slot) ht0 le_rfl
      (fun r hr => (hm (show r ≤ k by omega)).trans_eq ht') hz ht0 le_rfl
      (fun r hr => (hm (show r ≤ k by omega)).trans_eq ht') hz B hB hb

end Consensus.Goldilocks.Dynasty.FinalProgress

end
