module
public import ConsensusLean.Milestones.SysOf
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Continuation
import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Continuation.Safe
import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Continuation.Live
import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Obligations.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GuardIdle
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Lemmas.Model.HandoverOccurs
import Mathlib.Tactic.NormNum

public section

/-! # Goldilocks continues after healing

The guarantees are proved on the compiled shape (`handover_readySafe` in `Safe`, `handover_txLive`
in `Live`) and move to `goldilocksFamily` along `iff_compiled`. -/

namespace Consensus.Goldilocks

open AsChainShape Shape

/-- **Goldilocks continues after healing.** -/
theorem goldilocks_continues : GoldilocksContinues := fun S hq A =>
  have : S.Stock := ⟨hq⟩
  (iff_compiled S fun _ L => Continues L (healthyAdvert A.healthy)).2
    (.of_healthy ((iff_compiled S fun _ L => HealthyCorrect L (healthyAdvert A.healthy)).1
      (Growing.goldilocks_healthyCorrect S hq A.healthy)) (handover_readySafe S A.healthy)
      (handover_txLive S A.healthy))

/-- **The hand-over regime of Goldilocks occurs** (`HandoverOccurs.of_causal`): a slot has one
leader, the vote binding names one kind of committee, and slashing protection never fires. -/
theorem goldilocks_handover_occurs : GoldilocksHandoverOccurs := fun S A V _ _ _ hn =>
  .of_causal ⟨rfl, rfl, rfl⟩ (by change (0 : ℚ) < 1 / 3; norm_num) (fun _ _ => rfl)
    (fun pub => (S.vote.participationKind.map (S.vote.kindSel pub)).getD (.fixed .univ))
    (fun pub t => by
      change ((S.vote.participationKind.map _).map _).getD _ = _
      cases S.vote.participationKind <;> rfl)
    ((iff_compiled S fun F _ => ∀ {E : Env V} (rho : Model.Run F E), rho.ExecutionValid →
        rho.Causal → ∀ x, ¬ rho.Slashable rho.Observed x).2
      fun rho hv hc => rho.not_slashable_of_causal hc (Simulation.guardIdle S rho hv)) hn

end Consensus.Goldilocks

end
