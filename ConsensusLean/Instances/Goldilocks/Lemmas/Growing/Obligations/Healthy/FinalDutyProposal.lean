module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.Confirmed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HonestProposal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ProposerGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationGap

public section

/-! # A final query's proposer duty gives an actual proposal, under growing faults

`final_duty_proposal_run_at`: an honest-ready proposer duty
at a slot `s > 0` with `t_s ≤ horizon`, at the duty hold `Δ_AC` of the final recurrence, gives the
designated proposer's actual proposal at `t_s`, accepted by its proposer, as a growing
`HonestProposalRun`. The duty's look-ahead `min (t_s + Δ_AC) horizon` is exactly the proposer's
honesty through `t_s + hold` read by `honestKeysAt`, which clamps at the horizon. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation Obligations
open Blocks Shape

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]

/-- The query's catch-up duration covers the protocol catch-up `18 Δp`. -/
theorem final_catchUp_le_cDur_at
    (Q : FinalQueryAt S A V) :
    Regimes.catchUp Q.params ≤ (Sys (goldilocks S) V).cDur (K S A) Q.run :=
  catchUp_le_cDur S A V Q.run Q.hn

/-- **Duty to actual proposal** under growing faults. An honest-ready proposer duty at a slot
`s > 0` with `t_s ≤ horizon` and the duty hold `Δ_AC` gives the run proposer's actual proposal `P`
of slot `s` at a cut of time `t_s`, accepted by its proposer, ready there for the query's catch-up
duration, and a growing `HonestProposalRun`. -/
theorem final_duty_proposal_run_at
    (Q : FinalQueryAt S A V)
    {s : Nat} (hs : 0 < s)
    (hth : Q.params.ts s ≤ Q.run.2.horizon)
    (hduty : HonestReadyIn Q.run.2.point Q.run.2.key (fun s => Q.run.2.sel (.proposer s)) s
      ((Sys (goldilocks S) V).cDur (K S A) Q.run)
      ((goldilocks S (Model.pubOf Q.run.1)).skel.grid.slotTime s)
          Q.run.2.point.env.ΔAC) :
    ∃ k P, Healing.Growing.HonestProposalRun Q.trace Q.keys
        (runProposer S Q.run.2 Q.hn) s P ∧
      Q.trace.ProposesAt (runProposer S Q.run.2 Q.hn s) k P ∧
      Q.trace.AcceptAt (runProposer S Q.run.2 Q.hn s) k P ∧
      Q.trace.time k = Q.params.ts s ∧ P.slot = s ∧
      Regimes.Growing.ReadyAt Q.trace Q.keys
        ((Sys (goldilocks S) V).cDur (K S A) Q.run)
        (runProposer S Q.run.2 Q.hn s) (Q.params.ts s) := by
  obtain ⟨k, P, hhold, hP, ht, hlabel, hnode⟩ :=
    duty_proposal_run_at S A V Q.run Q.hn Q.valid Q.noCollision hs hth hduty
  have hrun := simTraceAt_goldilocksRun S Q.run.2 Q.hn Q.valid
  have hnc := noCollRun_simTraceAt S Q.run.2 Q.hn Q.valid Q.noCollision
  exact ⟨k, P, Healing.Growing.honestProposalRun_of_proposesAt_at hrun hnc hhold rfl hP hlabel,
    hP, proposal_accepted_at hrun hnc (ht ▸ hnode.1) hP, ht, hlabel, hnode⟩

end Consensus.Goldilocks.Obligations.Growing

end
