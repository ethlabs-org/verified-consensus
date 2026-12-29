module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyAssumptions
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Effective
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.MassExit
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Split
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Goldilocks
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.ChangesOccur
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Fresh
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.HealthyRunStock
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.HealthyFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.OutageSupply
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ReadTransport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Base
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Read
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CatchProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.SignCalendar
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Accountable
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.QuerySlot
import ConsensusLean.Lemmas.Model.Constant
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SentForward
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationReset
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyPreparationTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SignedTick
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.SignTick
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CoefficientAdapters
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.Confirmed
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Safety
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Members
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OutageArmingSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Population
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedProtection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.OutagePostStop
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Accountable
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.ProposalHeight
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GuardIdle
import ConsensusLean.Lemmas.Shape.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Occurs
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Offline
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Instances.Goldilocks.Proofs.Always.Main
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # Goldilocks is correct with every policy that hands over and settles

The guarantees under the regimes hold because the healthy, sleepy and outage proofs of Goldilocks
hold for any quorum rule. A policy has to supply two facts about chains: `HandsOver` gives
accountability, and turns a bound on the weight of the tables in use into the facts about the rule;
`Settles r` makes requests take effect. `goldilocks_split` speaks about the chains of the Goldilocks
node, and `goldilocks_with` about the sets that it shows. -/

namespace Consensus.Goldilocks.TableRule
open Model AsChainShape Obligations

variable {M : Mechanism} {r : Nat}

/-- **The always guarantees need no assumption set**: they hold for every setup that counts with a
policy that hands over. -/
theorem goldilocks_alwaysCorrect (hM : M.HandsOver) (S : Setup) (hS : S.quorum = M.quorum) :
    Dynamic.AlwaysCorrect (views M (goldilocksHost S)) (goldilocksTxs S) (1 / 3) := by
  intro V _ _ E rho hs
  -- accountability is stated at an advert, of which it reads `α` alone
  let K : Advert := ⟨Unit, ⟨()⟩, Params.standard 1 0 0 (fun _ _ => 0) (fun _ _ => 0),
    fun _ _ => ⟨Blocks.Pattern.single, 1, 0⟩⟩
  have h := fun hn g hg => goldilocks_shared_accountable S hS hM E hn (K := K) (g := g) le_rfl
    rho hs hg
  exact ⟨goldilocks_always rho hs fun g hg => accountable_view rfl
      fun hn => (h hn g hg).imp_left And.left,
    requestsRead_view fun hn g hg => (h hn g hg).imp_left
      fun q _ _ hi _ hx => q.2.mem hi hx⟩

end Consensus.Goldilocks.TableRule
end
