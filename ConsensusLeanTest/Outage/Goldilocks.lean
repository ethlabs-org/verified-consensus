module
public import ConsensusLean.Proofs.RegimesRealizable.Main
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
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
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignedRows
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
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.HealthyRunStock
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GuardIdle
import ConsensusLean.Lemmas.Shape.Trace
import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Obligations.Main
import ConsensusLeanTest.Outage.Sleepy

@[expose] public section

/-! # Goldilocks: an outage with late messages and a transaction at stake

`goldilocks_lateOutage` is a run in the outage regime of `GoldilocksCorrect`. A message of an
honest validator does not reach another honest node, awake throughout, before the outage ends, and a
node read a transaction as stable before the outage. In `goldilocks_lateOutage_growth` the reader of
that transaction is compromised later. `Proofs/RegimesRealizable/LateOutage`
says what these runs show and what they do not. `Occurs` asks for such runs; here they come with
everything that `LateOutage` says, and with `Noticed`. -/

namespace Consensus.Goldilocks
open Model AsChainShape Blocks Outages

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V]

/-- With an outage budget of 15 delays or more (`k ≥ 5`) a transaction can be read as available
within the outage, if there were none. -/
private theorem budget_covers (A : ContractAssumptions S) (hk : 5 ≤ S.k) :
    ∃ i, (goldilocksAdvert A).params.latency .available i + 2 ≤
      (goldilocksAdvert A).params.budget := by
  refine ⟨⟨1, A.deepAdmits_one⟩, ?_⟩
  change 4 * 1 + 6 + 2 ≤ 4 * S.k - 5
  omega

variable (S) (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn) (A : ContractAssumptions S)
  (V : Type) [Fintype V] [DecidableEq V]
  (hr : (goldilocksAdvert A).params.Room (Fintype.card V)) {Δ : Time} (hΔ : 1 < Δ) (k : Nat)
  (i : (goldilocksAdvert A).Idx)
include hq hr hΔ

/-- **A Goldilocks outage with late messages and a transaction at stake**, at every delay above 1,
armed as late as wished and at every leader window `i`. At `S.k ≥ 5` the outage is also noticed:
without it, another node reads a transaction as available that it does not read. -/
theorem goldilocks_lateOutage :
    ∃ (E : Env V) (rho : Model.Run (goldilocksFamily S) E) (T b₀ b₁ : Time) (u : V),
      StaticFaults rho.point ∧ (k : Time) * Δ ≤ T ∧
      LateOutage (goldilocksLeaders S) (goldilocksAdvert A) Δ i rho T b₀ b₁ u ∧
      (5 ≤ S.k → Noticed (goldilocksAdvert A) rho b₀ b₁) := by
  have hz : (0 : Tx) ∉ [1] := by simp
  have : S.Stock := ⟨hq⟩
  have h5 := (Obligations.meetsObligations_optimalFaultTolerance S A).room_iff _ |>.1 hr
  obtain ⟨h1, h2, h3⟩ := Growing.outage_facts (K := goldilocksAdvert A)
    (Obligations.sleepyNumbers S A) V (by omega)
  obtain ⟨E, rho, T, b₀, b₁, u, hs, hT, h, -, h'⟩ := exists_lateOutage
    (Obligations.meetsObligations_admissible S A) hr (by omega)
    ((sleepyCorrect_of_assumptions S hq A).liveOn _ V [1])
    h1 h2 h3 rfl rfl hz hΔ k i
  exact ⟨E, rho, T, b₀, b₁, u, hs, hT, h,
    fun hk => h' (List.mem_singleton_self 1) (budget_covers A hk)⟩

/-- **The same with growing faults**: the reader `u` is compromised at `κ`, after it read the
transaction, and another node is ready after both that and the recovery point. -/
theorem goldilocks_lateOutage_growth :
    ∃ (E : Env V) (rho : Model.Run (goldilocksFamily S) E) (T b₀ b₁ : Time) (u : V) (κ : Time),
      (k : Time) * Δ ≤ T ∧
      LateOutage (goldilocksLeaders S) (goldilocksAdvert A) Δ i rho T b₀ b₁ u ∧ T < κ ∧
      u ∈ rho.point.faultyAt κ ∧
      ∃ w t, b₁ + delays rho (goldilocksAdvert A).params.recovery ≤ t ∧ κ ≤ t ∧ t ≤ rho.horizon ∧
        rho.point.Ready (delays rho (goldilocksAdvert A).params.catchUp) w t := by
  have : S.Stock := ⟨hq⟩
  have hz : (0 : Tx) ∉ [1] := by simp
  have h5 := (Obligations.meetsObligations_optimalFaultTolerance S A).room_iff _ |>.1 hr
  obtain ⟨h1, h2, h3⟩ := Growing.outage_facts (K := goldilocksAdvert A)
    (Obligations.sleepyNumbers S A) V (by omega)
  obtain ⟨E, rho, T, b₀, b₁, u, κ, hT, h, hκ, huf, -, hw⟩ :=
    exists_lateOutage_growth (Obligations.meetsObligations_admissible S A) hr (by omega)
    ((sleepyCorrect_of_assumptions S hq A).liveOn _ V [1])
    h1 h2 h3 rfl rfl hz hΔ k i
  exact ⟨E, rho, T, b₀, b₁, u, κ, hT, h, hκ, huf, hw⟩

end Consensus.Goldilocks
end
