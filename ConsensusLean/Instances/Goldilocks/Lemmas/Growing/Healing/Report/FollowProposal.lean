module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.CertsAgree
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkFacts
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPointLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.HeadLock
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignedRows
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.EngineRepresentation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.ProtocolBlocks.Lemmas.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AgreeSetting
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Inclusion
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HonestProposal

public section

/-! # Proposal parent viability at its own honest call -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

/-- A proposal remains unique through the proposer's honesty deadline, not after compromise. -/
theorem proposal_frame_unique_at
    {sp : ACParams}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {p : Fin sp.n} {k u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hpH : p ∈ H (sp.ts u + sp.Δ)) (hdes : p = proposer u)
    (hactual : tr.ProposesAt p k P) (hPs : P.slot = u) (hu : 0 < u)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y j ell)
    (hjt : tr.time j ≤ sp.ts u + sp.Δ)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQ : Q ∈ ell.frame.tree)
    (hQu : Q.slot = u) : Q = P := by
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  subst hdes
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, q, -, ⟨ella, hca, hblock⟩, hqt⟩ :=
    honestProposalRun_of_proposesAt_at hrun hnc hpH rfl hactual hPs
  have hqu : tr.time q ≤ sp.ts u + sp.Δ := hqt.trans_le (by linarith [sp.toParams.hΔ])
  have hpq := hrun.antitone hqu hpH
  have hca' := (Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hca⟩
  have hPm := (AC.accept_new sp (hac.upTo (hrun.time_nonneg q)).localRun hpq
    ⟨ella, hca', hblock⟩).1 ella hca'
  have hQr : Q.root ≠ sp.genesisRoot := by
    intro hg
    rw [Compose.Growing.honestAt_eq_genesis hrun hac.localRun.coherent
      ((Compose.Growing.frameIn_at hrun hnc hy hc).2 hQ) hg] at hQu
    simp only [Params.genesisBlock] at hQu
    omega
  exact (hac.honest.one_block_before hrun.antitone hpq hca hPm hqu hy hc hQ hjt
    (hactual.2.1 ▸ hpH)
    (by rw [hactual.2.1, hac.honest.proposer Q ⟨y, j, ell, hy, hc, hQ⟩ hQr, hQu])
    (hPs.trans hQu.symm)).symm

end Consensus.Goldilocks.Healing.Growing

end
