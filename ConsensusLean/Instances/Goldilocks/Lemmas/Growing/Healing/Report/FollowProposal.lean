module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowLocal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HonestProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift

public section

/-! # Proposal parent viability at its own honest call -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

/-- Full-frame parent viability is local to the proposer's honest observation. -/
theorem proposal_parent_viable_full_frame_at
    {sp : ACParams}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {y : Fin sp.n} {i s : Nat} (hy : y ∈ H (tr.time i))
    {b : Time} (hf : CertsAgree tr H b) (hib : tr.time i ≤ b)
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hcall : ell.call = .proposal) (hti : tr.time i = sp.toParams.slotTime s)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hp : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 =
      some (d, pay)) : d.head ∈ ell.frame.viableHeads := by
  have hr := (Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo (hrun.time_nonneg i)
  obtain ⟨Q, hQ, hv, hroot⟩ :=
    Healing.Growing.full_frame_viable_witness_at hrun hnc hy hf hib
  rw [← Compose.Growing.frame_of_projAC_at hrun hy hc] at hQ hv hroot
  exact Healing.proposal_head_viable hr.localRun hr.vstart hy
    ((Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hc⟩) hcall hti
    (by rw [Trace.upTo_state tr.projAC y fun k hk => hrun.time_mono hk.le]; exact hp)
    (Frame.mem_viableTree_iff.mpr ⟨(Compose.Growing.frameIn_at hrun hnc hy hc).1.rooted.1,
      .refl, Q, hQ, hv, hroot⟩)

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
