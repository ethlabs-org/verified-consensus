module
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesViews
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.PreAdvance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.CallLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Client
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularTransfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.CarryPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ServiceCarry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Prior honest votes force a cast's prefix on its read horizon -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- Proposal-start provenance is local to the proposer's own honest call, at the slot committees
`K` of a run from `K`'s committee start. -/
theorem actual_proposal_start_live_origin_at
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g b : Time} {s₀ p i : Nat}
    (hgp : gbar g ≤ sp.ts p) (hib : tr.time i ≤ b)
    (hp : 1 ≤ p) (hmargin : s₀ + sp.k ≤ p)
    {ell : ACLabel (goldilocksNode sp)} (hz : proposer p ∈ H (tr.time i))
    (hc : tr.projAC.CallAt (proposer p) i ell) (hcall : ell.call = .proposal)
    (hti : tr.time i = sp.ts p)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hpay : (AC.acProposal sp (tr.projAC.state (proposer p) i) ell.frame (tr.time i)).2 =
      some (d, pay)) (hK : CommitteeHalfUpTo tr H K g b) :
    d.start = ell.frame.F ∨
      ∃ l ∈ AC.liveLocks sp (tr.projAC.state (proposer p) i).locks ell.frame (tr.time i),
        s₀ ≤ l.slot ∧ l.slot < p ∧ ∃ B ∈ ell.frame.tree,
          B.root = l.block ∧ ell.frame.Anc d.start B := by
  have hs := Compose.Growing.projAC_upTo_state hrun (y := proposer p) (le_refl (tr.time i))
  have h := Healing.actual_proposal_start_live_origin (hrun.upTo (hrun.time_nonneg i))
    (hnc.upTo _) (K := K) (i := i) (ell := ell) (d := d) (pay := pay)
    (by
      rw [RunTrace.upTo_projAC]
      exact AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hK.facts.hP _)
    hp (hK.cs2 p hgp (hti ▸ hib) (tr.time i) (hrun.time_nonneg i) hib) hmargin hz
  simp only [RunTrace.upTo_projAC, hs, Trace.upTo_time] at h
  exact h ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩) hcall hti hpay

namespace Core

/-- Prior-slot heads from validators honest at their own casts force the receiving walk: their
votes are carried to the cast, whose committee majority is read on its prefix. -/
theorem honest_prefix_of_finality_before_at
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g b : Time}
    (hsvc : ACResetService tr H g)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    {s : Nat} (hm : gbar g + 4 * sp.Δ ≤ sp.ts s)
    (hmb : sp.ts (s + 1 : Nat) + sp.Δ ≤ b)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hheads : ∀ x j ev, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j ev →
      ev.msg.slot = s → AC.VoteExtends (tr.HonestBlocksAt H) ev.msg B)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hB : B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
    (haB : ell.frame.Anc (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) B)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ell.frame.Anc B (AC.getHead sp e.readPoint ell.frame (tr.time i)
      (ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
      (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s) := by
  have hΔ := sp.toParams.hΔ
  have hd := hrun.time_nonneg i
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  obtain ⟨hstart, ht⟩ := Compose.Growing.cast_time_at hrun hnc hy hc
  rw [hes] at hstart ht
  have hstep := AC.ts_succ (sp := sp) s
  have hS := hK.healthy_base_before_at hrun hnc hsvc hawake hcatch hd (ht.trans hmb)
  obtain ⟨hPhi, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc.1
  have hcarry : AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s
      {v | ∃ x ∈ H (tr.time i), ∃ j ev, AC.VoteAt (tr.projAC.upTo (tr.time i)) x j ev ∧
        ev.msg = v ∧ v.slot = s} := by
    refine KernelProof.carry_of_service_senders_atWith hac
      (KernelProof.service_syncACAt hrun hsvc le_rfl)
      (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
        KernelProof.service_catch_at hrun hcatch hw ha ht hy hc hi hanc) (by linarith) hy hc hes ?_
    rintro v ⟨x, hx, j, ev, hv, rfl, hs⟩
    obtain ⟨hjd, ellx, hv⟩ := AC.upTo_voteAt.mp hv
    have hxj := hrun.antitone hjd hx
    obtain ⟨R, hR, hRr, hBR⟩ := hheads x j ev hxj ⟨ellx, hv⟩ hs
    obtain ⟨hlo, hhi⟩ := Compose.Growing.cast_time_at hrun hnc hxj hv
    rw [hs] at hlo hhi
    obtain ⟨⟨Hd, hHd, hHdr, -⟩, -⟩ := Compose.Growing.cast_head_fcRoot_at hrun hnc hxj hv
    obtain rfl : Hd = R := hac.localRun.coherent.1
      ((Compose.Growing.frameIn_at hrun hnc hxj hv.1).2 hHd) hR (hHdr.trans hRr.symm)
    refine ⟨hs, ⟨x, j, hxj, ⟨ellx, hv.1, Or.inl ⟨ev, hv.2, rfl⟩⟩, hlo, by linarith⟩, Hd, hHdr,
      ((hPhi.rooted.2 B (Frame.viableTree_subset hB).1).mono hsub).trans hBR,
      (Compose.Growing.frame_anc_accepted_at hrun hnc hxj hv.1 hHd .refl).imp_right
        fun ⟨k, hk, ha⟩ => ?_⟩
    have hkj := hrun.time_mono hk
    exact ⟨x, k, hrun.antitone hkj hxj, ha, by linarith⟩
  have hex := AC.honest_votes_in_slot_before hS hm (by linarith) fun x hx r _ hrs => by
    obtain ⟨hrd, hrs⟩ := ACTrace.upTo_restartAt.mp hrs
    rw [AC.ts_sub_one]
    exact (hnr x r (hrun.antitone hrd hx) (Compose.projAC_restartAt.mp hrs)).trans (by linarith)
  rw [← AC.viableTree_voteDomain_eq_of_viable ⟨B, hB⟩]
  exact AC.honest_prefix_of_carry sp (hac.upTo hd) K hS.hT hS.hsize
    (hS.cs2 s (by linarith) (by linarith)) hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hes
    (fun x hx j ev hv => hheads x j ev (hrun.antitone (AC.upTo_voteAt.mp hv).1 hx)
      (AC.upTo_voteAt.mp hv).2)
    (fun x hx hxK => by obtain ⟨j, ev, hv, hs, _⟩ := hex x hx hxK; exact ⟨j, ev, hv, hs⟩)
    (AC.carryAt_upTo (d := tr.time i) le_rfl (by linarith) hcarry)
    (AC.viableTree_voterBlockTree_subset_voteDomain hB) haB

end Core

end Consensus.Goldilocks.Healing.Growing

end
