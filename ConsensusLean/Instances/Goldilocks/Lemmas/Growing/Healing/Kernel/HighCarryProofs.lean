module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighCarry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginLabel
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LockWriter
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # The no-Catch carry steps of retained high-origin votes

The growing forms of `Healing.ResetPremisesUpTo.first_carry_of_finalized_anc` and
`later_carry_of_finalized_anc` (`Healing/Retention/Boot`), without the catch-up premise: every
counted vote is sent, and its head accepted, by a node honest at that cut, after GST
(`carry_of_post_gst_senders_at`).

An acceptance of a head above a high origin is after the snapshot cut `c_z`
(`cutZ_lt_of_anc_at`): `H_z` covers what the acceptor held while it was honest. A genesis head is
excluded by the height of a high origin (`not_genesis_above_at`). -/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Vote Payload)
open ProposalImpl

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- **An acceptance of a head above a high origin is after GST**, for an acceptor honest
at its acceptance. -/
private theorem gst_le_acceptance {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x : Fin sp.n} {i j : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g x i j B) {w : Fin sp.n} {c : Nat}
    (hwc : w ∈ H (tr.time c))
    {W : AC.Blk sp.n (List (FG.Att sp.n))} (hacc : tr.projAC.AcceptAt w c W)
    (hBW : Anc (tr.HonestBlocksAt H) B W) : g ≤ tr.time c := by
  have hrun := hp.run
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hp.noColl
  obtain ⟨ellC, hcC, heC⟩ := hacc
  have hrC := hac.localRun.upTo (hrun.time_nonneg c)
  have hcC' := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hcC)
  have hWc : W ∈ (tr.state w c).fg.tree :=
    (frame_tree_subset_at hrun hp.noColl hwc hcC).2
      ((AC.accept_new sp hrC hwc ⟨ellC, hcC', heC⟩).1 ellC hcC')
  have := ProposalImpl.cutZ_lt_of_anc_at hp ho hwc hWc hBW
  linarith [ProtocolBlocks.lt_cutZ sp g, AC.le_gbar g, sp.toParams.hΔ]

/-- A high origin's counted votes reach a next-slot honest cast without Catch. -/
theorem first_carry_of_finalized_anc_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {i j k : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)}
    (ho : HighOrigin tr H g x i j B)
    (hfl : Compose.StoredFastLockAt tr x i j B CV)
    (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) (_hkb : tr.time k ≤ b)
    (hs : e.msg.slot = j + 1) (hF : Anc (tr.HonestBlocksAt H) ell.frame.F B) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y k e j CV := by
  have hrun := hp.run
  have hm := hrun.time_mono
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hp.noColl
  have hx := hrun.antitone (le_max_right _ _) ho.1
  have hxU : (tr.state x i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨x, i, tr.time i, hrun.time_nonneg i, fun _ hq => hm hq.le, hx, h⟩
  obtain ⟨ellw, D, hcw, hflD, rfl⟩ := hfl
  have hBD : Anc (tr.HonestBlocksAt H) (ellw.frame.viableAncestor D) D :=
    (AC.anc_viableAncestor _ D).mono
      ((frame_tree_subset_at hrun hp.noColl hx hcw).2.trans hxU)
  have hgj : g ≤ sp.ts j := by
    have := hp.cutZ_le_ts_of_highOrigin_at ho
    linarith [ProtocolBlocks.lt_cutZ sp g, AC.le_gbar g, sp.toParams.hΔ]
  refine carry_of_post_gst_senders_at hp hgj hy hc hs fun v hv => ?_
  obtain ⟨hvs, ⟨k', hxk, hsend, hk1, hk2⟩, Hv, hHvU, hHvr, hDHv, hacc⟩ :=
    fastLock_writer_at hac.localRun hac.vstart hx hflD v hv
  have hBHv := hBD.trans hDHv
  refine ⟨hvs, ⟨x, k', hxk, hsend, hk1, hk2⟩, Hv, hHvr, hF.trans hBHv, ?_⟩
  rcases hacc with hg | ⟨q, hxq, haq, hqt⟩
  · exact (hp.not_genesis_above_at ho hHvU hBHv hg).elim
  exact ⟨x, q, hxq, haq, gst_le_acceptance hp ho hxq haq hBHv, hqt⟩

/-- Earlier honest votes extending a high origin reach a later cast without Catch. -/
theorem later_carry_of_finalized_anc_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {i j k m : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g x i j B)
    (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) (_hkb : tr.time k ≤ b)
    (hs : e.msg.slot = m + 1) (hjm : j < m)
    (hF : Anc (tr.HonestBlocksAt H) ell.frame.F B)
    (hprior : ∀ z q e', q < k → Compose.Growing.HVoteAt tr H z q e' →
      e'.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y k e m
      {v | ∃ z q e', Compose.Growing.HVoteAt tr H z q e' ∧ e'.msg = v ∧ v.slot = m} := by
  have hrun := hp.run
  have hm := hrun.time_mono
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hp.noColl
  have hU := hac.localRun.coherent
  have hZj := hp.cutZ_le_ts_of_highOrigin_at ho
  have hjm' := (AC.ts_le_iff sp).mpr (show (j : Int) ≤ m by clear * - hjm; omega)
  have hgm : g ≤ sp.ts m := by
    linarith [ProtocolBlocks.lt_cutZ sp g, AC.le_gbar g]
  have hrk := hac.localRun.upTo (hrun.time_nonneg k)
  have hck : AC.CastAt (tr.projAC.upTo (tr.time k)) y k ell e :=
    AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hyk := (AC.castAt_specU hrk.toU hy hck).2.1
  change e.msg.slot = sp.slot (tr.time k) at hyk
  refine carry_of_post_gst_senders_at hp hgm hy hc hs ?_
  rintro v ⟨z, q, e', hzv, rfl, hvs⟩
  obtain ⟨hzq, ellq, hcq, he'⟩ := Compose.Growing.hVoteAt_iff.mp hzv
  have hrq := hac.localRun.upTo (hrun.time_nonneg q)
  have hcq' : AC.CastAt (tr.projAC.upTo (tr.time q)) z q ellq e' :=
    ⟨(Trace.upTo_callAt _).mpr ⟨le_rfl, hcq⟩, he'⟩
  have hzs := (AC.castAt_specU hrq.toU hzq hcq').2.1
  change e'.msg.slot = sp.slot (tr.time q) at hzs
  change e'.msg.slot = m at hvs
  have hqk : q < k := by
    by_contra hn
    have := AC.slot_mono sp (hrun.time_nonneg k) (hm (not_lt.mp hn))
    clear * - this hyk hzs hvs hs; omega
  obtain ⟨Hv, hHvU, hHvr, hBHv⟩ := hprior z q e' hqk hzv hvs
  obtain ⟨⟨Hd, hHd, hHdr, -⟩, hqt⟩ := Compose.cast_head_fcRoot hrq hac.vstart hzq hcq'
  have hHdU := (AC.frameIn_of_callAt hrq hzq hcq'.1).2 hHd
  obtain rfl : Hd = Hv := hU.1 hHdU hHvU (hHdr.trans hHvr.symm)
  change tr.time q ≤ sp.ts e'.msg.slot + sp.Δ at hqt
  rw [hvs] at hqt
  have hqt' : tr.time q < sp.ts m + 2 * sp.Δ := by linarith
  have hmq : sp.ts m ≤ tr.time q :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg q) m).mpr (by
      clear * - hzs hvs; omega)
  refine ⟨hvs, ⟨z, q, hzq, ⟨ellq, hcq, Or.inl ⟨e', he', rfl⟩⟩, hmq, hqt'⟩, Hd, hHdr,
    hF.trans hBHv, ?_⟩
  have hcq'' := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hcq)
  rcases Compose.frame_anc_acceptedU hrq.toU hzq q ellq hcq'' Hd hHd Hd .refl with hg |
      ⟨c, hcq₀, hacc⟩
  · exact (hp.not_genesis_above_at ho hHdU hBHv hg).elim
  obtain ⟨-, hacc⟩ := (ACTrace.upTo_acceptAt).mp hacc
  have hct : tr.time c ≤ tr.time q := hm hcq₀
  have hzc := hrun.antitone hct hzq
  exact ⟨z, c, hzc, hacc, gst_le_acceptance hp ho hzc hacc hBHv,
    hct.trans_lt hqt'⟩

end Consensus.Goldilocks.Healing.Growing.KernelProof

end
