module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesRelay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ServiceCarry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Optimistic
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Healing.Proposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OriginSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.UnanimousStep
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Optimistic early-witness propagation over a frame window

The stock optimistic transfer reads the proved AC projection. Historical sends and acceptances
are transported from the writer's honest prefix to independently honest readers.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)
open Consensus.Goldilocks.Healing.Growing (ACResetService CatchRun NoRestartAfter
  CommitteeHalfUpTo)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- **The viable witness of an honest vote.** The head walk starts at a viable block and stays in
the viable tree, so a block below the vote's head is below a viable head of the voter's frame. -/
theorem vote_viable_witness_at {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {b : Time} (hf : CertsAgree tr H b)
    {z : Fin sp.n} {q : Nat} (hz : z ∈ H (tr.time q)) (hqb : tr.time q ≤ b)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC z q ell e) {D : AC.Blk sp.n (List (FG.Att sp.n))}
    (hD : AC.VoteExtends (tr.HonestBlocksAt H) e.msg D) :
    ∃ Q ∈ ell.frame.tree, Q ∈ ell.frame.viableHeads ∧ Anc (tr.HonestBlocksAt H) D Q := by
  obtain ⟨hΦ, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hz hc.1
  obtain ⟨R, hR, hvR, hFR⟩ := full_frame_viable_witness_at hrun hnc hz hf hqb
  rw [← Compose.Growing.frame_of_projAC_at hrun hz hc.1] at hR hvR hFR
  have hA := Healing.getAnchor_viable hΦ e.readPoint (tr.time q)
    (Frame.mem_viableTree_iff.mpr ⟨hΦ.rooted.1, .refl, R, hR, hvR, hFR⟩)
  obtain ⟨Hd, hHd, hHr, hDH⟩ := hD
  have hH := (Compose.Growing.castAt_spec_at hrun hnc hz hc).2.2.2
  rw [AC.getHead_eq_ghost] at hH
  have hgh := AC.anc_ghost (sp := sp) (score := AC.headScore sp ell.frame
      (AC.mergedVoteView sp e.readPoint ell.frame e.msg.slot) ((e.msg.slot : Int) - 1))
    (eligible := AC.headEligible sp ell.frame (tr.time q)
      (AC.mergedVoteView sp e.readPoint ell.frame e.msg.slot) ((e.msg.slot : Int) - 1))
    (show ell.frame.viableTree (AC.voteDomain sp e.readPoint ell.frame e.msg.slot) ⊆
      ell.frame.viableTree ell.frame.tree from fun X hX => by
        obtain ⟨h1, h2, Q, hQ, hv, h3⟩ := Frame.mem_viableTree_iff.mp hX
        exact Frame.mem_viableTree_iff.mpr ⟨AC.voteDomain_subset_tree h1, h2, Q,
          AC.voteDomain_subset_tree hQ, hv, h3⟩) ell.frame.tree.ncard hA
  have hV := (Relation.ReflTransGen.cases_tail hgh).elim (fun h => h ▸ hA) fun ⟨_, _, h⟩ => h.2.1
  obtain ⟨Q, hQ, hvQ, hHQ⟩ := Frame.viableTree_witness hV
  refine ⟨Q, hQ, hvQ, hDH.trans ?_⟩
  rw [(Compose.Growing.honestBlocksAt_coherent hrun hnc).1 hHd
    (hsub (Frame.viableTree_subset hV)) (hHr.trans hH)]
  exact hHQ.mono hsub

/-- **The first proposal after an optimistic write**: when a prefix `X` of a slot-`s` optimistic
write is in the viable tree of a slot-`(s+1)` proposal call, the proposal's head extends `X`. -/
private theorem proposal_extends_of_optimistic_at {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g b : Time}
    (hsvc : ACResetService tr H g)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    {s : Nat} (hm : gbar g ≤ sp.ts s) {X D : AC.Blk sp.n (List (FG.Att sp.n))}
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c)) {CV : Set (AC.Vote sp.n)}
    (hopt : AC.OptimisticLockAt tr.projAC x c s D CV)
    (hXD : Anc (tr.HonestBlocksAt H) X D)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) (hib : tr.time i ≤ b)
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hcall : ell.call = .proposal) (hti : tr.time i = sp.ts (s + 1 : Nat))
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay))
    (hX : X ∈ ell.frame.viableTree ell.frame.tree) (hK : CommitteeHalfUpTo tr H K g b) :
    Anc (tr.HonestBlocksAt H) X d.head := by
  have hΔ := sp.toParams.hΔ
  have hts := hti.trans (AC.ts_succ s)
  have ht0 := hrun.time_nonneg i
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have hU := hac.localRun.coherent
  have hcs2 := hK.cs2 s hm (by linarith)
  have hrs : ∀ k ≤ i, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts s := fun k hk hr =>
    (hnr y k (hrun.antitone (hrun.time_mono hk) hy) (Compose.projAC_restartAt.mp hr)).trans hm
  refine AC.Growing.ProposalSources.optimistic_first_proposal_anc_at hac hK.facts.hP
    (hK.facts.hsize s) (hcs2 _ ht0 hib) hx hopt hXD hy hc (AC.proposal_slot hti) hd
    ⟨Frame.viableTree_subset hX, Or.inl hX⟩ ?_ ?_
  · -- the writer released each counted vote and accepted its head early enough for the proposer
    intro v hv
    obtain ⟨hvs, ⟨k, hk, hsend, hklo, hkhi⟩, B, hB, hBr, hDB, hacc⟩ :=
      Compose.Growing.writer_votes_at hrun hnc hx (Or.inr hopt) v hv
    have hheld := AC.Growing.sync_window_before_forward hac.localRun
      (hsvc.ac_service_at hrun (hi := tr.time i) le_rfl) hk hsend
      ((AC.le_gbar g).trans (hm.trans hklo)) (show tr.time k + sp.Δ ≤ tr.time i by linarith) hy hc
      (fun r hr hrr => (hrs r hr hrr).trans hklo) (show tr.time k + sp.Δ ≤ tr.time i by linarith)
      fun t (htlo : tr.time k ≤ t) (hthi : t < tr.time k + sp.Δ) => by
        rw [AC.slot_of_mem sp s (hklo.trans htlo) (by rw [AC.ts_succ]; linarith), hvs]
        omega
    obtain ⟨hΦ, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc
    obtain ⟨hBt, ha⟩ := UnanimousStep.relay_before_freeze_at hrun hnc hsvc hcatch hm hy hc
      hti.ge hrs hB (hacc.imp_right fun ⟨q, hq⟩ => ⟨x, q, hq⟩)
      (((Frame.mem_viableTree_iff.mp hX).2.1.mono hsub).trans (hXD.trans hDB))
    have hstamp := Compose.Growing.blockStamp_lt_of_acceptedBefore_at hrun hnc hy hc hBt
      (ha.imp_right fun ⟨q, _, hq⟩ => ⟨q, hq⟩)
      (fun q hq hrq => (hrs q hq hrq).trans_lt (by linarith)) (by linarith)
    exact AC.heldAtProposal_iff.mpr ⟨by rwa [hvs] at hheld, B, hBt, hBr,
      hstamp.trans (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))⟩
  · -- a stored lock of slot at least `s` is below an optimistic lock of slot `s`
    refine AC.highLocksCompatible_iff.mpr fun l hl _ hsl L hL hLr => ?_
    have hacp := hac.upTo ht0
    have hst : (tr.projAC.upTo (tr.time i)).state y i = tr.projAC.state y i :=
      Trace.upTo_state tr.projAC y fun _ hk => hrun.time_mono hk.le
    have hslot := Compose.proposal_locks_slot_of (hrun.upTo ht0) (hnc.upTo _) hy (s := s + 1)
      (i := i) (K := K) (ℓp := ell) (d := d) (pay := pay)
    rw [RunTrace.upTo_projAC, hst] at hslot
    have hls := hslot ((Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hc⟩) hcall hd hti
      (AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hK.facts.hP _)
      (hK.cs2 (s + 1) (by linarith) (hti ▸ hib) _ ht0 hib) l (by
        rwa [RunTrace.upTo_state_of_le hrun.time_mono le_rfl,
          ← Compose.Growing.projAC_state_at hrun hy])
    obtain ⟨O, hLO, a, CW, ho⟩ := AC.proposal_high_lock hacp.localRun hacp.vstart hy hti
      (hst.symm ▸ hl) hsl hL hLr
    rw [show l.slot = s by omega] at ho
    obtain ⟨hat, ho⟩ := (AC.upTo_optimisticLockAt hrun.time_mono).mp ho
    have hci := (Compose.Growing.optimistic_time_at hrun hopt).2
    have hmax : max (tr.time a) (tr.time c) ≤ tr.time i := max_le hat (by linarith)
    rcases Compose.Growing.SleepyKernel.optimistic_sources_compatible_at hac hK.facts.hP
      hK.facts.hsize (hrun.antitone hat hy) hx (hcs2 _ (le_max_of_le_left (hrun.time_nonneg a))
        (hmax.trans hib)) ho hopt with hOD | hDO
    · exact AC.anc_total hU (hLO.trans hOD) hXD
    · exact AC.anc_total hU hLO (hXD.trans hDO)

/-- **An optimistic lock's block stays below the later heads**: an honest supporter's
vote gives a viable witness for the window. -/
theorem _root_.Consensus.Goldilocks.Shadow.PU.Growing.optimistic_later_heads_at
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g b : Time}
    (hsvc : ACResetService tr H g)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : CertsAgree tr H b)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    {s N M : Nat} (hm : gbar g ≤ sp.ts s) (hmb : sp.ts N + sp.Δ ≤ b)
    {isTop : Prop} {J D : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s) (sp.ts N + sp.Δ) M isTop J)
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c)) {CV : Set (AC.Vote sp.n)}
    (hopt : AC.OptimisticLockAt tr.projAC x c s D CV)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → e.msg.slot = r →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg D) ∧
      (∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell →
        ell.call = .proposal → tr.time i = sp.ts r → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) D d.head) := by
  intro r hrlo hrN
  have hΔ := sp.toParams.hΔ
  have hsN : sp.ts (s + 1 : Nat) ≤ sp.ts N := (AC.ts_le_iff sp).2 (by exact_mod_cast hrlo.trans hrN)
  have hstep := AC.ts_succ s (sp := sp)
  -- an honest supporter `w` votes at `a`, with a viable head `Q` above `D`
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  obtain ⟨-, hci⟩ := Compose.Growing.optimistic_time_at hrun hopt
  have hcb : tr.time c ≤ b := by linarith
  obtain ⟨a, hac', e, ⟨ellw, hcast⟩, hw, -, hes, hDe⟩ :=
    (AC.Growing.OptimisticLockAt.confirmation hac hx hopt).supporter hac hK.facts.hP (fun _ =>
      hK.cs2 s hm (by linarith) _ (hrun.time_nonneg c) hcb) nofun
  generalize e.msg.val = w at hcast hw
  replace hw := hrun.antitone (hrun.time_mono hac') hw
  obtain ⟨halo, hat⟩ := Compose.Growing.cast_time_at hrun hnc hw hcast
  rw [hes] at halo hat
  replace hat : tr.time a < sp.ts s + 2 * sp.Δ := by linarith
  have hcw := hcast.1
  have hahi : tr.time a ≤ sp.ts N + sp.Δ := by linarith
  obtain ⟨Q, hQw, hvQ, hXQ⟩ :=
    vote_viable_witness_at hrun hnc hf hw (hahi.trans hmb) hcast hDe
  have hwit := early_witness_viable hrun hframe hw halo hahi hcw hvQ
  have hQ : Q ∈ (tr.state w a).fg.tree := by
    have h := hQw
    rw [Compose.Growing.frame_of_projAC_at hrun hw hcw, Node.frame_eq, Store.toFrame_tree] at h
    exact h.1
  have hW := Healing.windowWitness_of_frameWindow hrun hnc hframe hf hmb hw hQ hwit
  have hfin (y : Fin sp.n) (i : Nat) (hy : y ∈ H (tr.time i)) (hlo : sp.ts s ≤ tr.time i)
      (hhi : tr.time i ≤ sp.ts N + sp.Δ) : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F Q :=
    hframe.finalized_below_descendant_at hrun hnc hy hw hw hf (hhi.trans hmb) (hahi.trans hmb)
      hlo hhi hQ hwit hQ .refl
  -- the votes of slot `s + 1` extend `D` by the optimistic transfer
  have hbase := next_votes_of_windowWitness_at hrun hnc hsvc hawake hcatch hm (by linarith)
    hw hat hcw hQw hW hfin hXQ fun y i ell e hy hc hs hhi hFX hviab ih => by
      have ht0 := hrun.time_nonneg i
      have hib := hhi.trans hmb
      rw [← Compose.Growing.frame_of_projAC_at hrun hy hc.1] at hFX
      have hcarry := KernelProof.writer_carry_service_at hrun hnc hsvc hcatch hm hx hy
        (Or.inr hopt) hc hs hFX
      exact AC.Growing.optimistic_transfer_stored
        hac K
        (AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hK.facts.hP)
        (AC.CommitteeTAt.upTo hrun.antitone (hK.facts.committeeTAt hrun hnc)) hK.facts.hsize
        hx hopt .refl (hK.cs2 s hm (by linarith) _ ht0 hib)
        (hK.cs2 (s + 1) (by linarith) (by linarith) _ ht0 hib) hy hc hs hcarry
        hviab (fun z k hki hz ev hv hes => ih z k ev hki hz hv hes)
  obtain ⟨hvotes, hlater⟩ := Shadow.PU.Growing.later_heads_of_windowWitness_at hrun hnc hsvc
    hawake hcatch hnr hm hmb hw hat hcw hQw hW hfin hXQ hbase hK r hrlo hrN
  refine ⟨hvotes, fun y i ell hy hc hcall hti d pay hd => ?_⟩
  rcases hrlo.eq_or_lt with rfl | hlt
  swap
  · exact hlater hlt y i ell hy hc hcall hti d pay hd
  -- the proposer of slot `s + 1` holds the witness
  have hlo : sp.ts s ≤ tr.time i := by linarith
  have hhi : tr.time i ≤ sp.ts N + sp.Δ := by linarith
  have hfr := Compose.Growing.frame_of_projAC_at hrun hy hc
  have hQt := frame_relay_before_at hrun hnc hsvc hcatch hw hy
    (fun r hr => hnr _ r (hrun.antitone (hrun.time_mono hr) hy)) hcw hc hQw (by linarith)
    (by linarith) (by rw [hfr, Node.frame_eq, Store.toFrame_F]; exact hfin y i hy hlo hhi)
  rw [hfr, Node.frame_eq, Store.toFrame_tree] at hQt
  obtain ⟨hFQ, hvQ⟩ := hW.held y i hy hlo hhi hQt.1
  rcases Healing.witness_frame_of_held hrun hnc hy hc hQt.1 hFQ hvQ hXQ with
    hXF | ⟨-, hXt, hroot, hQ, hvQ, hXQf⟩
  · exact hXF.trans (UnanimousStep.proposal_extends_finalized_at hrun hnc hy hc hd)
  · exact proposal_extends_of_optimistic_at hrun hnc hsvc hcatch hnr hm hx hopt .refl hy
      (hhi.trans hmb) hc hcall hti hd
      (Frame.mem_viableTree_iff.mpr ⟨hXt, hroot, Q, hQ, hvQ, hXQf⟩) hK

end Consensus.Goldilocks.Healing.Growing

end
