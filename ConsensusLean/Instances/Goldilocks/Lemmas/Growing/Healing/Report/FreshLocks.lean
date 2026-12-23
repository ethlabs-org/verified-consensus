module
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshUpdate
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.UnanimousNextCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockVeto
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.LockHistory
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Window.ProposalViable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts

public section

/-! # Fresh and unanimous locks -/

namespace Consensus.Goldilocks.Healing.Growing

/-! ## No veto from compatible historical lock roots

Lock labels refer to historical honest blocks, while the veto is evaluated in the
receiver's current frame. Coherence bridges those two domains at the read cut.
-/

section

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- Compatible historical roots cannot veto a proposal in the current frame. -/
theorem no_veto_of_lock_roots_compatible_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y k ell)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPt : P ∈ ell.frame.tree)
    (hlocks : ∀ l ∈ (tr.projAC.state y k).locks,
      ∀ L ∈ tr.HonestBlocksAt H, L.root = l.block →
        Compatible (tr.HonestBlocksAt H) L P) :
    ¬ AC.conflictsWithLock sp (tr.projAC.state y k).locks ell.frame (tr.time k) P := by
  obtain ⟨hPhi, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc
  exact AC.no_veto_of_lock_roots_compatible hPhi
    (Compose.Growing.honestBlocksAt_coherent hrun hnc) hsub hPt hlocks

end

end Consensus.Goldilocks.Healing.Growing

namespace Consensus.Goldilocks.Healing.Growing.Shadow

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {hold : Time}
  {K : AC.CommitteeDict sp.n} {g ΔF b : Time} {u M : Nat} {isTop : Prop}
  {J P : AC.Blk sp.n (List (FG.Att sp.n))}
  (hframe : Generic.FrameWindow tr H (sp.ts u) (sp.ts (u + 1 : Nat) + 2 * sp.Δ) M isTop J)
  (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
    (AC.committeeStart sp.genesisRoot K))
  (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
  (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
  (hf : CertsAgree tr H b)
  (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
  (hmargin : gbar g + 2 * sp.Δ ≤ sp.ts u)
  (hjoin : ∀ x, x ∈ H (sp.ts u + sp.Δ) → AC.JoinedAt tr.projAC x (sp.ts u + sp.Δ))
  (hTb : sp.ts (u + 1 : Nat) + 2 * sp.Δ ≤ b)
  {z : Fin sp.n} (hz : z ∈ H (sp.ts u + sp.Δ)) (hdes : z = proposer u)
  {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = u)
  (hun : ∀ x i e, x ∈ H (tr.time i) → AC.VoteAt tr.projAC x i e →
    e.msg.slot = u → e.msg.head = P.root)
  (hK : CommitteeHalfUpTo tr H K g b)

/-! ## The proposal at the calls after its slot's votes -/

include hrun hnc hz hP hPs in
/-- The proposer accepts its own proposal at `t_u`, while honest. -/
private theorem proposal_accepted :
    tr.time (kP + 1) = sp.ts u ∧ z ∈ H (tr.time (kP + 1)) ∧ P ∈ tr.HonestBlocksAt H ∧
      tr.projAC.AcceptAt z (kP + 1) P := by
  have ht : tr.time kP = sp.ts u := by
    simpa only [sp.slotTime_eq, hPs, ACParams.ts] using hP.2.2
  have hzk : z ∈ H (tr.time kP) :=
    hrun.antitone (by rw [ht]; linarith [sp.toParams.hΔ]) hz
  obtain ⟨ha, hPt, -⟩ := Consensus.Goldilocks.Growing.LocalRun.accept_of_proposesAt
    hrun.toLocalRun hnc hrun.genesis_root_ok (fun y => Compose.requirements_from sp (hrun.vstart y))
    hzk hP
  obtain ⟨ell, hc, hcall, hta⟩ := Consensus.Goldilocks.Growing.LocalRun.accept_next
    hrun.toLocalRun hzk ha
  have hza : z ∈ H (tr.time (kP + 1)) := hta ▸ hzk
  exact ⟨hta.trans ht, hza, Compose.Growing.mem_honestBlocksAt hrun hza hPt,
    ell, Compose.projAC_callAt.2 hc, hcall⟩

include hframe hrun hnc hsvc hf hnr hmargin hTb hz hdes hP hPs in
/-- Late honest calls retain the primed proposal's full-frame geometry. -/
private theorem proposal_viable_after_votes
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y k ell)
    (hlo : sp.ts u + 2 * sp.Δ ≤ tr.time k)
    (hhi : tr.time k ≤ sp.ts (u + 1 : Nat) + 2 * sp.Δ) :
    P ∈ ell.frame.viableTree ell.frame.tree ∧ P ∈ ell.frame.viableHeads := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨hPt, hroot, hv⟩ := KernelProof.proposal_viable_at_call_primed_at'
    hframe hrun hnc hsvc hf hnr (by linarith) (by rw [AC.ts_succ]; linarith) hTb hz hdes hP hPs
    hy hc (by linarith) hhi
  exact ⟨Frame.mem_viableTree_iff.mpr ⟨hPt, hroot, P, hPt, hv, .refl⟩, hv⟩

include hframe hrun hnc hsvc hawake hf hcatch hnr hmargin hjoin hTb hz hdes hP hPs hun hK in
/-- Primed geometry supplies the window-free unanimous selection proof. -/
theorem unanimous_update_selection_primed_at'
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y k u ell) :
    P ∈ ell.frame.viableTree ell.frame.tree ∧
      AC.getConfirmation sp (tr.projAC.state y k) ell.frame u = some P ∧
      AC.fastSelect sp (tr.projAC.state y k) ell.frame u P = some P ∧
      ell.frame.viableAncestor P = P := by
  have ht : tr.time k = sp.ts u + 6 * sp.Δ := hu.2.2.1
  have hvi := (proposal_viable_after_votes hframe hrun hnc hsvc hf hnr
    hmargin hTb hz hdes hP hPs hy hu.1
    (by rw [ht]; linarith [sp.toParams.hΔ]) (by rw [ht, AC.ts_succ u]; linarith)).1
  exact Healing.Growing.unanimous_update_selection_at hrun hnc hsvc hawake hcatch hnr
    hmargin hjoin hTb hz hdes hP hPs hun hy hu hK hvi
    (Frame.viableAncestor_self_of_candidate (Compose.Growing.frameIn_at hrun hnc hy hu.1).1
      (Frame.ancestorCandidate_iff.mpr (Or.inr hvi)))

include hframe hrun hnc hsvc hawake hf hcatch hnr hmargin hjoin hTb hz hdes hP hPs hun hK in
/-- The next honest votes extend the unanimous proposal under the primed window. -/
theorem unanimous_next_votes_primed_at' :
    ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P := by
  have hΔ := sp.toParams.hΔ
  have hts := AC.ts_succ (sp := sp) u
  have hgu : gbar g ≤ sp.ts u := by linarith
  have hu0 : 0 < u := by
    refine Nat.pos_of_ne_zero fun h => ?_
    simp only [ACParams.ts, h, Nat.cast_zero, mul_zero] at hmargin
    linarith [AC.gbar_nonneg g]
  have hvotes := honest_votes_of_joined_before_at (hK.healthy_base_before_at hrun hnc hsvc hawake
    hcatch (Compose.Growing.ts_add_delta_nonneg u) (by linarith)) hgu hjoin
  have hshort : sp.ts u + sp.Δ ≤ sp.ts (u + 1 : Nat) := by linarith
  have hfault : ∀ t, sp.ts (u + 1 : Nat) ≤ t → t ≤ b → AC.FaultBoundK K u tr.projAC (H t) t := by
    intro t hlo htb
    have ht0 : 0 ≤ t := (Compose.Growing.ts_natCast_nonneg _).trans hlo
    have hslot := (AC.ts_le_iff_le_slot sp ht0 _).1 hlo
    exact KernelProof.faultBoundK_of_service_at hK hrun hawake hnr hgu (by linarith) ht0
      (hgu.trans ((AC.ts_le_iff sp).2 (by omega))) htb
  -- an honest member of the slot-`u` committee witnesses `P` by the slot's vote deadline
  obtain ⟨w, hwK, hw, -⟩ := Set.nonempty_of_ncard_ne_zero
    (Nat.ne_zero_of_lt (hfault _ le_rfl (by linarith)))
  obtain ⟨q, e, hv, hes, hq⟩ := hvotes w (hrun.antitone hshort hw) hwK
  have hview : ∀ y j ell e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ell e →
      e.msg.slot = u + 1 → Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F P ∧
        (tr.state y j).fg.IsViable P := by
    intro y j ell e hy hc hs
    obtain ⟨hlo, hhi⟩ := Compose.Growing.cast_time_at hrun hnc hy hc
    rw [hs] at hlo hhi
    have hv := (proposal_viable_after_votes hframe hrun hnc hsvc hf hnr
      hmargin hTb hz hdes hP hPs hy hc.1 (by linarith) (by linarith)).2
    rw [Compose.Growing.frame_of_projAC_at hrun hy hc.1, Node.frame_eq,
      Store.toFrame_viableHeads] at hv
    exact ⟨hv.2.1.mono (Compose.Growing.tree_held_at (hrun.time_nonneg j) hy
      fun _ hq => hrun.time_mono hq.le), hv.2.2⟩
  exact unanimous_next_votes_extend_core_at hrun hnc hsvc hcatch
    (proposal_accepted hrun hnc hz hP hPs).2.2.1 hPs hu0
    (fun y j e hy hv _ hs => hun y j e hy hv hs) hgu hK.facts.hP
    (hK.facts.committeeTAt hrun hnc) hK.facts.hsize (fun y k hy hk _ => hnr y k hy hk)
    ⟨w, q, e, hrun.antitone (hq.trans hshort) hw, hv, hes, hq⟩
    (fun x hx hxK => hvotes x (hrun.antitone hshort hx) hxK) (fun i => hfault _)
    (fun i _ hib => hK.cs2 (u + 1) (by linarith) (by linarith) _ (hrun.time_nonneg i) hib)
    (fun y j ell e hy hc hs _ => (hview y j ell e hy hc hs).1)
    (fun y j ell e hy hc hs _ _ => (hview y j ell e hy hc hs).2)

/-! ## Older locks at the receiver's next-slot vote branch

The supporting committee is honest at this read. Proposal acceptance is instead
charged to its historical sender, so that sender need not belong to the committee.
The receiver's branch need not emit a vote, so the receiver need not be a committee member.
-/

include hrun hnc hsvc hawake hcatch hnr hmargin hjoin hz hP hPs hun hK in
/-- Every member of the slot committee `K u` still honest at the next-slot read supports the
unanimous proposal in the merged view of the receiver's next-slot vote branch. -/
private theorem unanimous_next_cast_supporters
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} {R : AC.ACState sp.n}
    (hb : AC.VoteBranchAt tr.projAC y j ell R) (hjs : sp.slot (tr.time j) = u + 1)
    (ht : sp.ts u + 2 * sp.Δ ≤ tr.time j) (hjb : tr.time j ≤ b)
    (hPt : P ∈ ell.frame.tree) :
    ∀ x, x ∈ H (tr.time j) → x ∈ K.committee u →
      x ∈ AC.supporters ell.frame (AC.mergedVoteView sp R ell.frame (u + 1)) u P := by
  have hΔ := sp.toParams.hΔ
  have hgu : gbar g ≤ sp.ts u := by linarith
  have hshort : sp.ts u + sp.Δ ≤ tr.time j := by linarith
  obtain ⟨hta, hza, -, ha⟩ := proposal_accepted hrun hnc hz hP hPs
  have hS := hK.healthy_base_before_at hrun hnc hsvc hawake hcatch (hrun.time_nonneg j) hjb
  have hb' : AC.VoteBranchAt (tr.projAC.upTo (tr.time j)) y j ell R :=
    (voteBranchAt_upTo_iff hrun.time_mono).2 ⟨le_rfl, hb⟩
  have hPhi := Compose.Growing.frameIn_at hrun hnc hy hb.callAt
  obtain ⟨q, hqj, haq, hqt⟩ := accepted_relay_before_at hrun hsvc hnr hza ha
    (hta ▸ hgu) hy hb.callAt (by rw [hta]; linarith) ((hPhi.1.rooted.2 P hPt).mono hPhi.2)
  have hrst : ∀ k ≤ j, ACTrace.RestartAt (tr.projAC.upTo (tr.time j)) y k →
      tr.time k < sp.ts u := by
    intro k _ hk
    obtain ⟨hkt, hk⟩ := ACTrace.upTo_restartAt.mp hk
    linarith [hnr y k (hrun.antitone hkt hy) (Compose.projAC_restartAt.mp hk)]
  intro x hx hxK
  obtain ⟨i, ev, hv, hs, hit⟩ := honest_votes_of_joined_before_at
    (hK.healthy_base_before_at hrun hnc hsvc hawake hcatch
      (Compose.Growing.ts_add_delta_nonneg u) (hshort.trans hjb)) hgu hjoin x
    (hrun.antitone hshort hx) hxK
  have hxi := hrun.antitone (hit.trans hshort) hx
  have hval := (Compose.Growing.castAt_spec_at hrun hnc hxi hv.choose_spec).1
  have hheld : AC.HeldBefore R ev.msg (sp.ts u + 2 * sp.Δ) := by
    apply AC.heldBefore_readPoint_branch hS.run.localRun hy hb' (fun h => by
      have h' : ev.msg.slot = u + 1 := h.symm.trans hjs
      omega)
    simpa only [hs] using AC.honest_vote_early_pool_before hS hy hb'.callAt hgu ht le_rfl
      (fun k hkj t _ => Compose.ac_deadline_le_of_restarts
        (fun r hr hrs => (hrst r (hr.trans hkj) hrs).le) t)
      hrst hx (AC.upTo_voteAt.mpr ⟨hit.trans hshort, hv⟩) hs (j + 1) (Or.inr rfl)
  have hsupp := AC.carried_supporter_branch hS.run hy hb' hjs hPt hs
    ⟨hheld.1, lt_trans hheld.2
      (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (by linarith)))⟩
    ⟨P, Compose.Growing.frame_upTo_at hrun hnc hy hb.callAt hPt, (hun x i ev hxi hv hs).symm,
      hPs.le, .refl, Or.inr ⟨q, ACTrace.upTo_acceptAt.mpr ⟨hrun.time_mono hqj, haq⟩, by
        change tr.time q < _; rw [hta] at hqt; linarith⟩⟩
    (AC.honest_not_equivocator_branch hS.run hy hb' (hval ▸ hx))
  rwa [hval] at hsupp

include hframe hrun hnc hsvc hawake hf hcatch hnr hmargin hjoin hTb hz hdes hP hPs hun hK in
/-- The receiver's next-slot vote branch clears every older incompatible lock before the update,
including labels surviving an intervening update. The honest members of `K u` support the
proposal at the branch's unlock and are more than half of `K u`. The receiver need not vote in
either slot. -/
private theorem older_locks_compatible_at_update
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y k u ell) :
    ∀ l ∈ (tr.projAC.state y k).locks, l.slot < u →
      ∀ L ∈ tr.HonestBlocksAt H, L.root = l.block →
        Compatible (tr.HonestBlocksAt H) L P := by
  have hΔ := sp.toParams.hΔ
  have hts := AC.ts_succ (sp := sp) u
  have hgu : gbar g ≤ sp.ts u := by linarith
  have hkt : tr.time k = sp.ts u + 6 * sp.Δ := hu.2.2.1
  have hslot : sp.slot (sp.ts (u + 1 : Nat) + sp.Δ) = u + 1 :=
    AC.slot_of_mem sp (u + 1) (by linarith) (by rw [AC.ts_succ (u + 1)]; linarith)
  have hjn : ∀ x, x ∈ H (sp.ts (u + 1 : Nat) + sp.Δ) →
      AC.JoinedAt tr.projAC x (sp.ts (u + 1 : Nat) + sp.Δ) := by
    intro x hx r hrs hrt
    change tr.time r ≤ sp.ts ((sp.slot (sp.ts (u + 1 : Nat) + sp.Δ) : Int) - 1)
    rw [hslot, show ((u + 1 : Nat) : Int) - 1 = u by omega]
    exact (hnr x r (hrun.antitone hrt hx) (Compose.projAC_restartAt.mp hrs)).trans hgu
  obtain ⟨j, ellj, R, hb, hjs, hjt⟩ := honest_vote_branches_of_joined_before_at
    (hK.healthy_base_before_at hrun hnc hsvc hawake hcatch
      (Compose.Growing.ts_add_delta_nonneg _) (by linarith)) (by linarith) hjn y
    (hrun.antitone (by linarith) hy)
  have hjk : j < k := hrun.time_mono.reflect_lt (by linarith)
  have hjlo : sp.ts (u + 1 : Nat) ≤ tr.time j :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg j) _).2 (by rw [hjs])
  have hyj := hrun.antitone (hrun.time_mono hjk.le) hy
  have hPt := Frame.viableTree_subset (proposal_viable_after_votes hframe hrun hnc hsvc hf hnr
    hmargin hTb hz hdes hP hPs hyj hb.callAt (by linarith) (by linarith)).1
  have hsupp := unanimous_next_cast_supporters hrun hnc hsvc hawake hcatch hnr hmargin hjoin
    hz hP hPs hun hK hyj hb hjs (by linarith) (by linarith) hPt
  refine older_locks_compatible_after_unlock_at hrun hnc hy hb hjs hjk hPt
    (S := K.committee u ∩ H (tr.time j)) (fun x hx => Or.inr (hsupp x hx.2 hx.1).2) ?_
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (K.committee u) (H (tr.time j))
    (Set.toFinite _)
  have hcs := hK.cs2 u hgu (by linarith) (tr.time j) (hrun.time_nonneg j) (by linarith)
  rw [hK.facts.hsize u, Set.sdiff_eq] at hsplit
  omega

/-! ## Compatibility of all lock labels at the warm update -/

include hframe hrun hnc hsvc hawake hf hcatch hnr hmargin hjoin hTb hz hdes hP hPs hun hK in
/-- No lock vetoes the unanimous proposal at the update. Old labels use the receiver's unlock; new
fast labels use an honest vote at the counting cut, and slow labels use the raw unanimous
confirmation. -/
theorem unanimous_update_no_veto_primed_at'
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y k u ell) :
    ¬ AC.conflictsWithLock sp (tr.projAC.state y k).locks ell.frame (tr.time k) P := by
  have hselect {r lr} (hr : y ∈ H (tr.time r)) (hup : AC.UpdateAt tr.projAC y r u lr) :=
    unanimous_update_selection_primed_at' hframe hrun hnc hsvc hawake hf hcatch hnr hmargin
      hjoin hTb hz hdes hP hPs hun hK hr hup
  have hPt := Frame.viableTree_subset (hselect hy hu).1
  have hold := older_locks_compatible_at_update hframe hrun hnc hsvc hawake hf hcatch hnr hmargin
    hjoin hTb hz hdes hP hPs hun hK hy hu
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have hkt : tr.time k = sp.ts u + 6 * sp.Δ := hu.2.2.1
  have hts := AC.ts_succ (sp := sp) u
  have hΔ := sp.toParams.hΔ
  apply Healing.Growing.no_veto_of_lock_roots_compatible_at hrun hnc hy hu.1 hPt
  rw [← Compose.Growing.projAC_upTo_state hrun le_rfl] at hold ⊢
  refine AC.lock_roots_compatible_at_update (hac.upTo (hrun.time_nonneg k)) hac.localRun.coherent
    subset_rfl hy ((AC.upTo_updateAt hrun.time_mono).mpr ⟨le_rfl, hu⟩)
    ((Compose.Growing.frameIn_at hrun hnc hy hu.1).2 hPt) K
    (AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hK.facts.hP _) ?_ ?_ ?_ ?_ hold
  · intro s hsu hsu'
    have hus := (AC.ts_le_iff sp).2 (show (u : Int) ≤ s by omega)
    have := (AC.ts_le_iff sp).2 (show (s : Int) ≤ (u + 1 : Nat) by omega)
    exact hK.cs2 s (by linarith) (by linarith) _ (hrun.time_nonneg k) (by linarith)
  · intro r _ lr hup
    obtain ⟨hrk, hup⟩ := (AC.upTo_updateAt hrun.time_mono).mp hup
    rw [Compose.Growing.projAC_upTo_state hrun hrk]
    exact (hselect (hrun.antitone hrk hy) hup).2.1
  · intro x hx j e he hes
    obtain ⟨ht, he⟩ := AC.upTo_voteAt.mp he
    exact hun x j e (hrun.antitone ht hx) he hes
  · intro x hx j e he hes
    obtain ⟨ht, he⟩ := AC.upTo_voteAt.mp he
    exact unanimous_next_votes_primed_at' hframe hrun hnc hsvc hawake hf hcatch hnr hmargin hjoin
      hTb hz hdes hP hPs hun hK x j e (hrun.antitone ht hx) he (ht.trans (by linarith)) hes

include hframe hrun hnc hsvc hawake hf hcatch hnr hmargin hjoin hTb hz hdes hP hPs hun hK in
/-- An awake honest update installs the fresh unanimous lock over the primed window. -/
theorem fresh_fast_lock_update_at
    {y : Fin sp.n} (hy : y ∈ H (sp.ts (u + 1 : Nat) + 2 * sp.Δ)) :
    ∃ k ell, AC.UpdateAt tr.projAC y k u ell ∧
      AC.getConfirmation sp (tr.projAC.state y k) ell.frame u = some P ∧
      ¬ AC.conflictsWithLock sp (tr.projAC.state y k).locks ell.frame (tr.time k) P ∧
      AC.fastSelect sp (tr.projAC.state y k) ell.frame u P = some P ∧
      ell.frame.viableAncestor P = P ∧
      P ∈ ell.frame.viableTree ell.frame.tree ∧
      ∃ e, u + 2 ≤ e ∧ (⟨P.root, u, true, e⟩ : AC.Lock) ∈ (tr.projAC.post k).locks ∧
        (⟨P.root, u, true, e⟩ : AC.Lock) ∈ (tr.projAC.state y (k + 1)).locks := by
  obtain ⟨k, ell, hu⟩ := Healing.Growing.update_call_of_awake_at hrun hnc hawake hnr hmargin hTb hy
  have hkt : tr.time k = sp.ts u + 6 * sp.Δ := hu.2.2.1
  have hyk : y ∈ H (tr.time k) := hrun.antitone (by linarith [AC.ts_succ (sp := sp) u]) hy
  obtain ⟨hvi, hconf, hfast, hva⟩ := unanimous_update_selection_primed_at' hframe hrun hnc hsvc
    hawake hf hcatch hnr hmargin hjoin hTb hz hdes hP hPs hun hK hyk hu
  have hnv := unanimous_update_no_veto_primed_at' hframe hrun hnc hsvc hawake hf hcatch hnr
    hmargin hjoin hTb hz hdes hP hPs hun hK hyk hu
  obtain ⟨e, he, hlock⟩ := Healing.Growing.fresh_fast_lock_of_selection_at hrun hnc hyk hu hvi.1
    hconf hnv hfast hva
  refine ⟨k, ell, hu, hconf, hnv, hfast, hva, hvi, e, he, hlock, ?_⟩
  simpa only [Trace.state_succ_of_call tr.projAC hu.1] using hlock

end Consensus.Goldilocks.Healing.Growing.Shadow

end
