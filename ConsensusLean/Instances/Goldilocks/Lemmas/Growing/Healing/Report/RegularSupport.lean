module
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.CertsAgree
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Views
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
public import ConsensusLean.Instances.Goldilocks.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Model
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingEdges
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameKey
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.PreAdvance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.CallLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Steps
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.EarlyWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.LockLocal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting

public section

/-! # Classification and historical supporters of regular writes -/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
variable {hold : Time}

/-- A result has an earlier counted vote signed while its validator was honest, at the slot
committees `K` of a run from `K`'s committee start. The writer pool and participation bound
are read only at the update cut, where the honest members of the slot committee vote. -/
theorem result_honest_supporter_before_at
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g b : Time} (hsvc : ACResetService tr H g)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    {s : Nat} (hm : gbar g + 4 * sp.Δ ≤ sp.ts s)
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hres : AC.ResultAt tr.projAC x c s C CV) (hcb : tr.time c ≤ b)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ∃ z q, z ∈ H (tr.time q) ∧ q < c ∧ ∃ e, AC.VoteAt tr.projAC z q e ∧ e.msg ∈ CV ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
  have hΔ := sp.toParams.hΔ
  have hd := hrun.time_nonneg c
  have hm' := hrun.time_mono
  have hS := hK.healthy_base_before_at hrun hnc hsvc hawake hcatch hd hcb
  obtain ⟨ell, hu, hconf, hCV⟩ := (AC.upTo_resultAt hm').mpr ⟨le_rfl, hres⟩
  have ht : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := Nat.exists_eq_succ_of_ne_zero fun hs => by
    simp only [ACParams.ts, hs, Nat.cast_zero, mul_zero] at hm
    linarith [AC.gbar_nonneg g]
  have hts := AC.ts_succ (sp := sp) m
  have hsb : sp.ts (m + 1 : Nat) + sp.Δ ≤ tr.time c := by linarith
  have hsl : sp.slot (sp.ts (m + 1 : Nat) + sp.Δ) = m + 1 :=
    AC.slot_of_mem sp (m + 1) (by linarith) (by rw [AC.ts_succ (m + 1)]; linarith)
  -- every honest member of the slot's committee is a voter of the update's pool
  have hready : ∀ y ∈ H (tr.time c),
      (tr.upTo (tr.time c)).awake y (sp.ts (m + 1 : Nat) + sp.Δ) ∧
      (tr.upTo (tr.time c)).JoinedAt y (sp.ts (m + 1 : Nat) + sp.Δ) := by
    refine fun y hy => ⟨(Trace.upTo_awake _ _ _).mpr
      ⟨hawake y _ (hrun.antitone hsb hy) (by linarith) (hsb.trans hcb), hsb⟩,
      Compose.Growing.joinedAt_upTo fun k hk hkt => ?_⟩
    change 0 < sp.slot (sp.ts (m + 1 : Nat) + sp.Δ) ∧
      tr.time k ≤ sp.toParams.slotTime (sp.slot (sp.ts (m + 1 : Nat) + sp.Δ) - 1)
    rw [hsl, sp.slotTime_eq]
    exact ⟨m.succ_pos, (hnr y k (hrun.antitone (hkt.trans hsb) hy) hk).trans
      (show gbar g ≤ sp.ts m by linarith)⟩
  have hpre := hrun.upTo hd
  have hparts := Compose.honest_participants_window_before hpre (hnc.upTo _) (K := K)
    (by rw [RunTrace.upTo_projAC]; exact AC.serviceWindowBefore_of_sync hS.sync)
    (by linarith) hx (by rwa [RunTrace.upTo_projAC]) le_rfl hready
    (fun y hy hyK i => by
      rw [← Compose.projAC_state hpre.toLocalRun hy i]
      exact (AC.trace_mayVote_iff (Compose.goldilocks_ac_projection_from hpre
        (hnc.upTo _)).localRun hy i _).2 hyK)
    (by rw [RunTrace.upTo_projAC]; exact hS.hP.1 x hx c _)
    (by
      rw [hK.facts.hsize]
      exact hK.cs2 _ (by linarith) (by linarith) _ hd hcb)
  rw [RunTrace.upTo_projAC] at hparts
  obtain ⟨z, hz, q, hqc, e, he, hmem, hes, hext⟩ :=
    AC.result_honest_supporter_of_participants sp
      ((Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo hd) hx ⟨ell, hu, hconf, hCV⟩
      (B := C) .refl hparts.le
  obtain ⟨hqt, he⟩ := AC.upTo_voteAt.mp he
  exact ⟨z, q, hrun.antitone hqt hz, hqc, e, he, hmem, hes, hext⟩

/-- **CS at a slot committee from the service**: at a healthy observation `t ≤ b` whose previous
slot starts from `ḡ`, the faulty members of a slot committee from `ḡ` by `b` are fewer than its
members honest, awake and joined at `t`. Every validator honest at `t` is awake and joined then,
and the committee half bound leaves more than half of the committee honest at `t`. -/
theorem faultBoundK_of_service_at {K : AC.CommitteeDict sp.n} {g b : Time}
    (hK : CommitteeHalfUpTo tr H K g b) {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hnr : NoRestartAfter tr H (gbar g)) {s : Nat} (hgs : gbar g ≤ sp.ts s) (hsb : sp.ts s ≤ b)
    {t : Time} (ht0 : 0 ≤ t) (hprev : gbar g ≤ sp.ts ((sp.slot t : Int) - 1)) (htb : t ≤ b) :
    AC.FaultBoundK K s tr.projAC (H t) t := by
  have hts : sp.ts ((sp.slot t : Int) - 1) ≤ t :=
    (AC.ts_le_iff_le_slot sp ht0 _).mpr (by omega)
  have hsub : K.committee s ∩ H t ⊆ K.committee s ∩
      {y | y ∈ H t ∧ tr.projAC.awake y t ∧ AC.JoinedAt tr.projAC y t} :=
    fun y ⟨hyK, hy⟩ => ⟨hyK, hy, hawake y t hy (hprev.trans hts) htb, fun k hk hkt =>
      (hnr y k (hrun.antitone hkt hy) (Compose.projAC_restartAt.mp hk)).trans hprev⟩
  have hf := hK.cs2 s hgs hsb t ht0 htb
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (K.committee s) (H t) (Set.toFinite _)
  rw [hK.facts.hsize s, Set.sdiff_eq] at hsplit
  exact lt_of_lt_of_le (by omega) (Set.ncard_le_ncard hsub)

end Consensus.Goldilocks.Healing.Growing.KernelProof

namespace Consensus.Goldilocks.Healing.PU

open AC (Blk Frm)

open AC (ACParams Payload gbar)
open _root_.Consensus.Goldilocks.Growing
open _root_.Consensus.Goldilocks.Healing.Growing

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {hold : Time}

/-! ## P-U window persistence

A viable head of an earlier frame of the voter stays a viable head through a P-U window (fixed
maximum height and top status), and is in the voter's frozen tree when the earlier call is before
the freeze. So an earlier call supplies a frozen viable descendant of the current `F` root, and
the write of an old live lock supplies one of the lock's block. -/

section Persistence

variable {ini : Fin sp.n → (goldilocksNode sp).State} {lo hi g b : Time} {s₀ M : Nat}
  {isTop : Prop} {J : AC.Blk sp.n (List (FG.Att sp.n))}
  (hframe : Generic.FrameWindow tr H lo hi M isTop J)
  (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
  (hf : CertsAgree tr H b) (hnr : Healing.Growing.NoRestartAfter tr H (gbar g))
  {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) (hihi : tr.time i ≤ hi)
  (hib : tr.time i ≤ b) {ell : ACLabel (goldilocksNode sp)}

include hrun hnc hf hy hib in
/-- A P-U viable held block is above finality. In the predecessor-height top case use
`F ⪯ J ⪯ Q`; all other cases are strictly above `hj`, where the certificates place finality. -/
private theorem finalized_below_viable {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hQ : Q ∈ (tr.state y i).fg.tree) (hv : (tr.state y i).fg.IsViable Q) :
    (tr.state y i).fg.Anc (tr.state y i).fg.F Q := by
  have hd := hrun.time_nonneg i
  have hle : ∀ q < i, tr.time q ≤ tr.time i := fun _ hq => hrun.time_mono hq.le
  have hR := Compose.Growing.reachable_at hrun hd hy hle
  have hj := ProtocolBlocks.hj_lt_hmax_of_reachable hR
  have hfin := hf.F_storeAnc_of_hj_lt hrun.toLocalRun
    (Compose.Growing.honest_blocks_coherent hrun hnc) hd hib hle hy hd hib hle hy hQ
  rcases (Store.isViable_iff _ Q).mp hv with hh | ⟨hh, hgap | hJ⟩
  · exact hfin (by omega)
  · exact hfin (by omega)
  · exact (Store.cache_invariants _ _ _ _ hR).2.2.1.trans hJ

include hframe hrun hnc hf hy hihi hib in
/-- A viable head of an earlier frame of a node remains a viable head at later calls in the P-U
window: its height is fixed, and so are the maximum height, the top status and, in a top window,
the justified block. -/
private theorem viableHead_persists {a : Nat} (hai : a ≤ i) (halo : lo ≤ tr.time a)
    {ell₀ : ACLabel (goldilocksNode sp)} (ha : tr.projAC.CallAt y a ell₀)
    (hc : tr.projAC.CallAt y i ell) {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hv : Q ∈ ell₀.frame.viableHeads) : Q ∈ ell.frame.viableHeads := by
  have hat := hrun.time_mono hai
  have hya := hrun.antitone hat hy
  have hd := hrun.time_nonneg i
  have hle (k : Nat) : ∀ q < k, tr.time q ≤ tr.time k := fun _ hq => hrun.time_mono hq.le
  rw [Compose.Growing.frame_of_projAC_at hrun hya ha, Node.frame_eq,
    Store.toFrame_viableHeads] at hv
  rw [Compose.Growing.frame_of_projAC_at hrun hy hc, Node.frame_eq, Store.toFrame_viableHeads]
  obtain ⟨hQa, -, hva⟩ := hv
  have hsub := Compose.Growing.tree_mono_at hrun hd hy (hle i) hai
  have hR := Compose.Growing.reachable_at hrun hd hy (hle i)
  have hj := ProtocolBlocks.hj_lt_hmax_of_reachable hR
  have hM := hframe.M_eq y i hy (halo.trans hat) hihi
  have htop := hframe.top_iff y i hy (halo.trans hat) hihi
  obtain ⟨hge, hJ⟩ := (tr.state y a).fg.viable_witness (hframe.M_eq y a hya halo (hat.trans hihi))
    (hframe.top_iff y a hya halo (hat.trans hihi)) (hframe.root_eq y a hya halo (hat.trans hihi))
    hva
  rw [ProtocolBlocks.σ_eq_of_mem
    (Compose.Growing.reachable_at hrun (hrun.time_nonneg a) hya (hle a))
    hR (Compose.Growing.honest_blocks_coherent hrun hnc).1
    (Compose.Growing.tree_held_at (hrun.time_nonneg a) hya (hle a))
    (Compose.Growing.tree_held_at hd hy (hle i)) hQa (hsub hQa)] at hge hJ
  have hvi : (tr.state y i).fg.IsViable Q := by
    rw [Store.isViable_iff]
    by_cases hlt : M ≤ ((tr.state y i).fg.σ Q.root).h
    · exact Or.inl (hM ▸ hlt)
    refine Or.inr ⟨by omega, ?_⟩
    by_cases ht : isTop
    · rw [hframe.root_eq y i hy (halo.trans hat) hihi ht]
      exact Or.inr ((hJ ht (by omega)).mono hsub)
    · exact Or.inl (by have := mt htop.1 ht; omega)
  exact ⟨hsub hQa, finalized_below_viable hrun hnc hf hy hib (hsub hQa) hvi, hvi⟩

variable {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e)
  (hgf : gbar g < AC.freeze sp e.msg.slot)

include hframe hrun hnc hf hnr hy hihi hib hc hgf in
/-- A viable head of an earlier frame before the freeze is a viable head of the frozen tree. -/
private theorem frozen_of_earlier_viable {a : Nat} (hai : a ≤ i) (halo : lo ≤ tr.time a)
    (hat : tr.time a < AC.freeze sp e.msg.slot)
    {ell₀ : ACLabel (goldilocksNode sp)} (ha : tr.projAC.CallAt y a ell₀)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hv : Q ∈ ell₀.frame.viableHeads) :
    Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot ∧ Q ∈ ell.frame.viableHeads := by
  have hm := hrun.time_mono
  have hvi := viableHead_persists hframe hrun hnc hf hy hihi hib hai halo ha hc.1 hv
  have hQt := (Compose.Growing.frameIn_at hrun hnc hy hc.1).1.viableHeads_subset hvi
  refine ⟨⟨hQt, Or.inl ?_⟩, hvi⟩
  exact AC.readPoint_blockStamp_lt_of_earlier_frame
    (Compose.Growing.acRun_upTo hrun hnc (hrun.time_nonneg i)).localRun hrun.vstart hy
    ((Trace.upTo_callAt _).mpr ⟨hm hai, ha⟩) (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)
    ((Compose.Growing.frameIn_at hrun hnc (hrun.antitone (hm hai) hy) ha).1.viableHeads_subset hv)
    hQt hat fun r hri hrs => (hnr y r (hrun.antitone (hm hri) hy)
      (Compose.projAC_restartAt.mp (ACTrace.upTo_restartAt.mp hrs).2)).trans_lt hgf

include hrun hnc hf hnr hy hihi hib hc hgf in
/-- A live old read-point lock not below finality has a frozen viable descendant: its write was
in the window and before the freeze, below a viable head of the writing frame. -/
private theorem live_old_lock_witness
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) hi M isTop J)
    (hwarm : s₀ + sp.k ≤ e.msg.slot) {l : AC.Lock}
    (hl : l ∈ AC.liveLocks sp e.readPoint.locks ell.frame (tr.time i))
    (hold : l.slot < e.msg.slot)
    {L : AC.Blk sp.n (List (FG.Att sp.n))} (hL : L ∈ ell.frame.tree)
    (hLr : L.root = l.block) (hstrict : ¬ Anc (tr.HonestBlocksAt H) L ell.frame.F) :
    ∃ Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
      Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc L Q := by
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have hU := hac.localRun.coherent
  have hr := (hac.upTo (hrun.time_nonneg i)).localRun
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  obtain ⟨hPhi, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc.1
  have hs := (Compose.Growing.castAt_spec_at hrun hnc hy hc).2.1
  -- `L` is below the stored lock `l₁`, at `C`
  obtain ⟨l₀, hl₀, B, hB, hBr, hlive, heq⟩ := hl
  have hrecent : sp.slot (tr.time i) ≤ l₀.slot + sp.k :=
    hlive.trans ((AC.castAt_readPoint_locksWF hr hrun.vstart hy hc').cap hl₀)
  have hsl : l.slot = l₀.slot := by simpa only using congrArg AC.Lock.slot heq
  obtain ⟨l₁, hl₁, hs₁, C, hC, hCr, B', hB', hB'r, hBC⟩ :=
    AC.readPoint_locks_below_stored hr hy hc' (show 0 < sp.slot (tr.time i) by omega) l₀ hl₀
      (show l₀.slot ≠ sp.slot (tr.time i) by omega)
  obtain rfl : B' = B := hPhi.coherent.1 hB' hB (hB'r.trans hBr.symm)
  obtain ⟨hVt, hVB⟩ := AC.viableAncestor_anc hPhi hB
  obtain rfl : L = ell.frame.viableAncestor B' :=
    hPhi.coherent.1 hL hVt (hLr.trans (congrArg AC.Lock.block heq))
  -- the write of `l₁` is in the window, before the freeze
  obtain ⟨a, hai, ell₀, D, A, ha, -, -, ho, ⟨C', hC', hC'r, hCA⟩, hcase⟩ :=
    AC.lock_write_witness hr hrun.vstart hy hl₁
  obtain rfl : C' = C := hU.1 hC' (hsub hC) (hC'r.trans hCr.symm)
  obtain ⟨hat, ha⟩ := (Trace.upTo_callAt _).mp ha
  have htime : sp.ts s₀ ≤ tr.time a ∧ tr.time a < AC.freeze sp e.msg.slot := by
    have hΔ := sp.toParams.hΔ
    have hts₀ := (AC.ts_le_iff sp).mpr (show (s₀ : Int) ≤ l₁.slot by omega)
    have hts := (AC.ts_le_iff sp).mpr (show (l₁.slot : Int) ≤ (e.msg.slot : Int) - 1 by omega)
    simp only [AC.freeze]
    rcases ho with ⟨CV, ho⟩ | ⟨ell', hu⟩
    · obtain ⟨h₁, h₂⟩ := Compose.Growing.optimistic_time_at hrun
        ((AC.upTo_optimisticLockAt hrun.time_mono).mp ho).2
      exact ⟨hts₀.trans h₁, by linarith⟩
    · have ht : tr.time a = sp.ts l₁.slot + 6 * sp.Δ := hu.2.2.1
      have hgap := Compose.ts_add_two_le
        ((ht.symm.trans_le hat).trans (Compose.Growing.cast_time_at hrun hnc hy hc).2)
      have hnext := (AC.ts_le_iff sp).mpr
        (show ((l₁.slot + 1 : Nat) : Int) ≤ (e.msg.slot : Int) - 1 by omega)
      rw [AC.ts_succ] at hnext
      constructor <;> linarith
  rcases hcase with hbelow | ⟨Q, -, hvQ, hAQ⟩
  · exact absurd (KernelProof.unlocked_image_below_write_root_at hrun hnc hy hai.le ha hc.1
      (hVB.trans hBC) hCA hbelow) hstrict
  · obtain ⟨hQt, hvi⟩ := frozen_of_earlier_viable hframe hrun hnc hf hnr hy hihi hib hc hgf hai.le
      htime.1 htime.2 ha hvQ
    refine ⟨Q, hQt, hvi, (hVB.trans hBC).trans ?_⟩
    exact ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hsub hC (hCA.trans (hAQ.mono
      (Compose.Growing.frameIn_at hrun hnc (hrun.antitone hat hy) ha).2)) hQt.1

end Persistence

/-- **The head of a warm vote** is a viable head of its vote domain, or the anchor at a lock of the
vote's own slot, which an optimistic lock of the voter, written in that slot, extends. -/
theorem vote_head_classification_of_service_at {s₀ M : Nat} {hi : Time}
    {isTop : Prop} {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) hi M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Growing.GoldilocksRun proposer dg H tr (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g b : Time}
    (hsvc : Healing.Growing.ACResetService tr H g)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : CertsAgree tr H b)
    (hcatch : Healing.Growing.CatchRun tr H g (2 * sp.Δ))
    (hnr : Healing.Growing.NoRestartAfter tr H (gbar g))
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hihi : tr.time i ≤ hi) (hib : tr.time i ≤ b)
    (hwarm : s₀ + sp.k ≤ e.msg.slot) (hpos : 0 < e.msg.slot)
    (hs₀ : s₀ ≤ e.msg.slot - 1)
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts ((e.msg.slot - 1 : Nat) : Int))
    (hgf : gbar g < AC.freeze sp e.msg.slot) (hK : CommitteeHalfUpTo tr H K g b) :
    ∃ Hd ∈ ell.frame.tree, Hd.root = e.msg.head ∧
      ((Hd ∈ AC.voteDomain sp e.readPoint ell.frame e.msg.slot ∧ Hd ∈ ell.frame.viableHeads) ∨
      (Hd = AC.getAnchor sp e.readPoint ell.frame (tr.time i) ∧
        ∃ l ∈ e.readPoint.locks, l.slot = e.msg.slot ∧
        ∃ a ≤ i, ∃ D CV, y ∈ H (tr.time a) ∧
          AC.OptimisticLockAt tr.projAC y a e.msg.slot D CV ∧
          sp.ts e.msg.slot ≤ tr.time a ∧ tr.time a < sp.ts e.msg.slot + 2 * sp.Δ ∧
          3 * sp.committeeSize ≤ 4 * (AC.voters CV).ncard ∧ ell.frame.Anc Hd D)) := by
  have hΔ := sp.toParams.hΔ
  have hd := hrun.time_nonneg i
  have hS := hK.healthy_base_before_at hrun hnc hsvc hawake hcatch hd hib
  have hac := (Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo hd
  have hr := hac.localRun
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  obtain ⟨hPhi, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc.1
  have hti := (Compose.Growing.cast_time_at hrun hnc hy hc).1
  -- the voter has a call in the preceding slot, before the freeze
  have hcast : ((e.msg.slot - 1 : Nat) : Int) = (e.msg.slot : Int) - 1 := by omega
  have hsub₁ := AC.ts_sub_one sp e.msg.slot
  have hts₀ := (AC.ts_le_iff sp).mpr (show (s₀ : Int) ≤ (e.msg.slot : Int) - 1 by omega)
  rw [hcast] at hm
  obtain ⟨a, ell₀, ha, -, ht⟩ := hS.driven.tick y hy (sp.ts ((e.msg.slot : Int) - 1) + sp.Δ)
    (by linarith [AC.gbar_nonneg g])
    ⟨4 * ((e.msg.slot : Int) - 1) + 1, by simp only [ACParams.ts]; ring⟩
    (hS.awake y hy _ (by linarith) (by linarith))
  change tr.time a = _ at ht
  have hai : a < i := hrun.time_mono.reflect_lt (by linarith)
  replace ha := ((Trace.upTo_callAt _).mp ha).2
  obtain ⟨Q₀, -, hvQ₀, -⟩ := full_frame_viable_witness_at hrun hnc
    (hrun.antitone (hrun.time_mono hai.le) hy) hf ((hrun.time_mono hai.le).trans hib)
  rw [← Compose.Growing.frame_of_projAC_at hrun (hrun.antitone (hrun.time_mono hai.le) hy) ha]
    at hvQ₀
  obtain ⟨hQ₀, hvi₀⟩ := frozen_of_earlier_viable hframe hrun hnc hf hnr hy hihi hib hc hgf hai.le
    (by linarith) (by simp only [AC.freeze]; linarith) ha hvQ₀
  -- the walk ends at a viable head, or stays at the anchor
  let A := AC.getAnchor sp e.readPoint ell.frame (tr.time i)
  obtain ⟨hAt, hanc⟩ := AC.anc_getAnchor hPhi
    (AC.castAt_liveLockBlocks_chain hr hrun.vstart hy hc' _)
  have hroot := hanc _ (Or.inr rfl)
  have hwalk := AC.getHead_viable_dichotomy hPhi (fun _ h => AC.voteDomain_subset_tree h)
    (AC.voteDomain_anc hr hrun.vstart hy hc') e.readPoint (tr.time i)
    (AC.mergedVoteView sp e.readPoint ell.frame e.msg.slot) ((e.msg.slot : Int) - 1) hAt hroot
  refine ⟨_, AC.getHead_mem hPhi (fun _ h => AC.voteDomain_subset_tree h.1) _ _ _ _,
    (Compose.Growing.castAt_spec_at hrun hnc hy hc).2.2.2.symm, ?_⟩
  by_cases hdesc : ∃ Q ∈ AC.voteDomain sp e.readPoint ell.frame e.msg.slot,
      Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc A Q
  · exact Or.inl (hwalk.1 hdesc)
  have hnone : ¬ ∃ Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
      Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc A Q := fun ⟨Q, hQ, h⟩ =>
    hdesc ⟨Q, AC.voterBlockTree_subset_voteDomain hQ, h⟩
  refine Or.inr ⟨hwalk.2 hdesc, ?_⟩
  rw [hwalk.2 hdesc]
  have hne : A ≠ ell.frame.F := fun heq =>
    hnone ⟨Q₀, hQ₀, hvi₀, heq ▸ hPhi.rooted.2 Q₀ hQ₀.1⟩
  obtain ⟨-, l, hl, hlr⟩ : A ∈ AC.liveLockBlocks sp e.readPoint.locks ell.frame (tr.time i) :=
    (AC.getAnchor_mem_union e.readPoint (tr.time i)).resolve_right hne
  -- so the anchor is the live image of a lock of the vote's slot
  have hcur : ¬ l.slot < e.msg.slot := fun hold => hnone <|
    live_old_lock_witness hrun hnc hf hnr hy hihi hib hc hgf hframe hwarm hl hold hAt hlr.symm
      fun h => hne (Anc.antisymm hr.coherent h (hroot.mono hsub))
  obtain ⟨l₀, hl₀, B, hB, hBr, -, hleq⟩ := hl
  have hsl : l.slot = l₀.slot := by simpa only using congrArg AC.Lock.slot hleq
  obtain ⟨hs, c, hci, D, CV, ho, hlo, L, hL, hLr, hBD⟩ :=
    AC.current_lock_write_readPoint hr hrun.vstart hy hc' hl₀ (by omega)
  obtain rfl : B = L := hr.coherent.1 (hsub hB) hL (hBr.trans hLr.symm)
  obtain ⟨hVt, hVB⟩ := AC.viableAncestor_anc hPhi hB
  have hAB : A = ell.frame.viableAncestor B :=
    hPhi.coherent.1 hAt hVt (hlr.symm.trans (congrArg AC.Lock.block hleq))
  obtain ⟨-, hcount, ellw, Aw, hp, hDw, -⟩ := AC.optimisticLockAt_spec hac hy ho K
    fun σ v hv => hS.hP.1 y hy _ σ v hv
  obtain ⟨hct, ho⟩ := (AC.upTo_optimisticLockAt hrun.time_mono).mp ho
  have hyc := hrun.antitone hct hy
  have hle : ∀ q < i, tr.time q ≤ tr.time i := fun _ hq => hrun.time_mono hq.le
  have hD : D ∈ ell.frame.tree := by
    have hFD := ((hPhi.rooted.2 B hB).mono hsub).trans hBD
    rw [Compose.Growing.frame_of_projAC_at hrun hyc ((Trace.upTo_callAt _).mp hp.1).2,
      Node.frame_eq, Store.toFrame_tree] at hDw
    rw [Compose.Growing.frame_of_projAC_at hrun hy hc.1, Node.frame_eq] at hFD ⊢
    exact Compose.Growing.frame_mem_of_tree_at hrun hnc hd hy hle
      (Compose.Growing.tree_mono_at hrun hd hy hle hci hDw.1) hFD
  refine ⟨l₀, hl₀, hs, c, hci, D, CV, hyc, ho, hlo,
    (Compose.Growing.optimistic_time_at hrun ho).2, hcount, ?_⟩
  change ell.frame.Anc A D
  rw [hAB]
  exact hVB.trans (ProtocolBlocks.Frame.anc_tree_of_anc_U hr.coherent hPhi hsub hB hBD hD)

end Consensus.Goldilocks.Healing.PU

end
