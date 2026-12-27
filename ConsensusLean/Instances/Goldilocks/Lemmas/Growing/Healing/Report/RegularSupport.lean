module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.CertsAgree
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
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
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Historical supporters of regular writes -/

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

end
