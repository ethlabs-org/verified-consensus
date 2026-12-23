module
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationInitialize
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionProof
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalPasses
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.ReadPoint
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.CutTips
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.AncestorCandidate
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.FinalizedSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.StoredSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.ReportCover
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.OperationalUnanimous
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.Effective
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Seed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Ancestry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.OperationalReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LockKeepInterval
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LocksWF
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Record
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.HeadLock
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.UpdateSlot
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The read after an operational update, under growing faults

`operational_update_read_after_at`: the fresh fast lock and the effective record of an
actual honest update of the post-drain operational proposal `P` of slot `u` put `P` under the
confirmed read of the updater at the end of the update time `t_u + 6Δ`. The proposer is honest
through `t_u + Δ`, the updater and reader is honest at the read time (so at its update cut, of the
same time), and ancestry is in the blocks held while honest. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- **The read after an actual update** of the operational proposal `P` of slot `u`, by a
node honest at the end of the update time, at the first cut after it. -/
theorem operational_update_read_after_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {p : Fin sp.n} {k u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hhold : p ∈ H (sp.ts u + sp.Δ)) (hdesignated : p = proposer u)
    (hactual : tr.ProposesAt p k P) (hPs : P.slot = u)
    (hR : drainTime sp a ≤ sp.ts u) (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u)
    (hTb : sp.ts u + 6 * sp.Δ ≤ b) {y : Fin sp.n} (hy : y ∈ H (sp.ts u + 6 * sp.Δ))
    {j : Nat} {ell : ACLabel (goldilocksNode sp)} (hup : AC.UpdateAt tr.projAC y j u ell)
    (hlock : ∃ e, u + 2 ≤ e ∧ (⟨P.root, u, true, e⟩ : AC.Lock) ∈ (tr.projAC.post j).locks)
    {J : Nat} (hJ : Regimes.CutAfter tr J (sp.ts u + 6 * sp.Δ)) :
    Anc (tr.HonestBlocksAt H) P (Regimes.readAfter tr y J (sp.ts u + 6 * sp.Δ)) := by
  obtain ⟨ex, hex, hlock⟩ := hlock
  have hrun := hp.run
  have hnc := hp.noColl
  have hΔ := sp.toParams.hΔ
  have hU := Compose.Growing.honest_blocks_coherent hrun hnc
  have ht : tr.time j = sp.ts u + 6 * sp.Δ := hup.2.2.1
  have hT0 : 0 ≤ sp.ts u + 6 * sp.Δ := ht ▸ hrun.time_nonneg j
  have hleJ : ∀ q < J, tr.time q ≤ sp.ts u + 6 * sp.Δ := hJ.1
  have hjJ : j < J := by
    by_contra hn
    have := hrun.time_mono (show J ≤ j by omega)
    linarith [hJ.2]
  have hyj : y ∈ H (tr.time j) := ht ▸ hy
  have hle : ∀ e ≤ J, ∀ q < e, tr.time q ≤ sp.ts u + 6 * sp.Δ :=
    fun e he q hq => hleJ q (by omega)
  have htime : ∀ e, j ≤ e → e < J → tr.time e = sp.ts u + 6 * sp.Δ := fun e hje heJ =>
    le_antisymm (hleJ e heJ) (ht ▸ hrun.time_mono hje)
  have hslot : sp.slot (sp.ts u + 6 * sp.Δ) = u + 1 := AC.update_slot sp
  have hclean : cleanLabel sp a + 2 * sp.k + 1 ≤ u := by
    rw [drainTime_eq] at hR
    have := (AC.ts_le_iff sp).mp hR
    rw [cleanLabel_eq]
    omega
  -- the prefix through the read time, where the reader is honest throughout
  have hrT := hrun.upTo hT0
  have hst : ∀ e ≤ J, (tr.upTo (sp.ts u + 6 * sp.Δ)).state y e = tr.state y e :=
    fun e he => Trace.upTo_state tr y (hle e he)
  have hstAC : ∀ e ≤ J, tr.projAC.state y e = (tr.state y e).ac := by
    intro e he
    have h := Compose.projAC_state hrT.toLocalRun hy e
    rwa [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC y (hle e he), hst e he] at h
  obtain ⟨hPt, hconf, -, -, -, hrecordEq⟩ :=
    operational_update_selection_proof_at hp hhold hdesignated hactual hPs hR hgu hTb hyj hup
  have hRaw : AC.ResultAt tr.projAC y j u P
      (AC.fastCounted sp (tr.projAC.state y j) ell.frame u P) :=
    ⟨ell, hup, hconf, rfl⟩
  have hframes : ∀ e ≤ J, Compatible (tr.HonestBlocksAt H) (tr.state y e).fg.F P :=
    fun e he => hp.finalized_compatible_clean_source_at hyj (Or.inl hRaw) hclean
      (ht ▸ hTb) hT0 (hle e he) hy hTb
  -- the effective record after the update
  obtain ⟨hΦj, hΦjU⟩ := Compose.Growing.frameIn_at hrun hnc hyj hup.1
  have hbase := Obligations.Growing.effective_record_after_ac_call_at hrun hyj hup.1 (by
    rw [hrecordEq]
    exact (Obligations.effective_record_update_slot_growth (sp := sp) hΦj hPt).1.mono hΦjU)
  have hrecord := Obligations.Growing.effective_record_of_interval_at hrun hnc hT0 hleJ hy
    (by omega) (Obligations.Growing.effectiveRecordInterval_of_candidates_before_at hrun hnc hT0
      hleJ hy (fun q hjq hqJ D s CV hsource => by
        have hqt := htime q (by omega) hqJ
        rcases hsource with ⟨ell', hu', hD, -⟩ | ⟨ell', A', -, -, hsel, -⟩
        · obtain rfl : s = u := by
            have h : tr.time q = sp.ts s + 6 * sp.Δ := hu'.2.2.1
            have := (AC.update_slot sp).symm.trans (h ▸ hqt ▸ hslot)
            omega
          obtain rfl : D = P := Option.some.inj (hD.symm.trans
            (operational_update_selection_proof_at hp hhold hdesignated hactual hPs
              hR hgu hTb (hqt ▸ hy) hu').2.1)
          exact Or.inl .refl
        · have hlate : sp.ts (sp.slot (tr.time q)) + 2 * sp.Δ ≤ tr.time q := by
            rw [hqt, hslot, AC.ts_succ]
            linarith
          change AC.optimisticSelect sp A' ell'.frame (tr.time q) = some D at hsel
          exact ((AC.optimisticSelect_time_lt hsel).not_ge hlate).elim)
      fun q _ hqJ => hframes (q + 1) (by omega)) hbase
  -- the frame of the read
  have hΦ := Compose.Growing.frameOK_at hrun hT0 hy hleJ
  have hΦU : (Node.frame (tr.state y J)).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, J, _, hT0, hleJ, hy, hX.1⟩
  refine (Obligations.exposed_prefix_preserved_of_record_head hU hΦ hΦU).mpr ⟨hrecord, ?_⟩
  change Anc (tr.HonestBlocksAt H) P
    (AC.acHead sp (tr.state y J).ac (Node.frame (tr.state y J)) (sp.ts u + 6 * sp.Δ))
  rcases hframes J le_rfl with hFP | hPF
  swap
  · exact hPF.trans ((hΦ.rooted.2 _ (AC.getHead_mem hΦ (fun _ h => h.1) _ _ _ _)).mono hΦU)
  have hPj : P ∈ (tr.state y j).fg.tree :=
    ((Compose.Growing.frame_of_projAC_at hrun hyj hup.1) ▸ hPt).1
  have hPU : P ∈ tr.HonestBlocksAt H := hΦjU hPt
  have hPe : ∀ e, j ≤ e → e ≤ J → P ∈ (Node.frame (tr.state y e)).tree := fun e hje heJ =>
    Compose.Growing.frame_mem_of_tree_at hrun hnc hT0 hy (hle e heJ)
      (Compose.Growing.tree_mono_at hrun hT0 hy (hle e heJ) hje hPj)
      ((Compose.Growing.F_mono_at hrun hT0 hy hleJ heJ).trans hFP)
  have hun : ∀ z q e, z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e → tr.time q ≤ b →
      e.msg.slot = u → e.msg.head = P.root := fun z q e hz hv hqb hs =>
    hp.operational_unanimous_at hhold hdesignated hactual hPs hR (by linarith) z q e hz hv hs hqb
  have hRnext := hR.trans ((AC.ts_le_iff sp).mpr
    (show (u : Int) ≤ (u + 1 : Nat) by exact_mod_cast Nat.le_succ u))
  have hu : 0 < u := by omega
  obtain ⟨v, r, m, S, hseed, hrb, -, hrt⟩ := hp.reset_seed_before_slot_at hRnext
  have hSP := high_origins_before_next_slot_below_at hp hPU hun hgu hRnext
    (by linarith) hseed hrt hrb
  have hva : ∀ e, j ≤ e → e ≤ J →
      (Node.frame (tr.state y e)).viableAncestor P = P := fun e hje heJ =>
    AC.viableAncestor_self (Compose.Growing.frameOK_at hrun hT0 hy (hle e heJ)) (hPe e hje heJ)
      (hp.held_target_ancestor_candidate_at_state_covered_at hT0 (hle e heJ) hy hTb
        (hPe e hje heJ) hseed hrb hSP
        (Healing.Growing.ResetPremisesUpTo.compatibleWithOrigins_iff.2
          ⟨fun x q l B hqe ho =>
            (high_origin_compatible_before_update_at hp hPU hPs hu hun hgu hRnext hTb ho
              (hle e heJ q hqe)).symm,
          fun hc D l hD hl =>
            (Healing.Growing.healed_member_compatible_before_update_at hp hc hPU hPs hu hun
              hgu hRnext hTb D l hD.healedOrigin (by omega)).symm⟩)).symm
  have hkept : (⟨P.root, u, true, ex⟩ : AC.Lock) ∈ (tr.state y J).ac.locks := by
    have h := Compose.lock_keep_interval_view hrT hy (show j + 1 ≤ J by omega)
      (by rwa [hst (j + 1) (by omega), ← hstAC (j + 1) (by omega),
        tr.projAC.state_succ_of_call hup.1]) (B := P) rfl (fun e hje heJ => by
        have he : sp.slot (tr.time e) = u + 1 := by rw [htime e (by omega) heJ, hslot]
        rw [hst e heJ.le]
        refine ⟨?_, hPe e (by omega) heJ.le, hva e (by omega) heJ.le, fun ell' _ => Or.inl ?_⟩
        · change sp.slot (tr.time e) ≤ ex
          omega
        · change (sp.slot (tr.time e) : Int) - 1 ≤ _
          rw [he]; push_cast; omega)
    rwa [hst J le_rfl] at h
  have hwf := Compose.locksWF_state hrT (hnc.upTo _) hy J
  rw [hst J le_rfl] at hwf
  have hPJ := hPe J hjJ.le le_rfl
  have hlive : P ∈ AC.liveLockBlocks sp (tr.state y J).ac.locks
      (Node.frame (tr.state y J)) (sp.ts u + 6 * sp.Δ) :=
    ⟨hPJ, ⟨P.root, u, true, ex⟩, ⟨⟨P.root, u, true, ex⟩, hkept, P, hPJ, rfl,
      by simp only [AC.Lock.LiveAt, hslot]; omega, by rw [hva J hjJ.le le_rfl]⟩, rfl⟩
  refine Anc.mono hΦU (AC.anc_getHead_of_compat hΦ (Or.inl hlive) (fun L hL => ?_)
    (fun _ h => h.1) _ _ .refl)
  obtain ⟨l, hl, B, hB, hBr, hlive, rfl⟩ := AC.mem_liveLockBlocks_of_wf hΦ hwf hL
  have hPB := hp.clean_source_stored_lock_compatible_at hyj hT0 hleJ hy hTb
    (Or.inl hRaw) hclean (ht ▸ hTb) (by rwa [hstAC J le_rfl])
    (drain_stored_lock_label (hR.trans (by linarith)) hlive) (hΦU hB) hBr
  have hLB := (AC.viableAncestor_anc hΦ hB).2.mono hΦU
  exact (hPB.elim (AC.anc_total hU hLB) fun h => Or.inl (hLB.trans h)).imp
    (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hL.1 h hPJ)
    (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hPJ h hL.1)

end Consensus.Goldilocks.Healing.Growing

end
