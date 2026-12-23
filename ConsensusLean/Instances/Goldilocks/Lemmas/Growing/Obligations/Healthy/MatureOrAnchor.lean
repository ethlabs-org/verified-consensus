module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.ReadContextDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.RecordWriters
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HealedSafetyConditional
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.CurrentChecks
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealedSafetyConditional
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LocksWF
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.UpdateSlot
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local

public section

/-! # Mature record or anchor coverage under growing faults

The mature-or-anchor dichotomy under growing faults: at a read point after the
repair window, the reader's looked-up record is below its anchor or below a mature result of a
node honest at its own cut. The reader is honest at its read time; its earlier updates at labels
past the join, due by its read time and strictly before its read cut, are a premise (`hupd`),
which an engine read discharges from the stored clock. -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation Blocks Shape

variable {sp : AC.ACParams}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)} {g b : Time}
  {cm : Time → Finset (Fin sp.n)} {βK : ℚ}

/-- **Actual anchor coverage or a mature raw witness**, at a read point after the repair window.
Young optimistic writers retain their normalized lock until the next-result deadline; older ones
reach the next result or finalization at the reader's update of the next label. -/
theorem healthy_current_mature_or_anchor_at
    (D : RepairSchedule tr H proposer dg g b cm βK)
    {O : RepairOpening D} {y : Fin sp.n} {n : Nat} {t : Time} (C : RepairReadContext D O y n t)
    (hupd : ∀ u : Nat, sp.ts (sp.slot (AC.gbar g) + 1 : Nat) ≤ sp.ts u →
      sp.ts u + 6 * sp.Δ ≤ t → sp.ts u + 6 * sp.Δ < tr.time n →
      ∃ j ell, AC.UpdateAt tr.projAC y j u ell ∧ j < n)
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : AC.lookup (Node.frame (tr.state y n)) (tr.state y n).ac.latestConfirmed =
      some R) :
    (Node.frame (tr.state y n)).Anc R
        (AC.getAnchor sp (tr.state y n).ac (Node.frame (tr.state y n)) t) ∨
      ∃ x r s B CV, x ∈ H (tr.time r) ∧ AC.ResultAt tr.projAC x r s B CV ∧
        Anc (tr.HonestBlocksAt H) R B ∧ tr.time r ≤ b ∧
        Healing.cutZ sp.toParams g ≤ sp.ts s ∧
        D.cleanLabel + 2 * sp.k + 1 ≤ s ∧ s < C.label := by
  have hΔ := sp.toParams.hΔ
  have hrun := D.reset.run
  have hnc := D.reset.noColl
  have hU := Compose.Growing.honest_blocks_coherent hrun hnc
  have ht0 := C.time_nonneg
  have hnt := C.readPoint.1
  have htb := C.time_bound
  have hy := C.honest
  have hkeys {r : Nat} (hr : tr.time r ≤ t) : y ∈ H (tr.time r) := hrun.antitone hr hy
  have hframeOK {k : Nat} (hle : ∀ q < k, tr.time q ≤ t) : FrameOK (Node.frame (tr.state y k)) :=
    Compose.Growing.frameOK_at hrun ht0 hy hle
  have hPhi := hframeOK hnt
  have hsub : (tr.state y n).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, n, t, ht0, hnt, hy, hX⟩
  have hjoin := repair_opening_join D O
  obtain ⟨hRm, -⟩ := AC.lookup_eq_some hR
  have hchain := healthy_current_live_chain_at D C
  have hfinal (hRF : Anc (tr.HonestBlocksAt H) R (tr.state y n).fg.F) :
      (Node.frame (tr.state y n)).Anc R
        (AC.getAnchor sp (tr.state y n).ac (Node.frame (tr.state y n)) t) :=
    (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi (fun _ h => hsub h.1) hRm hRF
      hPhi.rooted.1).trans ((AC.anc_getAnchor hPhi hchain).2 _ (Or.inr rfl))
  by_cases hgen : R.root = sp.genesisRoot
  · have htree := Store.accepted_tree _ _ _ _ (Healing.Growing.fg_reachable_at hrun ht0 hnt hy)
    rw [htree.2.1.1 hRm.1 htree.2.2.1 hgen] at hfinal ⊢
    exact Or.inl (hfinal ((htree.2.2.2 _ hPhi.rooted.1.1).mono hsub))
  obtain ⟨d, ellD, hup, hdn⟩ := hupd O.slot hjoin C.repaired C.repairedCut
  obtain ⟨q, hqn, ell, hcall, hRq, hrest, hwriter⟩ :=
    last_record_writer_at hrun hnc ht0 hnt hy hR hgen
  have hqt : tr.time q ≤ t := hnt q hqn
  have hqb := hqt.trans htb
  have hyq := hkeys hqt
  have hslotq := retained_writer_slot_after_update_at D.reset O.held rfl O.proposes O.label
    O.drain O.late (C.repaired.trans htb) ht0 hnt hy hup hdn hR hcall hRq hrest
  have hRqfg : R ∈ (tr.state y q).fg.tree :=
    (Compose.Growing.frame_of_projAC_at hrun hyq hcall ▸ hRq).1
  have hframe : ∀ e, q ≤ e → e ≤ n → R ∈ (Node.frame (tr.state y e)).tree :=
    fun e hqe hen => writer_mem_frame_between_at hrun hnc ht0 hnt hy hqe hen hRqfg hRm
  have hraw : ∀ (x : Fin sp.n) (r s : Nat) B CV, x ∈ H (tr.time r) →
      AC.ResultAt tr.projAC x r s B CV → Anc (tr.HonestBlocksAt H) R B →
      tr.time r ≤ t → D.cleanLabel + 2 * sp.k + 1 ≤ s →
      ∃ x r s B CV, x ∈ H (tr.time r) ∧ AC.ResultAt tr.projAC x r s B CV ∧
        Anc (tr.HonestBlocksAt H) R B ∧ tr.time r ≤ b ∧
        Healing.cutZ sp.toParams g ≤ sp.ts s ∧
        D.cleanLabel + 2 * sp.k + 1 ≤ s ∧ s < C.label := by
    intro x r s B CV hx hres hRB hrt hs
    have htime : tr.time r = sp.ts s + 6 * sp.Δ :=
      hres.choose_spec.1.2.2.1
    have hlatest := Obligations.result_label_lt_latest_of_time ht0 (htime ▸ hrt)
      (A := (tr.state y n).ac)
      (Φ := Node.frame (tr.state y n))
    rw [← C.latest] at hlatest
    have hclean : Healing.cleanLabel sp D.resetTime + sp.k + 2 ≤ s := by
      rw [D.cleanLabel_eq] at hs
      have := sp.two_le_k
      omega
    exact ⟨x, r, s, B, CV, hx, hres, hRB, hrt.trans htb,
      D.reset.clean_window_timing_at hclean s (by have := sp.two_le_k; omega), hs,
      by exact_mod_cast hlatest⟩
  rcases hwriter with ⟨s, CV, hres⟩ | ⟨⟨CV, hop⟩, hlock⟩
  · right
    have htime : tr.time q = sp.ts s + 6 * sp.Δ :=
      hres.choose_spec.1.2.2.1
    rw [htime, AC.update_slot] at hslotq
    exact hraw y q s R CV hyq hres .refl hqt
      (Nat.lt_succ_iff.mp (D.old_bound.trans_lt (O.old_lt.trans_le hslotq)))
  · let s := sp.slot (tr.time q)
    have hs : D.cleanLabel + 2 * sp.k + 1 ≤ s :=
      D.old_bound.trans (O.old_lt.le.trans hslotq)
    have hsc := D.cleanLabel_eq ▸ hs
    have hcand : ∀ e, q ≤ e → e ≤ n → (Node.frame (tr.state y e)).AncestorCandidate R :=
      clean_optimistic_writer_candidate_interval_at D.reset ht0 hnt htb hy hop hsc hqn hRm
    by_cases hyoung : t ≤ sp.ts (s + 1 : Nat) + 6 * sp.Δ
    · left
      have hle1 : ∀ k < q + 1, tr.time k ≤ t := fun k hk => hnt k (by omega)
      have hnorm : ell.frame.viableAncestor R = R := by
        rw [Compose.Growing.frame_of_projAC_at hrun hyq hcall]
        exact AC.viableAncestor_self (hframeOK fun k hk => hnt k (by omega))
          (hframe q le_rfl hqn.le) (hcand q le_rfl hqn.le).symm
      rw [hnorm] at hlock
      obtain ⟨e, hlock⟩ := hlock
      have hwf := Compose.locksWF_state (hrun.upTo ht0) (hnc.upTo t) hy (q + 1)
      rw [Trace.upTo_state tr y hle1] at hwf
      have he := hwf.floor hlock
      have hl := young_optimistic_lock_persists_at D.reset hyq hop hsc hqb hqn hnt htb ht0 hy
        hyoung he hlock (fun e hqe hen => ⟨hframe e (Nat.le_of_succ_le hqe) hen.le,
          hcand e (Nat.le_of_succ_le hqe) hen.le⟩)
      apply Obligations.record_below_anchor_of_stored_live_lock hPhi hl hRm rfl ?_ ?_ hchain
      · have := AC.slot_mono sp ht0 hyoung
        rw [AC.update_slot] at this
        exact this.trans he
      · rw [AC.viableAncestor_self hPhi hRm (hcand n hqn.le le_rfl).symm]
        exact .refl
    · have hnext : sp.ts (s + 1 : Nat) + 6 * sp.Δ < t := lt_of_not_ge hyoung
      have hO := hjoin.trans ((AC.ts_le_iff sp).2 (Int.ofNat_le.2 (hslotq.trans (Nat.le_succ _))))
      obtain ⟨j, ellJ, hu, hjn⟩ := hupd (s + 1) hO hnext.le (hnext.trans_le C.readPoint.2)
      have hjt : tr.time j = sp.ts (s + 1 : Nat) + 6 * sp.Δ := hu.2.2.1
      have hjb := hjt ▸ hnext.le.trans htb
      have hRnext : Healing.drainTime sp D.resetTime ≤ sp.ts (s + 1 + 1 : Nat) := by
        have hs' := hsc
        rw [Healing.cleanLabel_eq] at hs'
        rw [Healing.drainTime_eq]
        exact (AC.ts_le_iff sp).2 (by omega)
      rcases optimistic_result_or_finalized_at_update_at D.reset hyq (hkeys (hnt j hjn)) hop
          hsc hqb hu hjb hRnext with hRF | ⟨B, DV, hres, hRB⟩
      · exact Or.inl (hfinal (hRF.trans
          (Consensus.Goldilocks.Growing.LocalRun.finalized_mono_on_prefix
            hrun.toLocalRun ht0 hy hjn.le hnt)))
      · exact Or.inr <| hraw y j (s + 1) B DV (hkeys (hnt j hjn)) hres hRB (hjt ▸ hnext.le)
          (hs.trans (Nat.le_succ s))

end Consensus.Goldilocks.Obligations.Growing

end
