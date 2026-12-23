module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionCompatibility
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionCover
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionPool
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.UnanimousPool
public import
    ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.OperationalReports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.CandidateReport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HigherReports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HeldRoots
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.SupplierFrames
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Supplier
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.RootProposal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.ProposalFrame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.ProposalViable
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.StopAtParent
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.SuffixBest
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.CallLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Pivot
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.UpdateCalls
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SignedToFG
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Timing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.OperationalReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting

import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.SeedCandidacy
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.UnanimousNext
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.UpdateSlot
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # Reports above a unanimous slot, under growing faults

After the drain, a signing tick at the update deadline `t_u + 6Δ` of a unanimous slot `u`
reports a descendant of the proposal `P`, unless a node honest at its report and at `c_z`
already reports a strictly higher descendant. Each node is honest at its own cut.

The update of the node honest at `t_u + 6Δ` holds `P` (`unanimous_head_held_at_call_at`), with
finality below `P` (`finality_alternative_before_update_at`), in its full viable tree
(`unanimous_viable_or_higher_report_at`). Its pool counts every validator honest at the update, so
it confirms `P` and reports it at the adjacent `ac_to_fg` call (`report_of_signTick_unanimous_at`).

The unanimous-slot selection helpers are imported from their growing proof homes. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-! ### The held target at the update -/

/-- **The unanimous head is held at a later call** of a node honest at it, when the call's finality
is below the head: any honest slot-`u` voter's acceptance relays `P` to the caller. -/
theorem unanimous_head_held_at_call_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ tr.HonestBlocksAt H)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u) (hR : drainTime sp a ≤ sp.ts (u + 1 : Nat))
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ell : ACLabel (goldilocksNode sp)}
    (hcall : tr.projAC.CallAt y j ell) (ht : sp.ts u + 2 * sp.Δ ≤ tr.time j)
    (hjb : tr.time j ≤ b) (hFP : Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F P) :
    P ∈ ell.frame.tree := by
  have hrun := hp.run
  have hΔ := sp.toParams.hΔ
  have hub : sp.ts u + sp.Δ ≤ b := by linarith
  obtain ⟨w, q, e, hwq, ⟨ellv, hv⟩, hs, hq⟩ := exists_honest_slot_vote_at hp hgu hR hub
  obtain ⟨⟨Hd, hHd, he, _⟩, _⟩ := Compose.Growing.cast_head_fcRoot_at hrun hp.noColl hwq hv
  obtain rfl : Hd = P := (Compose.Growing.honest_blocks_coherent hrun hp.noColl).1
    ((Compose.Growing.frameIn_at hrun hp.noColl hwq hv.1).2 hHd) hP
    (he.trans (hun w q e hwq ⟨ellv, hv⟩ (hq.trans hub) hs))
  -- the voter's frame relays `P` to the caller
  have hF : Anc (tr.HonestBlocksAt H) ell.frame.F Hd := by
    rw [Compose.Growing.frame_of_projAC_at hrun hy hcall]
    exact hFP
  exact frame_relay_before_at hrun hp.noColl hp.sync hp.catchUp hwq hy
    (fun r hrj hrs => hp.noRestart y r (hrun.antitone (hrun.time_mono hrj) hy) hrs
      ((hrun.time_mono hrj).trans hjb)) hv.1 hcall hHd (by linarith) (by linarith) hF

/-- **A held target above a high seed is fully viable, or an earlier strictly higher report
extends it**, for a target compatible with the earlier high origins and, under the high-source
cover, the healed members up to the slot of the cut written before it. -/
theorem held_target_viableHeads_or_higher_report_covered_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y v : Fin sp.n} {i q m : Nat} (hy : y ∈ H (tr.time i))
    (hib : tr.time i ≤ b) {P S : AC.Blk sp.n (List (FG.Att sp.n))}
    (hPt : P ∈ (Node.frame (tr.state y i)).tree) (hseed : HighOrigin tr H g v q m S)
    (hqb : tr.time q ≤ b) (hSP : Anc (tr.HonestBlocksAt H) S P)
    (hcompare : ResetPremisesUpTo.CompatibleWithOrigins tr H g a b i (sp.slot (tr.time i)) P) :
    (P ∈ (Node.frame (tr.state y i)).tree ∧
      (Node.frame (tr.state y i)).Anc (Node.frame (tr.state y i)).F P ∧
      P ∈ (Node.frame (tr.state y i)).viableHeads) ∨
      ∃ x r ell' C, x ∈ H (max (cutZ sp.toParams g) (tr.time r)) ∧ r < i ∧
        AC.ToFGAt tr.projAC x r ell' C ∧ Anc (tr.HonestBlocksAt H) P C ∧
        ((tr.state x r).fg.σ P.root).h < ((tr.state x r).fg.σ C.root).h := by
  have hd := hp.run.time_nonneg i
  have hle : ∀ q < i, tr.time q ≤ tr.time i := fun _ hq => hp.run.time_mono hq.le
  have hPh := hp.high_of_anc_at hseed hd hle hy hPt.1 hSP
  by_cases hlow : ((tr.state y i).fg.σ P.root).h + 1 < (tr.state y i).fg.hmax
  · exact Or.inr (hp.held_target_high_pred_report_before_covered_at hy hib hPt.1 hseed hSP
      (fun x r l B hri ho => hp.origins_compatible_at hseed hqb ho
        ((hle r hri).trans hib)) hcompare (by omega))
  by_cases hv : (tr.state y i).fg.IsViable P
  · exact Or.inl ⟨hPt, Anc.restrict .refl hPt.2, hPt.1, hPt.2, hv⟩
  -- only a target at the exact predecessor in a tight frame needs comparison with `J`
  obtain ⟨htop, hrest⟩ := not_or.mp hv
  have hpred : ((tr.state y i).fg.σ P.root).h + 1 = (tr.state y i).fg.hmax := by omega
  have htight : (tr.state y i).fg.hmax ≤ (tr.state y i).fg.hj + 1 :=
    not_lt.mp fun h => hrest ⟨hpred, Or.inl h⟩
  have hJP : ¬ (tr.state y i).fg.Anc (tr.state y i).fg.J P := fun h => hrest ⟨hpred, Or.inr h⟩
  rcases hp.high_J_root_J_compatible_covered_at hd hle hy hib (by omega) hcompare with h | hPJ
  · exact absurd (store_anc_of_honest_anc_at hp.run hp.noColl hd hle hy h hPt.1) hJP
  · exact Or.inr (hp.cache_descendant_report_at hy hib hseed hSP (Or.inl rfl) hPJ
      fun he => hJP (he ▸ .refl))

/-- **At the update deadline, finality below the unanimous head gives full viability or an
earlier higher report**: the update of a node honest at `t_u + 6Δ` holds `P`, above a reset seed
and compatible with every earlier high origin. -/
theorem unanimous_viable_or_higher_report_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))} (hP : P ∈ tr.HonestBlocksAt H)
    (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u) (hR : drainTime sp a ≤ sp.ts (u + 1 : Nat))
    (hTb : sp.ts u + 6 * sp.Δ ≤ b) {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} (hcall : tr.projAC.CallAt y j ell)
    (ht : tr.time j = sp.ts u + 6 * sp.Δ)
    (hFP : Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F P) :
    P ∈ ell.frame.viableTree ell.frame.tree ∨
      ∃ x r e C, x ∈ H (max (cutZ sp.toParams g) (tr.time r)) ∧ r < j ∧
        AC.ToFGAt tr.projAC x r e C ∧ tr.time r ≤ sp.ts u + 6 * sp.Δ ∧
        Anc (tr.HonestBlocksAt H) P C ∧
        ((tr.state x r).fg.σ P.root).h < ((tr.state x r).fg.σ C.root).h := by
  have hjb : tr.time j ≤ b := ht ▸ hTb
  have hPt := unanimous_head_held_at_call_at hp hP hun hgu hR hy hcall
    (by rw [ht]; linarith [sp.toParams.hΔ]) hjb hFP
  obtain ⟨v, q, m, S, ho, hqb, _, hqt⟩ := hp.reset_seed_before_slot_at hR
  have hSP := high_origins_before_next_slot_below_at hp hP hun hgu hR
    (by linarith [sp.toParams.hΔ]) ho hqt hqb
  have hslotj : sp.slot (tr.time j) = u + 1 := ht ▸ AC.update_slot sp
  have hcompare : ResetPremisesUpTo.CompatibleWithOrigins tr H g a b j (sp.slot (tr.time j)) P :=
    ResetPremisesUpTo.compatibleWithOrigins_iff.2
      ⟨fun x r l B hrj horig =>
        (high_origin_compatible_before_update_at hp hP hslot hu hun hgu hR hTb
          horig ((hp.run.time_mono hrj.le).trans ht.le)).symm,
      fun hc D l hD hl =>
        (healed_member_compatible_before_update_at hp hc hP hslot hu hun hgu hR hTb D l
          hD.healedOrigin (by omega)).symm⟩
  rw [Compose.Growing.frame_of_projAC_at hp.run hy hcall] at hPt ⊢
  rcases held_target_viableHeads_or_higher_report_covered_at hp hy hjb hPt ho hqb hSP hcompare with
    ⟨hPt, hroot, hhead⟩ | ⟨x, r, e, C, hx, hrj, hto, hPC, hh⟩
  · exact Or.inl ⟨hPt, hroot, P, hPt, hhead, .refl⟩
  · exact Or.inr ⟨x, r, e, C, hx, hrj, hto, (hp.run.time_mono hrj.le).trans ht.le, hPC, hh⟩

/-- **Finite deadline alternative**: finality at a cut after the reset, by the update deadline, is
below `P`, or an earlier report extends `P` with a strictly greater height. -/
theorem finality_alternative_before_update_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))} (hP : P ∈ tr.HonestBlocksAt H)
    (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u) (hR : drainTime sp a ≤ sp.ts (u + 1 : Nat))
    (hTb : sp.ts u + 6 * sp.Δ ≤ b) {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    (ha : a ≤ tr.time k) (ht : tr.time k ≤ sp.ts u + 6 * sp.Δ) :
    Anc (tr.HonestBlocksAt H) (tr.state y k).fg.F P ∨
      ∃ z r ell C, z ∈ H (max (cutZ sp.toParams g) (tr.time r)) ∧ r < k ∧
        AC.ToFGAt tr.projAC z r ell C ∧ tr.time r ≤ sp.ts u + 6 * sp.Δ ∧
        Anc (tr.HonestBlocksAt H) P C ∧
        ((tr.state z r).fg.σ P.root).h < ((tr.state z r).fg.σ C.root).h := by
  obtain ⟨v, q, m, S, ho, hqb, -, hqt⟩ := hp.reset_seed_before_slot_at hR
  have hSP := high_origins_before_next_slot_below_at hp hP hun hgu hR
    (by linarith [sp.toParams.hΔ]) ho hqt hqb
  rcases hp.finality_below_or_higher_report_at hy (ht.trans hTb) ho hSP
      (finalized_compatible_before_update_at hp hP hslot hu hun hgu hR hTb hy ha ht) with
    h | ⟨z, r, ell, C, hz, hrk, hto, hPC, hlt⟩
  · exact Or.inl h
  · exact Or.inr ⟨z, r, ell, C, hz, hrk, hto, (hp.run.time_mono hrk.le).trans ht, hPC, hlt⟩

/-! ### The report -/

/-- **The report of a signing tick at the update deadline.** A node honest at `t_u + 6Δ` whose
tick there signs reports a descendant of a unanimous post-drain proposal `P` by then, or a node
honest at its report and at `c_z` reports a strict height increase above `P` by then. The tick's
adjacent update and `ac_to_fg` cuts are the shared ones (`update_toFG_of_signTick_at`); only this
tick need sign. -/
theorem report_of_signTick_unanimous_at {cm : Time → Finset (Fin sp.n)}
    {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ tr.HonestBlocksAt H) (hslot : P.slot = u) (hu : 0 < u)
    (hPg : P.root ≠ sp.genesisRoot)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts u) (hR : drainTime sp a ≤ sp.ts (u + 1 : Nat))
    (hTb : sp.ts u + 6 * sp.Δ ≤ b) {y : Fin sp.n} (hy : y ∈ H (sp.ts u + 6 * sp.Δ)) {j : Nat}
    (hsj : tr.SignTickAt proposer dg y j (sp.ts u + 6 * sp.Δ)) :
    (∃ r e R, AC.ToFGAt tr.projAC y r e R ∧
      tr.time r ≤ sp.ts u + 6 * sp.Δ ∧ Anc (tr.HonestBlocksAt H) P R) ∨
    (∃ x r e C, x ∈ H (max (cutZ sp.toParams g) (tr.time r)) ∧ AC.ToFGAt tr.projAC x r e C ∧
      tr.time r ≤ sp.ts u + 6 * sp.Δ ∧ Anc (tr.HonestBlocksAt H) P C ∧
      ((tr.state x r).fg.σ P.root).h < ((tr.state x r).fg.σ C.root).h) := by
  have hrun := hp.run
  have hd := sp.toParams.hΔ
  have hR' := hR
  rw [AC.ts_succ] at hR'
  have hjoin : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) ≤ sp.ts u := by
    rw [AC.ts_succ]
    linarith [(AC.ts_le_iff_le_slot sp (AC.gbar_nonneg g) (sp.slot (AC.gbar g))).2 le_rfl]
  obtain ⟨ell, ell', hup, hto, htoeq, hnexttime, hframe, hjoined⟩ :=
    update_toFG_of_signTick_at hrun hy hsj fun i hi =>
      hp.joined_at_of_ready hy hjoin le_rfl hTb hi
  have hub : sp.ts u + sp.Δ ≤ b := by linarith
  have hjtime : tr.time j = sp.ts u + 6 * sp.Δ := hup.2.2.1
  have hyj : y ∈ H (tr.time j) := hjtime ▸ hy
  have hjb : tr.time j ≤ b := hjtime ▸ hTb
  have hRT : drainTime sp a ≤ sp.ts u + 6 * sp.Δ := by linarith
  have ha0 : 0 ≤ a := by
    linarith [ProtocolBlocks.lt_cutZ sp g, AC.gbar_nonneg g, hp.cutZ_lt_reset_at]
  rcases finality_alternative_before_update_at hp hP hslot hu hun hgu hR hTb hyj
      (hjtime ▸ (Healing.lt_drainTime ha0).le.trans hRT) hjtime.le with
    hFP | ⟨x, r, e, C, hx, _, hto, ht, hPC, hh⟩
  case inr => exact Or.inr ⟨x, r, e, C, hx, hto, ht, hPC, hh⟩
  rcases unanimous_viable_or_higher_report_at hp hP hslot hu hun hgu hR hTb hyj
      hup.1 hjtime hFP with hPv | ⟨x, r, e, C, hx, _, hto, ht, hPC, hh⟩
  case inr => exact Or.inr ⟨x, r, e, C, hx, hto, ht, hPC, hh⟩
  left
  have hts : cutZ sp.toParams g ≤ sp.ts u := by
    have hk := sp.two_le_k
    apply hp.clean_window_timing_at (s := u) ?_ u (by omega)
    rw [Healing.drainTime_eq] at hR
    have := (AC.ts_le_iff sp).1 hR
    rw [Healing.cleanLabel_eq]
    omega
  obtain ⟨w, q, e, hw, ⟨ellv, hv⟩, hs, hq⟩ := exists_honest_slot_vote_at hp hgu hR hub
  have locks_at_deadline {k : Nat} {e : ACLabel (goldilocksNode sp)}
      (hc : tr.projAC.CallAt y k e) (ht : tr.time k = sp.ts u + 6 * sp.Δ) :=
    hp.call_locks_compatible_of_unanimous_at hP hts hun ⟨w, q, ellv, _, hw, hv, hq.trans hub, hs⟩
      (ht ▸ hy) hc (ht ▸ hTb) (ht ▸ hRT) ht.le fun r hr B CV ho =>
        unanimous_next_optimistic_compatible_at hp hP hslot hu hun hgu hR hub
          (hrun.antitone ((hrun.time_mono hr.le).trans ht.le) hy) ho
          ((hrun.time_mono hr.le).trans (ht ▸ hTb))
  have hsl : sp.slot (tr.time j) = u + 1 := hjtime ▸ AC.update_slot sp
  have hk := sp.two_le_k
  obtain ⟨hconf, hnv, hfast, hpost, _⟩ := hp.ready_update_selection_of_pool_at hyj hjb
    (by linarith) hup hPv.1 hPg
    (unanimous_pool_at hp hun hgu hR hyj hup.1 (by linarith) hjb hPv.1)
    (locks_at_deadline hup.1 hjtime)
  have hwf := AC.locksWF_state (Compose.Growing.acRun_upTo hrun hp.noColl
    (hrun.time_nonneg j)).localRun hrun.vstart hyj j
  rw [Compose.Growing.projAC_upTo_state hrun le_rfl] at hwf
  have htime := hnexttime.trans hjtime.symm
  have hPc := Obligations.UpTo.candidate_at_adjacent_call hup.1
    (frame_tree_subset_at hrun hp.noColl hyj hup.1).1 hframe htime hPv hconf hnv hfast hpost
    (by omega) (by omega) (fun l hl => hwf.cap hl)
  obtain ⟨r, e, R, hr, ht, hPR⟩ := report_of_compatible_candidate_of_run_at hrun hp.noColl
    (hnexttime ▸ hy) hto htoeq hjoined hPg hPc fun C hC => by
      obtain ⟨hCv, l, hl, he, _⟩ := hC
      exact locks_at_deadline hto hnexttime C ⟨hCv.1, l, hl, he⟩
  exact ⟨r, e, R, hr, ht.trans hnexttime.le, hPR⟩

end Consensus.Goldilocks.Healing.Growing

end
