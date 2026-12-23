module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedCount
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Saved
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Honest extending supporters of selected-law outage locks

These are AC committee counts at the lock's writing cut, not FG quorum
intersections. Historical FG certificates are handled by selected source leaves.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith law labels horizon tr H proposer dg ini)

include D

/-- A fast lock has an honest extending supporter at its writing cut. -/
theorem fastLock_extending_vote_at_with {c s : Nat} {y : Fin sp.n}
    (hy : y ∈ H (tr.time c)) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hfl : AC.FastLockAt tr.projAC y c s B CV) :
    ∃ x j e, HVoteAt tr H x j e ∧ e.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  obtain ⟨hcount, hCVK, hCV⟩ := fastLock_counted_at_with D hy hfl
  have hts := fastLockAt_ts_le_with D hfl
  have hB := D.hBK _ ⟨y, c, hy, fastLockAt_isCall_with hfl, le_rfl⟩
  have hf : 2 * (D.K.committee s ∩ (H (tr.time c))ᶜ).ncard < sp.committeeSize := by
    rw [← D.facts.hsize s]
    rcases le_total (tr.time c) (sp.ts s + 2 * sp.Δ) with h | h
    · exact hB.twoK s _ (Nat.zero_le _) hts le_rfl h
    · exact hB.two_of_slotK (Nat.zero_le _) (by linarith [sp.toParams.hΔ]) le_rfl
        (fastLockAt_time_le_with D hfl)
  obtain ⟨v, hv, hvH⟩ : ∃ v ∈ CV, v.val ∈ H (tr.time c) := by
    by_contra! hno
    have := Set.ncard_le_ncard (show {u | ∃ v ∈ CV, v.val = u} ⊆
      D.K.committee s ∩ (H (tr.time c))ᶜ from fun u hu => ⟨hCVK hu, by
        obtain ⟨v, hv, rfl⟩ := hu
        exact hno v hv⟩)
    omega
  obtain ⟨j, _, e, hve, rfl⟩ := fastLock_honest_vote_at_with D hy hfl hv hvH
  obtain ⟨hvs, R, hR, hRr, _, hBR⟩ := hCV _ hv
  exact ⟨_, j, e, hve, hvs, R, hR, hRr, hBR⟩

/-- A stored slow lock has an extending supporter of an unpolluted result label. -/
theorem slowLock_extending_vote_at_with {x : Fin sp.n} {i : Nat}
    (hx : x ∈ H (tr.time i)) {l : AC.Lock}
    (hl : l ∈ (tr.state x i).ac.locks) (hlf : l.fast = false) :
    ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧
      ∃ c < i, tr.time c = sp.ts l.slot + 6 * sp.Δ ∧
        ∃ w jw ew, HVoteAt tr H w jw ew ∧ ew.msg.slot ≤ l.slot ∧
          AC.VoteExtends (tr.HonestBlocksAt H) ew.msg L := by
  have hd := D.hrun.time_nonneg i
  have hr := D.acRun.upTo hd
  rw [← selected_ac_state_by D hd (fun k hk => D.hrun.time_mono hk.le) hx] at hl
  obtain ⟨c, hci, ℓ, C, CV, huU, hCU, Lb, hLb, hLbC,
      ⟨L, hL, hLr, hLLb⟩, hsave⟩ :=
    AC.slow_lock_saved hr.localRun D.hrun.vstart hx i l hl hlf
  have hΦU := (AC.frameIn_of_callAt hr.localRun hx huU.1).2
  obtain ⟨hct, hC⟩ := (AC.upTo_resultAt D.hrun.time_mono).mp hCU
  refine ⟨L, hL, hLr, c, hci, huU.2.2.1, ?_⟩
  by_cases hun : l.slot ≤ D.j₀ ∨ D.r ≤ l.slot
  · obtain ⟨w, jw, ew, _, hvw, hws, hext⟩ :=
      result_extending_vote_at_with D (D.hrun.antitone hct hx) hC hun
    exact ⟨w, jw, ew, hvw, hws.le, voteExtends_of_anc hext (hLLb.trans (hLbC.mono hΦU))⟩
  · push Not at hun
    have hrk := D.hrk
    obtain ⟨S, hS, hsaved, hLbS⟩ := hsave (D.j₀ : Int) (by omega) (by omega)
    obtain ⟨k', _, C', CV', hC', hroot⟩ :=
      AC.saved_result hr.localRun D.hrun.vstart hx c D.j₀ hsaved
    obtain ⟨ℓ', hu', hconf, _⟩ := id hC'
    obtain rfl : C' = S := D.coherent.1 ((AC.frameIn_of_callAt hr.localRun hx hu'.1).2
      (AC.deepest_mem hconf).1.1) (hΦU hS) hroot
    obtain ⟨hkt, hC''⟩ := (AC.upTo_resultAt D.hrun.time_mono).mp hC'
    obtain ⟨w, jw, ew, _, hvw, hws, hext⟩ :=
      result_extending_vote_at_with D (D.hrun.antitone hkt hx) hC'' (Or.inl le_rfl)
    exact ⟨w, jw, ew, hvw, by omega, voteExtends_of_anc hext (hLLb.trans (hLbS.mono hΦU))⟩

end Consensus.Goldilocks.Compose.Growing

end
