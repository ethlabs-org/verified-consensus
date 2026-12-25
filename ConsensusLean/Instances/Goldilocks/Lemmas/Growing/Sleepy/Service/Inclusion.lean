module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Later
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Regimes.Inclusion
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.ServedRead
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Read
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains

public section

/-! # Goldilocks under `Sleepy` with growing faults: finite inclusion and growth

The growing-fault form of `Healing/Regimes/Inclusion` (R.2), finite through `b`, from the finite
service, `FaultyFail` through `b` (any quorum rule), and the committee premises of a slot
dictionary `K` (`CommitteeFacts`, `CommitteeBoundsFrom K 0 b`):

* `ready_record_extends_at`: a reader ready at `t ≥ τ + 6Δ` ran the update of the slot
  `slot(t − 6Δ) ≥ slot(P)` (honest then, as `t_m + 6Δ ≤ t`), which adopts `P`
  (`later_update_adopts_at`); its record and `Σ.F` only extend afterwards;
* `read_extends_of_record_at`: the read after all events at `t` extends `P` when the record or
  `Σ.F` does;
* `ready_proposer_proposes_at`: a proposer ready at its slot start proposes then;
* `include_sleepy_at`, `grow_sleepy_at`: the finite rows, the proposer honest through its hold
  `Δ` and every reader honest at its read time. They give the committee rows `IncludeSleepy` and
  `GrowSleepy` in `Growing/Sleepy/Service/Growth`. -/

namespace Consensus.Goldilocks.Regimes.Growing

open AC (ACParams Payload)
open Compose.Growing

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- **A proposer ready at its slot start proposes then**, under growing faults: the static
`ready_proposer_proposes` on the prefix through `t_s`. -/
theorem ready_proposer_proposes_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {s : Nat} (hs : 0 < s)
    (hready : ReadyAt tr H (catchUp sp) (proposer s) (sp.ts s)) :
    ∃ k P, tr.ProposesAt (proposer s) k P ∧ tr.time k = sp.ts s := by
  have ht0 : 0 ≤ sp.ts s := Compose.Growing.ts_natCast_nonneg s
  obtain ⟨k, P, hP, hk⟩ := Regimes.ready_proposer_proposes (hrun.upTo ht0) (hnc.upTo _) hs
    ⟨hready.1, fun τ h1 h2 => ⟨hready.2 τ h1 h2, h2⟩⟩
  exact ⟨k, P, ⟨((RunTrace.upTo_ownBlockAt tr).1 hP.1).2, hP.2.1, hP.2.2⟩, hk⟩

/-- **A ready reader's record extends a ready proposal** under growing faults: for a proposal `P`
released at `τ` by a proposer ready at `τ` and honest through its hold, and `y` ready at
`t ∈ [τ + 6Δ, b]`, the record of `y` after all events at `t`, or its `Σ.F`, extends `P`. -/
private theorem ready_record_extends_at {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {b : Time}
    (hsync : SleepyServiceBefore tr H ΔF b) (hF : FaultyFail tr H b)
    (hinv : SleepyInvariantUpTo tr H b) {τ : Time} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : ReadyProposalAt tr H (catchUp sp) τ (hold sp) P) {y : Fin sp.n} {t : Time} {j : Nat}
    (ht : τ + 6 * sp.Δ ≤ t) (hy : ReadyAt tr H (catchUp sp) y t) (hj : CutAfter tr j t)
    (htb : t ≤ b) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = (tr.state y j).ac.latestConfirmed ∧
      (Anc (tr.HonestBlocksAt H) P E ∨ Anc (tr.HonestBlocksAt H) P (tr.state y j).fg.F) := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨p, kP, hpr, hph, hPa, hkP⟩ := hP
  have hτ0 : 0 ≤ τ := hkP ▸ hrun.time_nonneg kP
  obtain rfl : sp.ts P.slot = τ := by rw [← hkP, hPa.2.2, sp.slotTime_eq]; rfl
  -- the latest update before `t`: of slot `m = slot(t − 6Δ) ≥ slot(P)`, at `t_m + 6Δ ≤ t`
  have ht0 : 0 ≤ t - 6 * sp.Δ := by linarith
  set m := sp.slot (t - 6 * sp.Δ)
  have hms : (P.slot : Int) ≤ m := (AC.ts_le_iff_le_slot sp ht0 _).1 (by linarith)
  have hm₁ : sp.ts m ≤ t - 6 * sp.Δ := (AC.ts_le_iff_le_slot sp ht0 (m : Int)).2 le_rfl
  have hm₂ : t - 6 * sp.Δ < sp.ts ((m : Int) + 1) :=
    not_le.1 fun h => absurd ((AC.ts_le_iff_le_slot sp ht0 _).1 h) (by omega)
  have hts : sp.ts ((m : Int) + 1) = sp.ts m + 4 * sp.Δ := by simp only [ACParams.ts]; ring
  have hut : sp.ts m + 6 * sp.Δ ≤ t := by linarith
  have hyu : y ∈ H (sp.ts m + 6 * sp.Δ) := hrun.antitone hut hy.1
  have hJ := Obligations.Growing.ready_implies_joined_at hrun.toLocalRun (c := 14 * sp.Δ - 1) hyu
    (add_nonneg (Compose.Growing.ts_natCast_nonneg m) (by linarith)) (by linarith) fun v h₁ h₂ =>
      hy.2 v ((max_le_max le_rfl (by simp only [catchUp]; linarith)).trans h₁) (h₂.trans hut)
  obtain ⟨k₁, ℓ₁, hupd⟩ := update_of_awake_joined_at hrun hyu hJ.1 hJ.2
  have hk₁ : tr.time k₁ = sp.ts m + 6 * sp.Δ := hupd.2.2.1
  have base := later_update_adopts_at hrun hnc hsync hF hinv hph hPa rfl
    (hk₁.symm ▸ hyu) (by omega) hupd (hk₁.trans_le (hut.trans htb)) hKB hBK
  -- the record only extends from the update to `j`
  have hj₁j : k₁ + 1 ≤ j := by
    by_contra hh
    have := hrun.time_mono (show j ≤ k₁ by omega)
    linarith [hj.2]
  have hj1 := hj.1
  clear hj
  induction j, hj₁j using Nat.le_induction with
  | base => exact base
  | succ i _ ih =>
    obtain ⟨E, hE, hEr, hPE⟩ := ih fun k hk => hj1 k (by omega)
    obtain ⟨E', hE', hE'r, hEE'⟩ := record_step_at hinv hrun hnc
      (hrun.antitone (hj1 i (by omega)) hy.1) (fun k hk => (hj1 k (by omega)).trans htb) E hE hEr
    exact ⟨E', hE', hE'r, hPE.imp (·.trans hEE') (·.trans
      (Consensus.Goldilocks.Growing.LocalRun.finalized_mono_on_prefix hrun.toLocalRun
        (by linarith) hy.1 (Nat.le_succ i) hj1))⟩

/-- **The read after all events at `t` extends `P` when the record or `Σ.F` does**, for a reader
ready at `t ≤ b`. -/
theorem read_extends_of_record_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {b : Time} (hinv : SleepyInvariantUpTo tr H b)
    (hsync : SleepyServiceBefore tr H ΔF b) {K : AC.CommitteeDict sp.n}
    (hKB : CommitteeFacts tr H K) (hBK : CommitteeBoundsFrom tr H K 0 b) {y : Fin sp.n}
    {j : Nat} {t : Time} (ht0 : 0 ≤ t) (hj : CutAfter tr j t)
    (hready : ReadyAt tr H (catchUp sp) y t) (htb : t ≤ b) {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hE : ∃ E ∈ tr.HonestBlocksAt H, E.root = (tr.state y j).ac.latestConfirmed ∧
      (Anc (tr.HonestBlocksAt H) P E ∨ Anc (tr.HonestBlocksAt H) P (tr.state y j).fg.F)) :
    Anc (tr.HonestBlocksAt H) P (readAfter tr y j t) := by
  have hcoh := honestBlocksAt_coherent hrun hnc
  have hy : y ∈ H t := hready.1
  have hmem := tree_subset_at (tr := tr) ht0 hj.1 hy
  have hreach := Healing.Growing.fg_reachable_at hrun ht0 hj.1 hy
  obtain ⟨E, hE, hEr, hPE⟩ := hE
  rcases ready_read_record_at hrun hnc hinv hsync hKB hBK ⟨hj.1, hj.2.le⟩ ht0 hready htb with
    ⟨R, hR, hRr, hread⟩ | ⟨hin, hread⟩ <;> rw [hread]
  · obtain rfl : R = E := hcoh.1 (hmem hR.1) hE (hRr.trans hEr.symm)
    exact hPE.elim id (·.trans (Anc.mono hmem hR.2))
  · refine hPE.elim (fun hPE => ?_) id
    obtain ⟨C, hC, hCr, hCo⟩ := hinv.record y j t ht0 hj.1 htb hy
    obtain rfl : C = E := hcoh.1 (hmem hC) hE (hCr.trans hEr.symm)
    refine hPE.trans ((OnOriginChainWithin.compatible hrun hnc hinv.origins_compatible hE
      (hmem (Store.frame_realization _ _ _ _ hreach).rooted.1.1)
      (onOriginChainWithin_iff.2 (hCo.imp_right fun ⟨s, ho⟩ => ⟨C, s, ho, .refl⟩))
      (hinv.caches y j t ht0 hj.1 htb hy).1).resolve_right fun h => ?_)
    -- `Σ.F ⪯ C` inside the blocks held while honest would put `C` in the frame
    exact hin ⟨C, ⟨hC, ProtocolBlocks.anc_of_anc_universe hreach hcoh hmem h hC⟩, hCr⟩

/-- **Finite inclusion under growing faults.** Through `b ≥ 0`, a proposal released at `τ` by a
proposer ready at `τ` and honest through its hold is in the confirmed read of every node ready at
`t ∈ [τ + 6Δ, b]`, after all events at `t`. -/
theorem include_sleepy_at {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {b : Time} (hb0 : 0 ≤ b)
    (hsync : Compose.Growing.SleepyServiceBefore tr H ΔF b)
    (hF : FaultyFail tr H b) {τ : Time}
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : ReadyProposalAt tr H (Regimes.catchUp sp) τ (hold sp) P) {y : Fin sp.n} {t : Time}
    {j : Nat} (hmargin : τ + 6 * sp.Δ ≤ t) (htb : t ≤ b)
    (hy : ReadyAt tr H (Regimes.catchUp sp) y t) (hj : Regimes.CutAfter tr j t)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    Anc (tr.HonestBlocksAt H) P (Regimes.readAfter tr y j t) := by
  have hinv := sleepy_invariant_at hrun hnc hKB hb0 hsync hF hBK
  have ht0 : 0 ≤ t := by
    obtain ⟨p, kP, -, -, -, hkP⟩ := hP
    linarith [sp.toParams.hΔ, hrun.time_nonneg kP]
  exact read_extends_of_record_at hrun hnc hinv hsync hKB hBK ht0 hj hy htb
    (ready_record_extends_at hrun hnc hsync hF hinv hP hmargin hy hj htb hKB hBK)

/-- **Finite growth under growing faults.** For `t ≥ 0`, `k ≥ 1` and `t + (4k + 6)Δ ≤ b`, with one
proposer ready at its slot start and honest through its hold in every window of `k` slots up to
`t + (4k + 6)Δ`: some proposal released after `t` by a proposer ready then and honest through its
hold is in every ready read at `t + (4k + 6)Δ`, in no ready read at `t`, and each ready read at `t`
is an ancestor of each ready read at `t + (4k + 6)Δ`. -/
theorem grow_sleepy_at {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {b : Time} (hb0 : 0 ≤ b)
    (hsync : Compose.Growing.SleepyServiceBefore tr H ΔF b)
    (hF : FaultyFail tr H b) {k : Nat} (hk : 1 ≤ k) {t : Time} (ht : 0 ≤ t)
    (htb : t + (4 * k + 6) * sp.Δ ≤ b)
    (hrec : ProposerRecurrence tr H proposer (Regimes.catchUp sp) k (hold sp) 0
      (t + (4 * k + 6) * sp.Δ)) {K : AC.CommitteeDict sp.n}
    (hKB : CommitteeFacts tr H K) (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∃ τ P, t < τ ∧ ReadyProposalAt tr H (Regimes.catchUp sp) τ (hold sp) P ∧
      (∀ y j, ReadyAt tr H (Regimes.catchUp sp) y (t + (4 * k + 6) * sp.Δ) →
        Regimes.CutAfter tr j (t + (4 * k + 6) * sp.Δ) →
        Anc (tr.HonestBlocksAt H) P (Regimes.readAfter tr y j (t + (4 * k + 6) * sp.Δ))) ∧
      (∀ x jx, ReadyAt tr H (Regimes.catchUp sp) x t → Regimes.CutAfter tr jx t →
        ¬ Anc (tr.HonestBlocksAt H) P (Regimes.readAfter tr x jx t)) ∧
      ∀ x jx y j, ReadyAt tr H (Regimes.catchUp sp) x t → Regimes.CutAfter tr jx t →
        ReadyAt tr H (Regimes.catchUp sp) y (t + (4 * k + 6) * sp.Δ) →
        Regimes.CutAfter tr j (t + (4 * k + 6) * sp.Δ) →
        Anc (tr.HonestBlocksAt H) (Regimes.readAfter tr x jx t)
          (Regimes.readAfter tr y j (t + (4 * k + 6) * sp.Δ)) := by
  have hΔ := sp.toParams.hΔ
  have hcoh := honestBlocksAt_coherent hrun hnc
  set D := (4 * (k : Time) + 6) * sp.Δ with hD
  have hD0 : 0 ≤ t + D := by rw [hD]; positivity
  -- the window `(t, t + 4kΔ]` has a ready proposer, honest through its hold
  have hts₀ : t < sp.ts (sp.slot t + 1 : Nat) :=
    not_le.1 fun h => absurd ((AC.ts_le_iff_le_slot sp ht _).1 h) (by push_cast; omega)
  have hlast : sp.ts (sp.slot t + 1 + k - 1 : Nat) + 6 * sp.Δ ≤ t + D := by
    have := (AC.ts_le_iff_le_slot sp ht (sp.slot t : Int)).2 le_rfl
    rw [show sp.slot t + 1 + k - 1 = sp.slot t + k by omega]
    simp only [ACParams.ts, hD] at this ⊢
    push_cast
    linarith
  obtain ⟨s, hs₀s, hss, hready, hhold⟩ := hrec _ (ht.trans_lt hts₀) (by linarith)
  have hts : t < sp.ts s := hts₀.trans_le ((AC.ts_le_iff sp).2 (by exact_mod_cast hs₀s))
  have htsD : sp.ts s + 6 * sp.Δ ≤ t + D :=
    (add_le_add_left ((AC.ts_le_iff sp).2 (by omega)) _).trans hlast
  obtain ⟨kP, P, hP, hkP⟩ := ready_proposer_proposes_at hrun hnc (by omega) hready
  have hPslot : (s : Int) ≤ P.slot := (AC.ts_le_iff sp).1 (by
    rw [← hkP, hP.2.2, sp.slotTime_eq]; rfl)
  have hRP : ReadyProposalAt tr H (catchUp sp) (sp.ts s) (hold sp) P :=
    ⟨_, kP, hready, hhold, hP, hkP⟩
  have hinc : ∀ y j, ReadyAt tr H (catchUp sp) y (t + D) → CutAfter tr j (t + D) →
      Anc (tr.HonestBlocksAt H) P (readAfter tr y j (t + D)) := fun y j hy hj =>
    include_sleepy_at hrun hnc hb0 hsync hF hRP htsD htb hy hj hKB hBK
  -- `P` is newer than every block of a read at `t`
  have hnot : ∀ x jx, ReadyAt tr H (catchUp sp) x t → CutAfter tr jx t →
      ¬ Anc (tr.HonestBlocksAt H) P (readAfter tr x jx t) := by
    intro x jx hx hjx hPx
    have hst := Trace.upTo_state tr x hjx.1
    have hr := (hrun.upTo ht).toLocalRun
    have hm : readAfter tr x jx t ∈ ((tr.upTo t).state x jx).fg.tree := by
      have hΦ := Compose.frameOK_state hr hx.1 jx
      rw [hst] at hΦ ⊢
      exact (Regimes.ac_tips (A := (tr.state x jx).ac) hΦ t).1.1
    have hXs : (readAfter tr x jx t).slot ≤ sp.slot t := by
      rcases Compose.tree_cases hr hx.1 hm with hg | ⟨q, hq, hacc⟩
      · rw [hg]; exact Nat.zero_le _
      · exact ((hr.cutLaw x hx.1 q _ hacc).1).trans
          (AC.slot_mono sp (hrun.time_nonneg q) (hjx.1 q hq))
    have := (Anc.slot_le hcoh hPx).1
    omega
  refine ⟨sp.ts s, P, hts, hRP, hinc, hnot, fun x jx y j hx hjx hy hj => ?_⟩
  have hinv := sleepy_invariant_at hrun hnc hKB hb0 hsync hF hBK
  exact (hinv.read_compatible_at hrun hnc ht hjx.1 (by linarith) hx.1 hD0 hj.1 htb hy.1
    t (t + D)).resolve_right fun h => hnot x jx hx hjx ((hinc y j hy hj).trans h)

end Consensus.Goldilocks.Regimes.Growing

end
