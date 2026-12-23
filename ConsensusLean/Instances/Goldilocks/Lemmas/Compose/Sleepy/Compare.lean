module
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.Participants

public section

/-! # Goldilocks under `Sleepy`: honest votes and participants

* **Honest votes** (`vote_by_tick`, `vote_of_awake_joined`): an honest validator awake and joined
  at `t_s + Δ` votes in slot `s`, by its tick at `t_s + Δ`; `mayVote_of_start` and
  `mayVote_stock` give the vote permission.
* **Honest participants** (`honest_participants_window_before`): with every honest committee member
  awake, joined and permitted, the faulty participants of an update pool observed before a finite
  deadline are fewer than half. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

private theorem ts_nonneg (s : Nat) : (0 : Time) ≤ sp.ts s := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  simp only [ACParams.ts]
  exact mul_nonneg (mul_nonneg (by norm_num) hΔ.le) (Int.natCast_nonneg s)

/-- Slot starts are monotone in the slot. -/
theorem ts_le_ts {s s' : Nat} (h : s ≤ s') : sp.ts s ≤ sp.ts s' :=
  (AC.ts_le_iff sp).2 (by exact_mod_cast h)

variable {b : Time} {s₀ : Nat}

/-- **A joined honest node has voted in slot `s` by its tick at `t_s + Δ`**: the tick runs
`try_vote` unless the node voted in slot `s` already. -/
theorem vote_by_tick {ini} (hrun : GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) {s j : Nat} (hT : tr.TickAt proposer dg y j (sp.ts s + sp.Δ))
    (hmv : (tr.state y j).ac.mayVote s = true) (hj : tr.JoinedAt y (sp.ts s + sp.Δ)) :
    ∃ k ≤ j, ∃ e, AC.VoteAt tr.projAC y k e ∧ e.msg.slot = s := by
  have hr := (goldilocks_ac_projection_from hrun hnc).localRun
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hslot : sp.slot (sp.ts s + sp.Δ) = s :=
    AC.slot_of_mem sp s (le_add_of_nonneg_right hΔ.le)
      (by simp only [ACParams.ts]; push_cast; linarith)
  obtain ⟨x, fgDue, hg⟩ := hT
  obtain ⟨ℓ, hcall, hrunCall, ht0⟩ :=
    tick_first_cut (A := goldilocksNode sp) (tr := tr) proposer dg y hg
  have hc : tr.projAC.CallAt y j ℓ := projAC_callAt.2 hrunCall
  have htj : tr.projAC.time j = sp.ts s + sp.Δ := ht0
  have hst := projAC_state hrun.toLocalRun hy j
  have he := hr.exec j ℓ hc.2 (hc.1 ▸ hy)
  rw [hc.1, hcall, htj, hst] at he
  have hemit : (AC.acOnTick sp y (tr.state y j).ac ℓ.frame (sp.ts s + sp.Δ)).2 = ℓ.emits :=
    congrArg Prod.snd he
  have hnr : ¬ tr.RestartAt y j := by
    rintro ⟨ℓ', ⟨-, hl'⟩, hr'⟩
    cases hl'.symm.trans hrunCall.2
    simp [hcall] at hr'
  have hjo := ((joined_projection_from hrun hy _).2.1 j ⟨_, hrunCall⟩ hnr ht0).1 hj
  by_cases hv : (tr.state y j).ac.votedSlot = s
  · rcases AC.cast_of_votedSlot hr hrun.vstart hy j s (hst ▸ hv) with ⟨k, hk, e, hve, hes⟩ | hmf
    · exact ⟨k, hk.le, e, hve, hes⟩
    · simp [hst, hmv] at hmf
  · rw [AC.acOnTick_emissions_eq, ite_eq_left ⟨hjo, by rw [hslot]⟩] at hemit
    obtain ⟨e, he', hes⟩ := AC.tryVote_casts y ℓ.frame hjo (by rwa [hslot]) (by rw [hslot])
      (by rwa [hslot])
    exact ⟨j, le_rfl, e, ⟨ℓ, hc, hemit ▸ he'⟩, hes.trans hslot⟩

/-- **An honest validator awake and joined at `t_s + Δ` votes in slot `s`**, at or before
`t_s + Δ`: by its tick there (`vote_by_tick`). -/
theorem vote_of_awake_joined {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) {s : Nat} (hmv : ∀ i, (tr.state y i).ac.mayVote s = true)
    (hw : tr.awake y (sp.ts s + sp.Δ)) (hj : tr.JoinedAt y (sp.ts s + sp.Δ)) :
    ∃ k e, AC.VoteAt tr.projAC y k e ∧ e.msg.slot = s ∧ tr.projAC.time k ≤ sp.ts s + sp.Δ := by
  obtain ⟨j, hT⟩ := hrun.tick_of_awake y hy _ (add_nonneg (ts_nonneg s) sp.toParams.hΔ.le)
    (show sp.toParams.IsPublic _ from Dvd.intro (4 * (s : Int) + 1)
      (by simp only [ACParams.ts]; ring)) hw
  obtain ⟨k, hk, e, hv, hes⟩ := vote_by_tick hrun hnc hy hT (hmv j) hj
  obtain ⟨x, fgDue, hg⟩ := hT
  obtain ⟨-, -, -, htj⟩ := tick_first_cut (A := goldilocksNode sp) (tr := tr) proposer dg y hg
  exact ⟨k, e, hv, hes, (hrun.time_mono hk).trans htj.le⟩

/-- `hmv` from any starts up to the vote permission: the start's own permission, kept along the
trace (`trace_mayVote`). -/
theorem mayVote_of_start {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n}
    (hy : y ∈ H) {s : Nat} (h₀ : AC.ACState.mayVote (ini y) s = true) :
    ∀ i, (tr.state y i).ac.mayVote s = true := fun i => by
  rw [← projAC_state hrun.toLocalRun hy i,
    AC.trace_mayVote (goldilocks_ac_projection_from hrun hnc).localRun hy i]
  exact h₀

/-- `hmv` on a stock run: `mayVote_of_start` at the initial starts, whose permission is
`fun _ => true`. -/
theorem mayVote_stock (hrun : GoldilocksRun proposer dg H tr) (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) (s : Nat) : ∀ i, (tr.state y i).ac.mayVote s = true :=
  mayVote_of_start hrun hnc hy rfl

/-- If every honest member of the slot-`s` committee is awake, joined and permitted to vote,
windowed forwarding makes the faulty participants of the actual update pool fewer than half of
its participants, given that every pool vote is signed by a member and fewer than half of the
committee is faulty. No head resolution is needed. -/
theorem honest_participants_window_before {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n}
    {a b : Time} {s : Nat}
    (hsync : AC.ServiceWindowBefore H (tr.HonestBlocks H) a b tr.projAC)
    (ha : a ≤ sp.ts s) {X : Fin sp.n} (hX : X ∈ H) {i₀ : Nat}
    {ℓX : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC X i₀ s ℓX)
    (hib : tr.time i₀ ≤ b)
    (hready : ∀ y ∈ H, tr.awake y (sp.ts s + sp.Δ) ∧ tr.JoinedAt y (sp.ts s + sp.Δ))
    (hmv : ∀ y ∈ H, y ∈ K.committee s → ∀ i, (tr.state y i).ac.mayVote s = true)
    (hP : ∀ v ∈ (tr.projAC.state X i₀).pool s, v.val ∈ K.committee s)
    (hf : 2 * (K.committee s ∩ Hᶜ).ncard < (K.committee s).ncard) :
    2 * (Hᶜ ∩ AC.voters {v | v ∈ (tr.projAC.state X i₀).pool s}).ncard <
      (AC.voters {v | v ∈ (tr.projAC.state X i₀).pool s}).ncard := by
  set V := AC.voters {v | v ∈ (tr.projAC.state X i₀).pool s}
  have hVK : V ⊆ K.committee s := by
    rintro w ⟨v, hv, rfl⟩
    exact hP v hv
  have hsub : K.committee s ∩ H ⊆ V ∩ H := fun y hy =>
    have ⟨_, _, hv, hes, hk⟩ := vote_of_awake_joined hrun hnc hy.2 (hmv y hy.2 hy.1)
      (hready y hy.2).1 (hready y hy.2).2
    ⟨Growing.SleepyKernel.participant_of_vote (goldilocks_ac_projection_from hrun hnc).localRun
      hsync ha hX hu hib hy.2 hv hes hk, hy.2⟩
  have hfV : Hᶜ ∩ V ⊆ K.committee s ∩ Hᶜ := fun w hw => ⟨hVK hw.2, hw.1⟩
  have hcount := Set.ncard_le_ncard hsub
  have hcountF := Set.ncard_le_ncard hfV
  have hsplitK := Set.ncard_inter_add_ncard_sdiff_eq_ncard (K.committee s) H (Set.toFinite _)
  have hsplitV := Set.ncard_inter_add_ncard_sdiff_eq_ncard V H (Set.toFinite _)
  rw [Set.sdiff_eq_compl_inter] at hsplitK hsplitV
  rw [Set.inter_comm Hᶜ] at hsplitK
  omega

end Consensus.Goldilocks.Compose

end
