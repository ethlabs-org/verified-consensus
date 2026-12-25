module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.SideCount
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts

public section

/-! # Goldilocks AC: what a result carries to a voter (A1.8 (c), (d))

For an update result `C` of an honest `X` in slot `s` with counted votes `CV`, and an honest
`y`'s slot-`(s+1)` vote with `Carry_y(s, ·, C)` and the writer-pool condition (d):
* the merged view takes declared support from its counted declarations;
* the validators of `CV` are supporters of `C` in `y`'s merged view: `y` holds each counted vote
  (two other votes of a validator would be in `X`'s pool by (d) and make it an equivocator
  there), received and resolved before the vote freeze (its head accepted before
  `t_s + 3Δ`, in `y`'s tree since it extends `C`), and none of them equivocates at `y` (by (d),
  again);
* the merged view's voters are participants at `X` (by (d));
* the counted validators are a strict majority of `X`'s participants (`get_confirmation`). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → ACState sp.n}

theorem mem_admitVote_pool {A : ACState sp.n} {t : Time} {v x : Vote sp.n} {σ : Nat}
    (h : x ∈ A.pool σ) : x ∈ (admitVote sp A t v).pool σ :=
  (grows_admitVote A t v).mem h

/-- **A vote branch's call keeps its read point's pools**: it leaves the read point, or the read
point with the own vote admitted and the optimistic check run. -/
theorem pool_post_of_voteBranchAt
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {R : ACState sp.n}
    (hb : VoteBranchAt tr y i ℓ R) {σ : Nat} {v : Vote sp.n} (hv : v ∈ R.pool σ) :
    v ∈ (tr.post i).pool σ := by
  rcases post_of_voteBranchAt hr hy hb with ⟨-, -, hpost⟩ | ⟨-, e, -, -, -, -, hpost⟩
  · rw [hpost]
    exact hv
  · rw [hpost, optimistic_pool_eq]
    exact mem_admitVote_pool hv

/-- `merged_vote_slot` at a vote branch, from starts up to the vote
permission: every vote of the read point's merged view of slot `s + 1` has slot `s`. -/
theorem merged_vote_slot_branch
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {R : ACState sp.n}
    (hb : VoteBranchAt tr y i ℓ R) {s : Nat} :
    ∀ v ∈ (mergedVoteView sp R ℓ.frame (s + 1)).votes, v.slot = s := by
  rintro v (hv | ⟨B, hB, hBs, hv, -⟩)
  · have hv : v ∈ R.pool s := by simpa using (List.mem_filter.1 hv).1
    exact state_pool_slot sp hr hini hy (i + 1) s v
      (state_succ_of_call hb.callAt ▸ pool_post_of_voteBranchAt hr hy hb hv)
  · have := (frame_validPayload sp hr hy hb.callAt B hB).1 v hv
    exact Nat.succ_injective (this.trans hBs)

/-- Every vote of an honest voter's merged view of slot `s + 1` has slot `s`, from starts up to the
vote permission. -/
theorem merged_vote_slot
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) {s : Nat} :
    ∀ v ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s :=
  merged_vote_slot_branch hr hini hy (voteBranchAt_of_castAt hr hy hc)

/-- Support is drawn from counted votes, even before specializing to a run. -/
theorem merged_support_subset {A : ACState sp.n} {Φ : Frm sp.n FGP} {σ : Nat} :
    (mergedVoteView sp A Φ σ).support ⊆ (mergedVoteView sp A Φ σ).votes := by
  rintro v (hv | ⟨B, hB, hBs, -, hc', -⟩)
  · exact Or.inl (List.mem_of_mem_filter hv)
  · exact Or.inr ⟨B, hB, hBs, hc'⟩

/-- The validators counted for an update result are a strict majority of the update's
participants. -/
theorem result_majority {X : Fin sp.n} {i₀ s : Nat} {C : Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (hres : ResultAt tr X i₀ s C CV) :
    (voters {v | v ∈ (tr.state X i₀).pool s}).ncard < 2 * {w | ∃ v ∈ CV, v.val = w}.ncard := by
  obtain ⟨ℓ, -, hC, rfl⟩ := hres
  have hmaj := ((deepest_mem hC).1).2.2
  refine lt_of_lt_of_le hmaj (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_))
  rintro w ⟨hw, x, ⟨hx, hres⟩, hval, -, hanc⟩
  exact ⟨x, ⟨hx, hval ▸ hw, hres, hanc⟩, hval⟩

/-- Under the writer-pool condition (d), the voters of `y`'s merged view are participants at `X`,
from starts up to the vote permission. -/
theorem merged_voters_subset
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) {s : Nat} {P : List (Vote sp.n)}
    (hd : ∀ v ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ P ∨ v.val ∈ equivocators {w | w ∈ P}) :
    voters (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes ⊆ voters {v | v ∈ P} := by
  rintro w ⟨v, hv, rfl⟩
  exact voter_of_backed (hd v hv (merged_vote_slot hr hini hy hc v hv))

/-- In a well-formed frame, `lookup` finds every block of the tree by its root. -/
theorem lookup_of_mem {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {B : Blk sp.n FGP}
    (hB : B ∈ Φ.tree) : lookup Φ B.root = some B := by
  cases h : lookup Φ B.root with
  | none => exact absurd ⟨B, hB, rfl⟩ (lookup_eq_none h)
  | some B' =>
    obtain ⟨hB', hr⟩ := lookup_eq_some h
    exact congrArg some (hΦ.coherent.1 hB' hB hr)

/-- **The read point of a vote branch has the block stamps of the state before its call**,
except for the block that an `on_block` call receives. -/
private theorem readPoint_blockStamp_branch
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {R : ACState sp.n} (hb : VoteBranchAt tr y i ℓ R) {r : Nat}
    (hrB : ∀ B, ℓ.call = .block B → r ≠ B.root) :
    R.blockStamp r = (tr.state y i).blockStamp r := by
  obtain ⟨rfl, -⟩ := voteBranchAt_input hr hy hb
  rw [votePoint_blockStamp]
  generalize tr.state y i = A
  revert hrB
  cases ℓ.call with
  | message m =>
    intro _
    rw [optimistic_blockStamp, admitVote_blockStamp]
  | block B =>
    intro hrB
    rw [optimistic_blockStamp]
    exact Function.update_of_ne (hrB B rfl) _ _
  | _ => exact fun _ => rfl

/-- **A carried vote is a supporter at a vote branch.** A slot-`s` vote that an honest node taking
the vote branch of slot `s + 1` holds at the branch's read point `R`, received before the vote
freeze `t_s + 3Δ`, whose head (of slot at most `s`) extends a block `C` of the node's tree and was
accepted by the node before the freeze, and whose validator does not equivocate in `R`'s merged
view, makes that validator a supporter of `C` there (the head is still in the node's tree, and the
vote is resolved before the freeze: the node is joined, so its restarts were before `t_s`). The node
need not be able to vote in the slot. From starts up to the vote permission.
-/
theorem carried_supporter_branch
    (hrun : ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {R : ACState sp.n} (hb : VoteBranchAt tr y i ℓ R)
    {s : Nat} (hs : sp.slot (tr.time i) = s + 1) {C : Blk sp.n FGP} (hC : C ∈ ℓ.frame.tree)
    {v : Vote sp.n} (hvs : v.slot = s) (hheld : HeldBefore R v (sp.ts s + 3 * sp.Δ))
    (hhead : ∃ Hv ∈ U, Hv.root = v.head ∧ Hv.slot ≤ s ∧ Anc U C Hv ∧
      AcceptedBefore tr y Hv (sp.ts s + 3 * sp.Δ))
    (hneq : v.val ∉ equivocators (mergedVoteView sp R ℓ.frame (s + 1)).votes) :
    v.val ∈ supporters ℓ.frame (mergedVoteView sp R ℓ.frame (s + 1)) s C := by
  have hr := hrun.localRun
  have hU := hr.coherent
  have hc := hb.callAt
  obtain ⟨Hv, hHvU, hHvr, hHvs, hCHv, hacc⟩ := hhead
  obtain ⟨hΦ, hΦU⟩ := frameIn_of_callAt hr hy hc
  obtain ⟨-, hjoin, -⟩ := voteBranchAt_spec hr hy hb
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  -- the vote is cast after the freeze `t_s + 3Δ`
  have hT : sp.ts s + 3 * sp.Δ < tr.time i := by
    have h := (ts_le_iff_le_slot sp (hr.time_nonneg i) ((s : Int) + 1)).2
      (by rw [hs]; push_cast; rfl)
    simp only [ACParams.ts] at h ⊢
    linarith
  -- the head is in the voter's tree
  have hF : Anc U ℓ.frame.F Hv := ((hΦ.rooted.2 C hC).mono hΦU).trans hCHv
  have hHvt : Hv ∈ ℓ.frame.tree := by
    rcases hacc with hg | ⟨k, hk, hkt⟩
    · obtain ⟨G, hGU, hGr, hGp⟩ := genesis_mem_of_call sp hr hy _ _ hc
      obtain rfl : Hv = G := hU.1 hHvU hGU (hg.trans hGr.symm)
      obtain h | ⟨c, -, hcp⟩ := (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hF
      · exact h ▸ hΦ.rooted.1
      · exact absurd (hcp.2.2.symm.trans hGp) (Option.some_ne_none _)
    · exact mem_tree_of_acceptAt sp hr hy hk
        (le_of_not_ge fun h => (hr.time_mono h).not_gt (hkt.trans hT)) hc hF
  -- the voter's restarts were before `t_s`
  have hjp : joined sp (tr.post i) (tr.time i) := by
    unfold joined at hjoin ⊢
    rcases post_of_voteBranchAt hr hy hb with ⟨-, -, hpost⟩ | ⟨-, e, -, -, -, -, hpost⟩
    · rwa [hpost]
    · rwa [hpost, (optimistic_keeps _ _ _).2, admitVote_restartTime]
  have hrs : ∀ k ≤ i, tr.RestartAt y k → tr.time k < sp.ts s + 3 * sp.Δ := by
    intro k hk hrk
    have h := (joined_awake sp FGP H U tr hr y hy i ℓ hc hjp).2 k hk hrk
    rw [hs, Nat.cast_succ, add_sub_cancel_right] at h
    linarith
  -- the head is not the block that this very call receives: it was accepted before
  have hne : ∀ B, ℓ.call = .block B → v.head ≠ B.root := by
    intro B₀ hcall hB
    have ha : tr.AcceptAt y i B₀ := ⟨ℓ, hc, hcall⟩
    obtain rfl : B₀ = Hv :=
      hU.1 (hΦU ((accept_new sp hr hy ha).1 ℓ hc)) hHvU (hB.symm.trans hHvr.symm)
    rcases hacc with hg | ⟨k, hk, hkt⟩
    · exact accept_ne_genesis sp hr hy ha hg
    · obtain rfl := accept_unique sp hr hy hk ha
      exact hT.not_gt hkt
  -- the vote is resolved before the freeze
  have hbs := blockStamp_lt_of_acceptedBefore sp hr hrun.vstart hy hc hHvt hacc hrs
    (Or.inl hT.le)
  rw [hHvr, ← readPoint_blockStamp_branch hr hy hb hne] at hbs
  have hfz : freeze sp (s + 1) = sp.ts s + 3 * sp.Δ := by simp [freeze]
  have hres : resolutionTime R ℓ.frame v < ETime.of (freeze sp (s + 1)) :=
    (resolutionTime_lt_iff hΦ).2 ⟨⟨Hv, hHvt, hHvr, hHvs.trans_eq hvs.symm⟩, hfz ▸ hheld.2,
      hfz ▸ (hHvr ▸ hbs)⟩
  refine ⟨hneq, v, Or.inl ?_, rfl, by simp [hvs], Hv, hHvt, hHvr,
    ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hC hCHv hHvt⟩
  refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨?_, ?_⟩, by simpa using hres⟩
  · simpa [hvs] using hheld.1
  · simpa [hfz] using hheld.2

/-- **A carried vote is a supporter.** A slot-`s` vote that an honest voter of slot `s + 1` holds,
received before the vote freeze `t_s + 3Δ`, whose head (of slot at most `s`) extends a block `C` of
the voter's tree and was accepted by the voter before the freeze, and whose validator does not
equivocate in the voter's merged view, makes that validator a supporter of `C` there
(`carried_supporter_branch` at the cast's vote branch). From starts up to the vote permission. -/
theorem carried_supporter
    (hrun : ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hc : CastAt tr y i ℓ e) {s : Nat}
    (hs : e.msg.slot = s + 1) {C : Blk sp.n FGP} (hC : C ∈ ℓ.frame.tree) {v : Vote sp.n}
    (hvs : v.slot = s) (hheld : HeldBefore e.readPoint v (sp.ts s + 3 * sp.Δ))
    (hhead : ∃ Hv ∈ U, Hv.root = v.head ∧ Hv.slot ≤ s ∧ Anc U C Hv ∧
      AcceptedBefore tr y Hv (sp.ts s + 3 * sp.Δ))
    (hneq : v.val ∉ equivocators (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes) :
    v.val ∈ supporters ℓ.frame (mergedVoteView sp e.readPoint ℓ.frame (s + 1)) s C :=
  carried_supporter_branch hrun hy (voteBranchAt_of_castAt hrun.localRun hy hc)
    ((castAt_spec hrun.localRun hy hc).2.1.symm.trans hs) hC hvs hheld hhead hneq

/-- **A carried vote covers its validator.** The validator of a slot-`s` vote that `Carry_y` covers,
whose head (of slot at most `s`) extends a block `C` of the voter's tree, is a supporter of `C` in
the voter's merged view or an equivocator there (two other held votes of it, or a second vote beside
the held one). From starts up to the vote permission. -/
theorem carried_cover
    (hrun : ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hc : CastAt tr y i ℓ e) {s : Nat}
    (hs : e.msg.slot = s + 1) {C : Blk sp.n FGP} (hC : C ∈ ℓ.frame.tree) {CV : Set (Vote sp.n)}
    (hcarry : CarryAt tr U y i e s CV) {v : Vote sp.n} (hv : v ∈ CV) (hvs : v.slot = s)
    (hhead : ∃ Hv ∈ U, Hv.root = v.head ∧ Hv.slot ≤ s ∧ Anc U C Hv) :
    v.val ∈ supporters ℓ.frame (mergedVoteView sp e.readPoint ℓ.frame (s + 1)) s C ∪
      equivocators (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes := by
  have hU := hrun.localRun.coherent
  have hm : ∀ u, u.slot = s → HeldBefore e.readPoint u (sp.ts s + 3 * sp.Δ) →
      u ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes := by
    intro u hus hu
    refine Or.inl (List.mem_filter.2 ⟨?_, ?_⟩)
    · simpa [hus] using hu.1
    · simpa [freeze] using hu.2
  rcases hcarry.holds v hv with hheld | ⟨v₁, v₂, h12, -, -, hv₁, hv₂, hs₁, hs₂, hh₁, hh₂⟩
  · by_cases heq : v.val ∈ equivocators (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes
    · exact Or.inr heq
    obtain ⟨Hv, hHv, hHvr, hHvs, hCHv⟩ := hhead
    obtain ⟨Hv', hHv', hHv'r, hacc⟩ := hcarry.heads v hv
    obtain rfl : Hv' = Hv := hU.1 hHv' hHv (hHv'r.trans hHvr.symm)
    exact Or.inl (carried_supporter hrun hy hc hs hC hvs hheld
      ⟨Hv', hHv', hHv'r, hHvs, hCHv, hacc Hv' Relation.ReflTransGen.refl⟩ heq)
  · exact Or.inr ⟨v₁, hm v₁ hs₁ hh₁, v₂, hm v₂ hs₂ hh₂, h12, hv₁, hv₂⟩

end Consensus.Goldilocks.AC

end
