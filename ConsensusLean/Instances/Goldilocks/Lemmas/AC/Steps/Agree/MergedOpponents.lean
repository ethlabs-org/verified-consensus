module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import Mathlib.Tactic.Ring

public section

/-! # Goldilocks AC: the proposal's view and a merged view give the same opponents

The view step of A1.1, over two frames and two states. The proposal's view is the slot-`s` pool
of a state `A` (every vote stamped, `hpool`), with its resolved votes as support; the merged view
of slot `s + 1` at a read point `R` is `R`'s slot-`s` votes held before the freeze `t_s + 3Δ`
and the counted declared head votes of the only slot-`(s+1)` block `P` of the voter's tree
(`hblk`), whose payload is the proposal's view. What the run provides enters as premises: every
early vote of `R` is in `A`'s pool or makes its validator an equivocator there (`hstar`), every
vote of `A`'s pool should be counted at `R` (`hcount`: `R` holds it or a pair of its validator,
the exact-or-pair condition at the cast), a pooled vote whose head is a
block of the proposer's tree of slot at most the vote's is resolved there (`hres`), and the two
trees hold the same blocks of slot at most `s`. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}

/-- Ancestry below a block of slot at most `s` only reads the blocks of slot at most `s`. -/
private theorem anc_of_slot_le {S S' : Set (Blk sp.n FGP)} (hS : Coherent S) {s : Nat}
    (heq : {X | X ∈ S ∧ X.slot ≤ s} = {X | X ∈ S' ∧ X.slot ≤ s}) {X Y : Blk sp.n FGP}
    (h : Anc S X Y) (hY : Y.slot ≤ s) : Anc S' X Y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail Z Y _ hZY ih =>
    have hlt := hS.2 _ hZY.1 _ hZY.2.1 hZY.2.2
    have hZ : Z ∈ {X | X ∈ S' ∧ X.slot ≤ s} := by rw [← heq]; exact ⟨hZY.1, by omega⟩
    have hY' : Y ∈ {X | X ∈ S' ∧ X.slot ≤ s} := by rw [← heq]; exact ⟨hZY.2.1, hY⟩
    exact (ih (by omega)).tail ⟨hZ.1, hY'.1, hZY.2.2⟩

private theorem compatible_of_slot_le {S S' : Set (Blk sp.n FGP)} (hS : Coherent S) {s : Nat}
    (heq : {X | X ∈ S ∧ X.slot ≤ s} = {X | X ∈ S' ∧ X.slot ≤ s}) {X Y : Blk sp.n FGP}
    (hX : X.slot ≤ s) (hY : Y.slot ≤ s) (h : Compatible S X Y) : Compatible S' X Y :=
  h.imp (fun h => anc_of_slot_le hS heq h hY) fun h => anc_of_slot_le hS heq h hX

/-- A block of slot at most `s` and its conflict with another one pass between two trees that hold
the same blocks of slot at most `s`. -/
private theorem conflict_of_slot_le {S S' : Set (Blk sp.n FGP)} (hS' : Coherent S') {s : Nat}
    (heq : {X | X ∈ S ∧ X.slot ≤ s} = {X | X ∈ S' ∧ X.slot ≤ s}) {X Y : Blk sp.n FGP}
    (hXS : X ∈ S) (hX : X.slot ≤ s) (hY : Y.slot ≤ s) (h : ¬ Compatible S X Y) :
    X ∈ S' ∧ ¬ Compatible S' X Y :=
  ⟨((Set.ext_iff.1 heq X).1 ⟨hXS, hX⟩).1,
    fun h' => h (compatible_of_slot_le hS' heq.symm hX hY h')⟩

/-- A resolved vote has its head in the tree, of slot at most the vote's. -/
private theorem resolved_head {A : ACState sp.n} {Φ : Frm sp.n FGP} {v : Vote sp.n}
    (h : resolutionTime A Φ v ≠ ⊤) : ∃ Hd ∈ Φ.tree, Hd.root = v.head ∧ Hd.slot ≤ v.slot :=
  (resolutionTime_elim (lt_top_iff_ne_top.mpr h)).1

theorem mem_voteViewList_fst {A : ACState sp.n} {Φ : Frm sp.n FGP} {s : Nat}
    {c : ETime} {v : Vote sp.n} :
    v ∈ (voteViewList A Φ (s : Int) c).1 ↔ v ∈ A.pool s ∧ A.voteStamp v < c := by
  simp [voteViewList]

theorem mem_voteViewList_snd {A : ACState sp.n} {Φ : Frm sp.n FGP} {s : Nat}
    {c : ETime} {v : Vote sp.n} :
    v ∈ (voteViewList A Φ (s : Int) c).2 ↔
      (v ∈ A.pool s ∧ A.voteStamp v < c) ∧ resolutionTime A Φ v < c := by
  simp [voteViewList]
  tauto

/-- **The votes of the merged view are the pool's, or make their validator an equivocator
there**: the early votes of the read point `R` are by `hstar`, and the votes of the only
slot-`(s+1)` block `P` of the tree are the slot-`s` votes of `A`'s pool. -/
theorem merged_votes_of_early {A R : ACState sp.n} {Φp Φy : Frm sp.n FGP} {s : Nat}
    {P : Blk sp.n FGP} (hPv : declaredHeadVotes P = (voteViewList A Φp (s : Int) ⊤).1)
    (hblk : ∀ X ∈ Φy.tree, X.slot = s + 1 → X = P)
    (hstar : ∀ x ∈ R.pool s, R.voteStamp x < ETime.of (sp.ts s + 3 * sp.Δ) →
      x ∈ A.pool s ∨ x.val ∈ equivocators {w | w ∈ A.pool s}) :
    ∀ v ∈ (mergedVoteView sp R Φy (s + 1)).votes,
      v ∈ A.pool s ∨ v.val ∈ equivocators {w | w ∈ A.pool s} := by
  have hcast : ((s + 1 : Nat) : Int) - 1 = (s : Int) := by push_cast; ring
  rintro v (hv | ⟨X, ⟨hX, hXs, -⟩, hv⟩)
  · change v ∈ (voteViewList _ _ _ _).1 at hv
    rw [hcast, mem_voteViewList_fst] at hv
    exact hstar v hv.1 (by simpa [freeze, hcast] using hv.2)
  · rw [hblk X hX hXs] at hv
    exact Or.inl (mem_voteViewList_fst.1 (hPv ▸ hv.1)).1

/-- The voter's opponents are among the proposer's, without requiring declared-vote backing. -/
theorem opponents_subset_of_merged {A R : ACState sp.n} {Φp Φy : Frm sp.n FGP} {s : Nat}
    {P B : Blk sp.n FGP} (hΦp : FrameOK Φp) (hΦy : FrameOK Φy)
    (heq : {X | X ∈ Φp.tree ∧ X.slot ≤ s} = {X | X ∈ Φy.tree ∧ X.slot ≤ s})
    (hPv : declaredHeadVotes P = (voteViewList A Φp (s : Int) ⊤).1)
    (hPsup : declaredSupportVotes P = (voteViewList A Φp (s : Int) ⊤).2)
    (hblk : ∀ X ∈ Φy.tree, X.slot = s + 1 → X = P)
    (hpool : ∀ w ∈ A.pool s, A.voteStamp w < ⊤)
    (hres : ∀ x ∈ A.pool s, ∀ Hd ∈ Φp.tree, Hd.root = x.head → Hd.slot ≤ x.slot →
      resolutionTime A Φp x ≠ ⊤)
    (hstar : ∀ x ∈ R.pool s, R.voteStamp x < ETime.of (sp.ts s + 3 * sp.Δ) →
      x ∈ A.pool s ∨ x.val ∈ equivocators {w | w ∈ A.pool s})
    (hBs : B.slot ≤ s) :
    opponents sp Φy (mergedVoteView sp R Φy (s + 1)) s B ⊆
      opponents sp Φp (View.ofLists (voteViewList A Φp (s : Int) ⊤)) s B := by
  have hcast : ((s + 1 : Nat) : Int) - 1 = (s : Int) := by push_cast; ring
  have hset : {w | w ∈ (voteViewList A Φp (s : Int) ⊤).1} = {w | w ∈ A.pool s} :=
    Set.ext fun w => mem_voteViewList_fst.trans ⟨And.left, fun h => ⟨h, hpool w h⟩⟩
  change _ ⊆ opponents sp Φp ⟨{w | w ∈ (voteViewList _ _ _ _).1}, _⟩ s B
  rw [hset]
  rintro w (hw | ⟨x, hx, rfl, hxs, Hd, hHd, hHdr, hnc⟩)
  · exact Or.inl (equivocators_subset_of_backed (Q := {w | w ∈ A.pool s})
      (merged_votes_of_early hPv hblk hstar) hw)
  rcases hx with hx | ⟨X, ⟨hX, hXs, -⟩, hx, -, Hd', hHd', hHd'r, hHd's⟩
  · -- an early support vote of the voter
    change x ∈ (voteViewList _ _ _ _).2 at hx
    rw [hcast, mem_voteViewList_snd] at hx
    obtain ⟨⟨hxp, hxt⟩, hrt⟩ := hx
    obtain ⟨Hd', hHd', hHd'r, hHd's⟩ :=
      resolved_head (hrt.trans (WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _))).ne
    obtain rfl : Hd' = Hd := hΦy.coherent.1 hHd' hHd (hHd'r.trans hHdr.symm)
    obtain ⟨hHdp, hnc⟩ := conflict_of_slot_le hΦp.coherent heq.symm hHd (by omega) hBs hnc
    -- the proposer holds it, resolved, or it is an equivocator's
    exact (hstar x hxp (by simpa [freeze, hcast] using hxt)).symm.imp id fun hxP =>
      ⟨x, mem_voteViewList_snd.2 ⟨⟨hxP, hpool x hxP⟩,
        lt_top_iff_ne_top.2 (hres x hxP Hd' hHdp hHdr hHd's)⟩, rfl, hxs, Hd', hHdp, hHdr, hnc⟩
  · -- a support entry of the proposal
    rw [hblk X hX hXs] at hx
    obtain rfl : Hd' = Hd := hΦy.coherent.1 hHd' hHd (hHd'r.trans hHdr.symm)
    obtain ⟨hHdp, hnc⟩ := conflict_of_slot_le hΦp.coherent heq.symm hHd (by omega) hBs hnc
    exact Or.inr ⟨x, hPsup ▸ hx, rfl, hxs, Hd', hHdp, hHdr, hnc⟩

/-- **The proposal's view and the merged view give the same opponents** to every block `B` of
slot at most `s`, when the proposer's tree (of `Φp`) and the voter's tree (of `Φy`) hold the
same blocks of slot at most `s`, `P ∈ Φy.tree` (slot `s + 1`, the only one there) carries the
proposal's view as its payload, and the premises `hpool`, `hres`, `hstar`, `hcount` hold. -/
theorem opponents_eq_of_merged {A R : ACState sp.n} {Φp Φy : Frm sp.n FGP} {s : Nat}
    {P B : Blk sp.n FGP} (hΦp : FrameOK Φp) (hΦy : FrameOK Φy)
    (heq : {X | X ∈ Φp.tree ∧ X.slot ≤ s} = {X | X ∈ Φy.tree ∧ X.slot ≤ s})
    (hP : P ∈ Φy.tree) (hPs : P.slot = s + 1)
    (hPv : declaredHeadVotes P = (voteViewList A Φp (s : Int) ⊤).1)
    (hPsup : declaredSupportVotes P = (voteViewList A Φp (s : Int) ⊤).2)
    (hblk : ∀ X ∈ Φy.tree, X.slot = s + 1 → X = P)
    (hpool : ∀ w ∈ A.pool s, A.voteStamp w < ⊤)
    (hres : ∀ x ∈ A.pool s, ∀ Hd ∈ Φp.tree, Hd.root = x.head → Hd.slot ≤ x.slot →
      resolutionTime A Φp x ≠ ⊤)
    (hstar : ∀ x ∈ R.pool s, R.voteStamp x < ETime.of (sp.ts s + 3 * sp.Δ) →
      x ∈ A.pool s ∨ x.val ∈ equivocators {w | w ∈ A.pool s})
    (hcount : ∀ v ∈ A.pool s, ShouldCountDeclaredVote sp R v)
    (hBs : B.slot ≤ s) :
    opponents sp Φp (View.ofLists (voteViewList A Φp (s : Int) ⊤)) s B =
      opponents sp Φy (mergedVoteView sp R Φy (s + 1)) s B := by
  refine Set.Subset.antisymm ?_
    (opponents_subset_of_merged hΦp hΦy heq hPv hPsup hblk hpool hres hstar hBs)
  rintro w (⟨a, ha, b, hb, hab, rfl, hbv⟩ | ⟨x, hx, rfl, hxs, Hd, hHd, hHdr, hnc⟩)
  · have hm (v) (hv : v ∈ (voteViewList A Φp (s : Int) ⊤).1) :
        v ∈ (mergedVoteView sp R Φy (s + 1)).votes :=
      Or.inr ⟨P, ⟨hP, hPs, hblk⟩, hPv ▸ hv, hcount v (mem_voteViewList_fst.1 hv).1⟩
    exact Or.inl ⟨a, hm a ha, b, hm b hb, hab, rfl, hbv⟩
  · obtain ⟨hxA, hrt⟩ := mem_voteViewList_snd.1 hx
    obtain ⟨Hd', hHd', hHd'r, hHd's⟩ := resolved_head hrt.ne
    obtain rfl : Hd' = Hd := hΦp.coherent.1 hHd' hHd (hHd'r.trans hHdr.symm)
    obtain ⟨hHdy, hnc⟩ := conflict_of_slot_le hΦy.coherent heq hHd (by omega) hBs hnc
    exact Or.inr ⟨x, Or.inr ⟨P, ⟨hP, hPs, hblk⟩, hPsup ▸ hx,
      ⟨hPv ▸ List.mem_of_mem_filter hx, hcount x hxA.1⟩, Hd', hHdy, hHdr, by omega⟩, rfl, hxs,
      Hd', hHdy, hHdr, hnc⟩

end Consensus.Goldilocks.AC

end
