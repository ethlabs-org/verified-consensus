module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkEnd
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild

public section

/-! # Goldilocks Healing: a voter's walk along an actual proposal's walk

The proposer's walk of a slot-`s + 1` proposal call in its frame `Φp` runs from the duty start
`d.start` and stops at the duty head `d.head`, the parent of the actual proposal `P`. A voter of
slot `s + 1` with frame `Φy`, holding `P` viable, follows that walk. These steps read the two
frames, the proposer's walk and the agreement of the two vote views only, not the run or its
fault model; the suppliers of the run are premises:

* `suffix_best_of_proposal_walk`: above the voter's anchor, a best child of a block strictly on the
  proposer's walk stays the voter's best child, given competitor reflection into the proposer's
  viable tree and the transfer of viable heads from the voter's frame to the proposer's;
* `getHead_eq_of_proposal_path`: a voter whose walk passes a block of the proposer's walk, given
  that step and the stop at `d.head` with `P` as its only eligible child, ends at `P`;
* `anchor_on_proposal_path`: a voter anchor below `P` either is `P` or reaches, through the walk,
  a block of the proposer's walk, given that an anchor below `d.start` walks through `d.start`. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload)

variable {sp : ACParams}

/-- **A best child on the proposer's walk stays the voter's best child.** The proposer's walk in
`Φp` (call at `t_i`, slot `s + 1`, payload `pay`) runs from `d.start` and stops at `d.head`, the
parent of `P` (slot `s + 1`, viable in the voter's tree of `Φy`); both frames lie in a coherent
`U`, and the voter's merged view agrees with `pay` on equivocators, voters and the supporters of
every common block. For `X` on the walk strictly below `d.head`, above the voter's anchor, the
best eligible child `C` of `X` in `Φp` is the best eligible child of `X` in the voter's tree,
given

* `hrefl`: a child other than `P`, in the voter's tree, of a block of `Φp` above `Φp.F` is in
  `Φp`'s viable tree;
* `hviable`: a block of `Φp.tree` that is a viable head of `Φy` is a viable head of `Φp`.

`C` is below `d.head`, so it is in the voter's tree through `P`; when `X` is viable in `Φp` its
eligibility is a strict majority (`AC.isBest_transfer`), otherwise `X` is viable in neither frame
(`AC.isBest_transfer_low`). -/
theorem suffix_best_of_proposal_walk {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    (hU : Coherent U) {Φp Φy : AC.Frm sp.n (List (FG.Att sp.n))} (hΦp : FrameOK Φp)
    (hΦpU : Φp.tree ⊆ U) (hΦy : FrameOK Φy) (hΦyU : Φy.tree ⊆ U) {R : AC.ACState sp.n}
    {ti tj : Time} {s : Nat} (hslot : sp.slot ti = s + 1)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hwalk : d.start ∈ Φp.tree ∧ Φp.Anc Φp.F d.start ∧
      AC.WalkEnd (sp := sp) (Φp.viableTree Φp.tree)
        (AC.headScore sp Φp (AC.View.ofLists pay) ((sp.slot ti : Int) - 1))
        (AC.headEligible sp Φp ti (AC.View.ofLists pay) ((sp.slot ti : Int) - 1))
        d.start d.head)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPs : P.slot = s + 1)
    (hparent : P.parent = some d.head.root)
    (hPv : P ∈ Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)))
    (hv : AC.equivocators (AC.View.ofLists pay).votes =
        AC.equivocators (AC.mergedVoteView sp R Φy (s + 1)).votes ∧
      AC.voters (AC.View.ofLists pay).votes =
        AC.voters (AC.mergedVoteView sp R Φy (s + 1)).votes ∧
      ∀ X ∈ Φp.tree, X ∈ Φy.tree →
        AC.supporters Φp (AC.View.ofLists pay) s X =
          AC.supporters Φy (AC.mergedVoteView sp R Φy (s + 1)) s X)
    (hrefl : ∀ X B, X ∈ Φp.tree → Φp.Anc Φp.F X → B.parent = some X.root → B ≠ P →
      B ∈ Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)) → B ∈ Φp.viableTree Φp.tree)
    (hviable : ∀ X ∈ Φp.tree, X ∈ Φy.viableHeads → X ∈ Φp.viableHeads)
    {X C : AC.Blk sp.n (List (FG.Att sp.n))} (hstartX : Φp.Anc d.start X)
    (hXQ : Φp.Anc X d.head) (hne : X ≠ d.head)
    (hanchorX : Anc U (AC.getAnchor sp R Φy tj) X)
    (hC : AC.IsBest sp (AC.headScore sp Φp (AC.View.ofLists pay) s)
      {B | B ∈ Φp.viableTree Φp.tree ∧ B.parent = some X.root ∧
        AC.headEligible sp Φp ti (AC.View.ofLists pay) s B} C) :
    AC.IsBest sp (AC.headScore sp Φy (AC.mergedVoteView sp R Φy (s + 1)) s)
      {B | B ∈ Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)) ∧ B.parent = some X.root ∧
        AC.headEligible sp Φy tj (AC.mergedVoteView sp R Φy (s + 1)) s B} C := by
  obtain ⟨hst, hroot, hw⟩ := hwalk
  simp only [hslot, show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] at hw
  have hT : Φp.viableTree Φp.tree ⊆ Φp.tree := Frame.viableTree_subset
  have hQt : d.head ∈ Φp.tree := Compose.mem_of_anc_left (hw.anc hT hst) hst
  have hXt := AC.mem_of_anc hXQ hQt
  have hCQ : Φp.Anc C d.head := by
    obtain ⟨f, hgh, _⟩ := AC.walkEnd_iff.1 (hw.of_anc hΦp.coherent hT hstartX hXQ)
    rcases f with _ | f
    · exact (hne hgh).elim
    · rw [Nat.add_comm, AC.ghost_add, AC.ghost_succ_of_best 0 X hC] at hgh
      exact hgh ▸ AC.anc_ghost hT f (hT hC.1.1)
  have hPyt := (Frame.viableTree_subset hPv).1
  have hCP : Anc U C P := (hCQ.mono hΦpU).tail ⟨hΦpU hQt, hΦyU hPyt, hparent⟩
  have hXC : Anc U X C := .single ⟨hΦpU hXt, hΦpU (hT hC.1.1), hC.1.2.1⟩
  have hFX := ((AC.finalized_anc_getAnchor hΦy R tj).mono hΦyU).trans hanchorX
  have hCt := AC.frame_mem_of_between sp hU hΦy hΦyU hPyt hCP (hFX.trans hXC)
  have hCPy := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦy hΦyU hCt hCP hPyt
  obtain ⟨W, hW, hvW, hPW⟩ := Frame.viableTree_witness hPv
  have hCy : C ∈ Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)) :=
    Frame.mem_viableTree_iff.mpr ⟨⟨hCt, Or.inr ⟨P, hPyt, hPs, hCPy⟩⟩,
      ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦy hΦyU hΦy.rooted.1 (hFX.trans hXC) hCt,
      W, hW, hvW, hCPy.trans hPW⟩
  have hXy := AC.frame_mem_of_between sp hU hΦy hΦyU hCt hXC hFX
  have hsc := fun B hBp hBy =>
    (AC.headScore_congr sp (Φ := Φp) (Ψ := Φy) hv.1 (hv.2.2 B hBp hBy)).symm
  have hreflX : ∀ B ∈ Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)),
      B.parent = some X.root → B ∈ Φp.viableTree Φp.tree := by
    refine fun B hB hBX => hrefl X B hXt (hroot.trans hstartX) hBX (fun hBP => hne ?_) hB
    exact hΦp.coherent.1 hXt hQt (Option.some.inj (hBX.symm.trans (hBP ▸ hparent)))
  by_cases hXv : X ∈ Φp.viableHeads
  · have hCs : C.slot ≠ sp.slot ti := by
      have hle := (Anc.slot_le hΦp.coherent hCQ).1
      have hlt := hU.2 d.head (hΦpU hQt) P (hΦyU hPyt) hparent
      clear * - hle hlt hslot hPs; omega
    exact AC.isBest_transfer hXv hCs hv.2.1 hsc hT (fun _ h => h.1.1) hCy hreflX hC
  · refine AC.isBest_transfer_low (fun W hW hr => hXv ?_)
      (fun W hW hr => hXv (hviable X hXt ?_)) hsc hT (fun _ h => h.1.1) hCy hreflX hC
    · rwa [hΦp.coherent.1 (hΦp.viableHeads_subset hW) hXt hr] at hW
    · rwa [hΦy.coherent.1 (hΦy.viableHeads_subset hW) hXy hr] at hW

/-- **A voter on the proposer's walk ends at the proposal.** The proposer's walk in `Φp` (call at
`t_i`, slot `s + 1`) runs from `d.start` and stops at `d.head`. Let `X` be on it, with the voter's
walk in `Φy` passing `X` between its anchor and its head. If every best child on the proposer's
walk strictly below `d.head` and above the voter's anchor is the voter's best child (`hsuffix`),
and at `d.head` the voter's only eligible child is `P`, which has no best eligible child
(`hstep`, `hstop`), then the voter's head is `P` (`AC.ghost_follow`). -/
theorem getHead_eq_of_proposal_path {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    {Φp Φy : AC.Frm sp.n (List (FG.Att sp.n))} (hΦp : FrameOK Φp) (hΦpU : Φp.tree ⊆ U)
    (hΦy : FrameOK Φy) (hΦyU : Φy.tree ⊆ U) {R : AC.ACState sp.n} {ti tj : Time} {s : Nat}
    (hslot : sp.slot ti = s + 1)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hwalk : d.start ∈ Φp.tree ∧ Φp.Anc Φp.F d.start ∧
      AC.WalkEnd (sp := sp) (Φp.viableTree Φp.tree)
        (AC.headScore sp Φp (AC.View.ofLists pay) ((sp.slot ti : Int) - 1))
        (AC.headEligible sp Φp ti (AC.View.ofLists pay) ((sp.slot ti : Int) - 1))
        d.start d.head)
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hsuffix : ∀ X C, Φp.Anc d.start X → Φp.Anc X d.head → X ≠ d.head →
      Anc U (AC.getAnchor sp R Φy tj) X →
      AC.IsBest sp (AC.headScore sp Φp (AC.View.ofLists pay) s)
        {B | B ∈ Φp.viableTree Φp.tree ∧ B.parent = some X.root ∧
          AC.headEligible sp Φp ti (AC.View.ofLists pay) s B} C →
      AC.IsBest sp (AC.headScore sp Φy (AC.mergedVoteView sp R Φy (s + 1)) s)
        {B | B ∈ Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)) ∧ B.parent = some X.root ∧
          AC.headEligible sp Φy tj (AC.mergedVoteView sp R Φy (s + 1)) s B} C)
    (hstep : P ∈ {B | B ∈ Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)) ∧
        B.parent = some d.head.root ∧ AC.headEligible sp Φy tj
          (AC.mergedVoteView sp R Φy (s + 1)) s B} ∧
      ∀ B ∈ {B | B ∈ Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)) ∧
        B.parent = some d.head.root ∧ AC.headEligible sp Φy tj
          (AC.mergedVoteView sp R Φy (s + 1)) s B}, B = P)
    (hstop : ¬ ∃ C, AC.IsBest sp
      (AC.headScore sp Φy (AC.mergedVoteView sp R Φy (s + 1)) s)
      {B | B ∈ Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)) ∧
        B.parent = some P.root ∧ AC.headEligible sp Φy tj
          (AC.mergedVoteView sp R Φy (s + 1)) s B} C)
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hstartX : Φp.Anc d.start X)
    (hXQ : Φp.Anc X d.head) (haX : Φy.Anc (AC.getAnchor sp R Φy tj) X)
    (hXE : Φy.Anc X (AC.getHead sp R Φy tj
      (Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)))
      (AC.mergedVoteView sp R Φy (s + 1)) s)) :
    AC.getHead sp R Φy tj (Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)))
      (AC.mergedVoteView sp R Φy (s + 1)) s = P := by
  obtain ⟨hst, -, hw⟩ := hwalk
  simp only [hslot, show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] at hw
  have hTp : Φp.viableTree Φp.tree ⊆ Φp.tree := fun _ h => h.1
  have hTy : Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)) ⊆ Φy.tree := fun _ h => h.1.1
  have hQt : d.head ∈ Φp.tree := Compose.mem_of_anc_left (hw.anc hTp hst) hst
  have hXt := AC.mem_of_anc hXQ hQt
  obtain ⟨f, hgh, hstopQ⟩ := AC.walkEnd_iff.1 (hw.of_anc hΦp.coherent hTp hstartX hXQ)
  have hfollow := AC.ghost_follow f X hgh hstopQ (fun m hm hne C hC => by
    have hXm := AC.anc_ghost (score := AC.headScore sp Φp (AC.View.ofLists pay) s)
      (eligible := AC.headEligible sp Φp ti (AC.View.ofLists pay) s) hTp m hXt
    refine hsuffix _ C (hstartX.trans hXm) ?_ hne ((haX.mono hΦyU).trans (hXm.mono hΦpU)) hC
    have hend := hgh
    rw [← Nat.add_sub_cancel' hm.le, AC.ghost_add] at hend
    conv_rhs => rw [← hend]
    exact AC.anc_ghost hTp _ (Compose.mem_of_anc_left hXm hXt)) hstep hstop
  rw [AC.getHead_eq_ghost] at hXE ⊢
  exact ((AC.walkEnd_ghost hΦy.coherent hTy (hΦy.finite.subset hTy)
    (Set.ncard_le_ncard hTy hΦy.finite) _).of_anc hΦy.coherent hTy haX hXE).unique
    (AC.walkEnd_iff.2 ⟨f + 1, hfollow, hstop⟩)

/-- **A voter anchor below the proposal reaches the proposer's walk.** The proposer's walk in
`Φp` runs from `d.start` (above `Φp.F`) to `d.head`, the parent of `P ∈ Φy.tree`; both frames
lie in a coherent `U`. If the voter's anchor is below `P` in `U`, then either it is `P`, or some
`X` on the proposer's walk lies on the voter's walk between its anchor and its head: `d.start`
when the anchor is below it (given `hprefix`), the anchor itself otherwise. -/
theorem anchor_on_proposal_path {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    (hU : Coherent U) {Φp Φy : AC.Frm sp.n (List (FG.Att sp.n))} (hΦp : FrameOK Φp)
    (hΦpU : Φp.tree ⊆ U) (hΦy : FrameOK Φy) (hΦyU : Φy.tree ⊆ U) {R : AC.ACState sp.n}
    {ti tj : Time} {s : Nat}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hwalk : d.start ∈ Φp.tree ∧ Φp.Anc Φp.F d.start ∧
      AC.WalkEnd (sp := sp) (Φp.viableTree Φp.tree)
        (AC.headScore sp Φp (AC.View.ofLists pay) ((sp.slot ti : Int) - 1))
        (AC.headEligible sp Φp ti (AC.View.ofLists pay) ((sp.slot ti : Int) - 1))
        d.start d.head)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPy : P ∈ Φy.tree)
    (hparent : P.parent = some d.head.root) (haP : Anc U (AC.getAnchor sp R Φy tj) P)
    (hprefix : Φy.Anc (AC.getAnchor sp R Φy tj) d.start →
      Φy.Anc d.start (AC.getHead sp R Φy tj (Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)))
        (AC.mergedVoteView sp R Φy (s + 1)) s)) :
    AC.getAnchor sp R Φy tj = P ∨ ∃ X, Φp.Anc d.start X ∧ Φp.Anc X d.head ∧
      Φy.Anc (AC.getAnchor sp R Φy tj) X ∧
      Φy.Anc X (AC.getHead sp R Φy tj (Φy.viableTree (AC.voterBlockTree sp R Φy (s + 1)))
        (AC.mergedVoteView sp R Φy (s + 1)) s) := by
  obtain ⟨hst, hroot, hw⟩ := hwalk
  have hstartQ := hw.anc (fun X hX => hX.1) hst
  have hQt : d.head ∈ Φp.tree := Compose.mem_of_anc_left hstartQ hst
  have hQP : Anc U d.head P := .single ⟨hΦpU hQt, hΦyU hPy, hparent⟩
  set A := AC.getAnchor sp R Φy tj
  have hAt : A ∈ Φy.tree := Compose.anchor_tree hΦy R tj
  refine or_iff_not_imp_left.2 fun he => ?_
  have hAQ : Anc U A d.head := Compose.anc_parent hU haP he hparent (hΦpU hQt)
  rcases Anc.total hU hAQ (Anc.mono hΦpU hstartQ) with hAS | hSA
  · have hSt := AC.frame_mem_of_between sp hU hΦy hΦyU hPy
      ((Anc.mono hΦpU hstartQ).trans hQP)
      ((Anc.mono hΦyU (AC.fcRoot_anc_getAnchor hΦy R tj)).trans hAS)
    have hASf := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦy hΦyU hAt hAS hSt
    exact ⟨d.start, .refl, hstartQ, hASf, hprefix hASf⟩
  · have hApt := AC.frame_mem_of_between sp hU hΦp hΦpU hQt hAQ
      ((Anc.mono hΦpU hroot).trans hSA)
    refine ⟨A, ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦp hΦpU hst hSA hApt,
      ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦp hΦpU hApt hAQ hQt, .refl, ?_⟩
    rw [AC.getHead_eq_ghost]
    exact AC.anc_ghost (fun X hX => hX.1.1) _ hAt

end Consensus.Goldilocks.Healing

end
