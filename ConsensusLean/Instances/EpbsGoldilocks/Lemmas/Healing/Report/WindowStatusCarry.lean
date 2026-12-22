module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportFollow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Status-bearing fast-lock provenance in a frame window -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- When a non-pending source is strictly below the floor, its comparison with a window
seed above the floor has only one possible direction. The refined path to the seed
therefore already passed the floor's PENDING node. -/
theorem olderFast_statusThroughFloor (hh : CleanRun r) {x : Node}
    {P F B : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = x.root)
    (hB : B ∈ HonestBlocks r) (hPF : P.slot < F.slot)
    (hFB : Anc (HonestBlocks r) F B) (hcmp : NodesComparable r x ⟨B.root, .pending⟩) :
    RunExtends r x ⟨F.root, .pending⟩ := by
  have hcoh := honestBlocks_coherent hh
  have hGeo {U W : Beacon (Fintype.card V)} (h : ParentIn (HonestBlocks r) U W) :
      U.slot < W.slot := hcoh.2 U h.1 W h.2.1 h.2.2
  rcases nodesComparable_iff.mp hcmp with h | h
  · obtain ⟨G, hG, h⟩ := runExtends_iff.mp h
    exact ⟨G, hG, extends_through_pending (Φ := ⟨HonestBlocks r, G, ∅⟩)
      hcoh.1 hGeo h hP hPr hPF B hB rfl hFB⟩
  · obtain ⟨G, -, h⟩ := runExtends_iff.mp h
    obtain ⟨P', hP', hP'r, hBP⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hcoh.1 hB h
    have hEq : P' = P := hcoh.1 hP' hP (hP'r.trans hPr.symm)
    have hFP : Anc (HonestBlocks r) F P := hEq ▸ hFB.trans hBP
    exact (hPF.not_ge (hFP.slot_le hcoh).1).elim

/-- A source on the window-height line can itself be the frozen viable head for its status.
Only a FULL source needs the separate pre-freeze payload evidence. -/
theorem windowStatus_domain_at_viableHead [ep.Stock] {lo hi : Time} {M : Nat} {top : Prop}
    {J P : Beacon (Fintype.card V)} (hh : CleanRun r) (hW : FrameWindow r lo hi M top J)
    (hL : LineHeight r lo hi M top J P)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {v : V} {j k : Nat} {q : Tally (Fintype.card V)} {c : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) (hqe : q.emittedHead = some c)
    (hHon : r.2.point.HonestAt v (evtTime r j)) (hlo : lo ≤ evtTime r j) (hhi : evtTime r j ≤ hi)
    (hkj : k ≤ j) (hPk : P ∈ (Reads.atCut r v k).node.fg.tree)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r v j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) {status : Status} :
    let sp := Family.params (Reads.atCut r v j)
    let f := freeze sp (sp.slot q.time)
    r.2.cutTime k < f →
    (status = .full → ReadyPayload (eraseBlock P) A.holds A.sampled id ∧
      A.targetStamp ⟨P.root, .full⟩ < ETime.of f ∧
      AC.freshFullReady sp A q.frame (sp.slot q.time) ⟨P.root, .full⟩) →
    ∀ a d, (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → d ⟨P.root, status⟩ := by
  intro sp f hk hFull a d hd
  obtain ⟨p, -, hframe, hV⟩ := fgAtCast_of_frameWindow hh.1 hW hh hL hmargin hq hqe hHon hlo hhi
  have hP := (fgBeforeCall_tree_bounds (r := r) v j p).1 (fg_blocks_mono hh.1 v hkj hPk)
  obtain ⟨hViable, -, hFP, -⟩ := hV hP
  have hPt : eraseBlock P ∈ q.frame.tree := hframe ▸ ⟨P, ⟨hP, hFP⟩, rfl⟩
  have hPh : eraseBlock P ∈ q.frame.viableHeads := hframe ▸ ⟨P, ⟨hP, hFP, hViable⟩, rfl⟩
  have hFP' : q.frame.Anc q.frame.F (eraseBlock P) := by
    rw [hframe]
    exact anc_erase (Goldilocks.Anc.restrict .refl hFP)
  have hj := (head_cast_sends hh.1 hq hqe).1.2.1
  have hStamp := cast_pending_stamp_of_early_cut hh.1 hj hkj hPk hk hKeep
  have hS : eraseBlock P ∈ {C ∈ q.frame.tree |
      A.targetStamp ⟨C.root, .pending⟩ < ETime.of f ∨
        ∃ D ∈ q.frame.tree, D.slot = sp.slot q.time ∧ q.frame.Anc C D} :=
    ⟨hPt, Or.inl hStamp⟩
  classical
  unfold AC.walk at hd
  simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨-, rfl⟩ := hd
  refine ⟨Or.inl ⟨?_, ?_⟩, Or.inr (Or.inr (Or.inl ?_))⟩
  · split
    · exact ⟨eraseBlock P, ⟨hPt, hFP', _, hPt, hPh, .refl⟩, rfl,
        Or.inr ⟨fun h => (hFull h).1, Or.inl hPh⟩⟩
    · exact ⟨eraseBlock P, ⟨hS, hFP', _, hS, hPh, .refl⟩, rfl,
        Or.inr ⟨fun h => (hFull h).1, Or.inl hPh⟩⟩
  · by_cases hf : status = .full
    · subst status
      exact Or.inr (Or.inr (Or.inl (hFull rfl).2.1))
    · exact Or.inr (Or.inl hf)
  · intro C hC hCs hEq
    have hf : status = .full := (Node.mk.inj hEq).2
    subst status
    exact (hFull rfl).2.2 C hC hCs hEq

/-- Below a frozen seed, the source already has a viable status-binding continuation. The
line's acceptance supplies the FULL checks, so no separate FULL relay is needed here. -/
theorem windowStatus_domain_below_seed [ep.Stock] {lo hi : Time} {M : Nat} {top : Prop}
    {J B : Beacon (Fintype.card V)} (hh : CleanRun r) (hW : FrameWindow r lo hi M top J)
    (hL : LineHeight r lo hi M top J B)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {v : V} {j k : Nat} {q : Tally (Fintype.card V)} {c : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) (hqe : q.emittedHead = some c)
    (hHon : r.2.point.HonestAt v (evtTime r j)) (hlo : lo ≤ evtTime r j) (hhi : evtTime r j ≤ hi)
    (hkj : k ≤ j) (hBk : B ∈ (Reads.atCut r v k).node.fg.tree) (hs : 0 < c.slot)
    (hBs : B.slot < c.slot) {x : Node} (hx : ∃ P ∈ q.frame.tree, P.root = x.root)
    (hBx : RunExtends r x ⟨B.root, .pending⟩)
    (hk : r.2.cutTime k < 4 * r.1.ΔAC * (c.slot - 1 : Nat) + 3 * r.1.ΔAC) :
    ∀ a d, q.walkDomain = some (a, d) → d x := by
  obtain ⟨p, -, hframe, hV⟩ := fgAtCast_of_frameWindow hh.1 hW hh hL hmargin hq hqe hHon hlo hhi
  have hB := (fgBeforeCall_tree_bounds (r := r) v j p).1 (fg_blocks_mono hh.1 v hkj hBk)
  obtain ⟨-, -, hFB, -⟩ := hV hB
  have hr := reachable_fgBeforeCall (r := r) v j p
  have hj := (head_cast_sends hh.1 hq hqe).1.2.1
  have hsub := fgBeforeCall_honestBlocks hh.1 (p := p) hj hHon
  have hxf : Extends q.frame x ⟨B.root, .pending⟩ := by
    rw [hframe] at hx ⊢
    exact frame_extends_of_runExtends (honestBlocks_coherent hh).1 hr hsub hx
      ⟨eraseBlock B, ⟨B, ⟨hB, hFB⟩, rfl⟩, rfl⟩ hBx
  obtain ⟨-, -, -, -, -, -, -, hAnch⟩ := castFrame_facts hh.1 hq hqe
  obtain ⟨A, hA⟩ := castState_of_tally hh.1 hq hqe
  obtain ⟨⟨-, hBlocks, hEnv, hObs⟩, -, -, -, -, -, hWalk, -⟩ := castState_iff.mp hA
  intro a d hd
  refine slowCarry_domain_of_frameWindow hh hW hL hmargin hq hqe hHon hlo hhi hkj hBk hs
    hBs hBlocks hEnv hObs ?_ a d ?_ x (hAnch x hx) hxf
  · rw [(cast_times hh.1 hq hqe hs).2.1]; exact hk
  · unfold WalkInput at hWalk
    rw [hWalk]; exact hd

end Consensus.EpbsGoldilocks

end
