module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.GapCarry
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

/-- The source and a no-later seed have the same refined upper bound: the source's
counted honest HEAD, including when that HEAD is from the seed's own slot. -/
theorem olderFast_seed_comparable {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hw : s₀ ≤ B.slot) (hpos : 0 < B.slot) (hHeads : HeadsTargetProposal r B)
    {x : Node} {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hah : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon)
    (hBa : B.slot ≤ a.slot) (haN : a.slot ≤ N) (hxa : RunExtends r x a.target) :
    NodesComparable r x ⟨B.root, .pending⟩ := by
  refine nodesComparable_of_common hh.1.1 hh.1.2 hxa ?_
  rcases hBa.eq_or_lt with he | hlt
  · rw [headsTargetProposal_iff.mp hHeads a j ha he.symm]
    exact ⟨B, honestProposal_mem_honestBlocks hh.1.1 hh.1.2 hB hpos, .refl⟩
  · exact gapBallotsAbove_of_frameWindow hh hnet hb hwindow hg hNb hB hw hHeads
      a j ha hah (emittedAt_seated hh.1.1 ha) hlt haN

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

/-- A seed inside the window supplies the status-bearing finalized branch, even when
the counted HEAD's own viable descendant is only related by raw beacon ancestry. -/
theorem olderFast_statusFinal_of_seed {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hwindow : FrameWindow r lo hi M top J)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hpos : 0 < B.slot)
    (hBlo : lo ≤ slotStart r B.slot) (hBhi : slotStart r B.slot ≤ hi)
    {x : Node} {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hclo : lo ≤ evtTime r j) (hchi : evtTime r j ≤ hi) (hab : BallotAbove r x.root c)
    (hcmp : NodesComparable r x ⟨B.root, .pending⟩)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqe : q.emittedHead = some c) (hmiss : ¬ ∃ P ∈ q.frame.tree, P.root = x.root) :
    RunExtends r x ⟨q.frame.F.root, .pending⟩ := by
  have hv := hh.1.1
  have hcoh := honestBlocks_coherent hh.1
  have hj := emittedAt_lt_length hv hc
  obtain ⟨q', hq', hqe', hHon⟩ := emittedAt_iff.mp hc
  have hTime := (head_cast_sends hv hq' hqe').2.1
  have hHon' : r.2.point.HonestAt (r.2.key c.signer) (evtTime r j) := hTime.symm ▸ hHon
  obtain ⟨p, e, _, he, -, -, hfr⟩ := cast_call_store hv hq hqe
  have hp := (List.getElem?_eq_some_iff.mp he).1
  let st := fgBeforeCall r (r.2.key c.signer) j p
  have hr := reachable_fgBeforeCall (r := r) (r.2.key c.signer) j p
  have hsub : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hj hHon'
  have hFB := proposal_floor_of_window hwindow hh hB hBlo hBhi hp hHon' hclo hchi
  obtain ⟨P, hP, hPr, T, hT, hTr, hPT⟩ := ballotAbove_iff.mp hab
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, em, hem, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqe
  obtain ⟨D, hD, hDr⟩ := tryHead_target_root A q.frame q.time self
    (cast_frame_F_mem r hv hq hqe) em hem c hm
  rw [hfr] at hD
  obtain ⟨D₀, ⟨hD₀, hFD⟩, hD₀r⟩ := hD
  have hDT : D₀ = T := hcoh.1 (hsub hD₀) hT
    ((congrArg (fun X : Beacon _ => X.root) hD₀r).trans (hDr.trans hTr.symm))
  subst T
  have hPD : st.Anc P D₀ := ProtocolBlocks.anc_of_anc_universe hr hcoh hsub hPT hD₀
  have hPs : P ∈ st.tree := by
    rcases hPD.cases_head with he | ⟨_, hPE, -⟩
    · exact he ▸ hD₀
    · exact hPE.1
  have hnotFP : ¬ st.Anc st.F P := fun hFP =>
    hmiss ⟨eraseBlock P, hfr ▸ ⟨P, ⟨hPs, hFP⟩, rfl⟩, hPr⟩
  have hPF := (Goldilocks.Anc.total (Store.accepted_tree _ _ _ _ hr).2.1 hPD hFD).resolve_right
    hnotFP
  have hlt : P.slot < st.F.slot := (hPF.mono hsub).slot_le hcoh |>.2
    (fun he => hnotFP (he ▸ .refl))
  rw [hfr]
  change RunExtends r x ⟨st.F.root, .pending⟩
  exact olderFast_statusThroughFloor hh.1 hP hPr
    (honestProposal_mem_honestBlocks hv hh.1.2 hB hpos) hlt hFB hcmp

/-- The common seed and each source's counted honest ballot discharge the finalized
case of the status step. The current beacon carry is used only after it has been proved. -/
theorem olderFast_statusFinalCase_of_seed {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hpos : 0 < B.slot)
    (hw : s₀ ≤ B.slot) (hHeads : HeadsTargetProposal r B)
    {sources : Lock → Nat → Prop} {z : Time} (hz : z ≤ slotStart r N + 2 * r.1.ΔAC)
    (hCount : ∀ L n, sources L n → ∃ a k, EmittedAt r a k ∧ a.slot = L.slot ∧
      B.slot ≤ a.slot ∧ a.slot ≤ N ∧ r.2.point.HonestAt (r.2.key a.signer) r.2.horizon ∧
      RunExtends r L.target a.target) : StatusFinalCase r sources z := by
  refine statusFinalCase_iff.mpr fun L n hL _ c j hc hjz hlt hab _ q hq hqe => ?_
  by_cases hmem : ∃ P ∈ q.frame.tree, P.root = L.target.root
  · exact Or.inl hmem
  right
  obtain ⟨a, k, ha, has, hBa, haN, hah, hLa⟩ := hCount L n hL
  have hv := hh.1.1
  have hj := emittedAt_lt_length hv hc
  have htime : evtTime r j = r.2.cutTime (j + 1) := by
    simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hj]
  have hmono : Monotone (slotStart r) := fun _ _ hab =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [r.1.ΔAC_pos])
  exact olderFast_statusFinal_of_seed hh hwindow hB hpos (hmono hw)
    (by linarith only [hmono (hBa.trans haN), r.1.ΔAC_pos]) hc
    ((hmono (show s₀ ≤ c.slot by omega)).trans (htime.symm ▸ (emittedAt_time hv hc).1))
    (htime ▸ hjz.trans hz) hab
    (olderFast_seed_comparable hh hnet hb hwindow hg hNb hB hw hpos hHeads ha hah hBa haN hLa)
    hq hqe hmem

/-- A source on the window-height line can itself be the frozen viable head for its status.
Only a FULL source needs the separate pre-freeze payload evidence. -/
theorem windowStatus_domain_at_viableHead {lo hi : Time} {M : Nat} {top : Prop}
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
theorem windowStatus_domain_below_seed {lo hi : Time} {M : Nat} {top : Prop}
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
