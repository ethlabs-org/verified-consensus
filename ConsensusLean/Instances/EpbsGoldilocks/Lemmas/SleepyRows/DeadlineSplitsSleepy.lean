module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.FullParentReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.RefinedSubset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.OlderEventDomainSleepy

/-! # The deadline replay's split comparisons on the Sleepy path (R5, R7)

The fifth and seventh conjuncts of `DeadlineReplayCompare` for a held Sleepy proposal: a fresh
slot-`k` FULL split in the cast domain is in the proposer's domain, and an EMPTY split in the cast
domain is in the proposer's domain. This is the healthy `deadline_split_callbacks`
(Transfer/FullParentReady.lean) with `ACService` in place of the network service: the only network
step is the relay of the caster's fresh envelope to the proposer (`fullSplit_proposalReady`). The
frame facts come from the sibling deadline families. -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **A FULL split of slot `k` in the cast's walk domain is ready at the held proposal's read**,
when an EMPTY child of slot `k + 1` leads to the proposal `Q`: the caster had its payload receipts
before the freeze (`payloadSample_of_receipts`), and a sample by `t_k + 3Δ` is ready at the proposal
(`SleepyProposal.sample_ready`). -/
private theorem fullSplit_proposalReady {i k : Nat} {Q : Beacon (Fintype.card V)}
    (hP : SleepyProposal r s₀ i Q) (hk : Q.slot = k + 1) {y : V} {j : Nat}
    (hjl : j < r.2.events.length) (hyj : r.2.point.HonestAt y (evtTime r j))
    {q : Tally (Family.params (Reads.atCut r y j)).n}
    {A : State (Family.params (Reads.atCut r y j)).n}
    (hAE : A.envelopes ⊆ (Reads.atCut r y (j + 1)).node.ac.envelopes)
    (hAO : A.observations ⊆ (Reads.atCut r y (j + 1)).node.ac.observations)
    (hqs : (Family.params (Reads.atCut r y j)).slot q.time = k + 1)
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    {aq dq} (hq : q.walkDomain = some (aq, dq)) {B C : Beacon (Fintype.card V)}
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hB : B ∈ q.frame.tree) (hBc : B.slot = k) (hCt : C ∈ q.frame.tree)
    (hBC : ChildBinds B C .empty) (hd : dq ⟨B.root, .full⟩)
    (hQv : Q ∈ q.frame.viableHeads) (hFB : q.frame.Anc q.frame.F B) :
    ReadyPayload B (proposerRead r i Q).node.ac.holds (proposerRead r i Q).node.ac.sampled id := by
  have hv := hP.run.clean.1
  have hCk : C.slot = k + 1 := le_antisymm (hSlots C hCt) (by have := hBC.2.1; omega)
  rcases freshFullReady_of_walkInput hA hq hd with hfr | ⟨-, hnE⟩
  swap
  · exact (hnE (empty_domain_of_viable_child hB hCt hBC (hCk.trans hqs.symm)
      (hUnique C hCt hCk ▸ hQv) hFB)).elim
  have hfr := hfr B hB (by rw [hqs, hBc]) rfl
  rw [hqs, Family.freeze_succ] at hfr
  rcases hfr with hfb | ⟨-, E, hE, hEb, hEt, o, ho, hoid, hot⟩
  · exact absurd hfb (not_fullBound_of_empty_child hBc hCt hBC hSlots hUnique)
  have hΔ := r.1.ΔAC_pos
  exact hP.sample_ready hk (relayed_of_valid hv).1 ((hP.reader hk).gst_le.trans (by linarith))
    (by linarith) le_rfl (payloadSample_of_receipts hv (relayed_of_valid hv).2 hjl hyj
      ⟨E, hAE hE, hEb, hEt⟩ ⟨o, hAO ho, hoid, hot⟩)

open Classical in
/-- **R5 and R7 of the Sleepy deadline replay.** At an honest deadline cast of the slot of a held
proposal `Q`: a fresh slot-`k` FULL split of the cast domain and an EMPTY split of the cast domain
are in the proposer's walk domain (the fifth and seventh conjuncts of `DeadlineReplayCompare`), for
splits at or after a checkpoint `c` of the proposer's walk, above which viability passes back to the
proposer. -/
theorem deadlineSplits_sleepy {i k : Nat} {Q : Beacon (Fintype.card V)}
    (hP : SleepyProposal r s₀ i Q) (oldTree : DeadlineOldTree r i Q)
    (score : DeadlineScoreAgree r i Q) {y : V} {j : Nat} {p q : Tally (Fintype.card V)}
    {h : HeadVote (Fintype.card V)} (hc : DeadlineCast r Q y j q h) (hpp : ProposerRead r i Q k p)
    (hMem : Q ∈ q.frame.tree) (hQV : Q ∈ q.frame.viableHeads) {A : State (Fintype.card V)}
    {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A) (hCS : CastState r y j q h A)
    (hKeep : ∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
      (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks)
    (hPd : p.walkDomain = some (ap, dp)) (hQd : q.walkDomain = some (aq, dq))
    {c : Node} (hapc : Extends p.frame ap c)
    (hViable : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (∃ C ∈ p.frame.tree, C.root = c.root ∧ p.frame.Anc C X) →
      X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) :
    (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
      Extends p.frame c ⟨C.root, .empty⟩ →
      Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨C.root, .full⟩ → C.slot = k → dp ⟨C.root, .full⟩) ∧
    (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
      Extends p.frame c ⟨C.root, .full⟩ →
      Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) := by
  have hv := hP.run.clean.1
  have hQP := hP.proposed
  have hQ := hP.honest
  obtain ⟨hSub, hExtra, hRoot⟩ := oldTree.at_cast hc hpp
  obtain ⟨-, hScore⟩ := score.at_cast hc hpp
  obtain ⟨hq, hh, hs, ht, hy, -⟩ := hc
  obtain ⟨hk, hp, hpk⟩ := hpp
  let sp := Family.params (Reads.atCut r y j)
  -- frames, slots and the proposer's anchor
  have hFP := deadline_proposer_frame_ok hk hQ hp hpk
  have hFQ := deadline_cast_frame_ok hv hq hh
  have hShare := deadline_shared_above hFP hFQ hSub hRoot hScore
  obtain ⟨-, -, hslot, -, -, -, -, -, -, -, -, -, -, hAE, hAO, -⟩ := castState_iff.mp hCS
  have hTime : sp.slot q.time = k + 1 := hslot.symm.trans (hs.trans hk)
  obtain ⟨hw, hpFrame, hpTime, _, _, _⟩ := proposed_read_walk r hk hQP hp hpk
  have hSlotsP X (hX : X ∈ p.frame.tree) : X.slot ≤ k := by
    rw [hpFrame] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    exact (AC.lockSlot_iff.mp (Family.lockSlot_proposalRead r hv rfl
      (by simpa only [hk] using hQP.1)).1).1 Y hY.1
  have hPw : WalkInput sp p true
      (eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac) :=
    proposed_read_walkInput r hk hQP hp hpk
  obtain ⟨T, hT, _, hTr, -⟩ := proposer_walk_tip_status sp
    (eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac)
    p.frame p.time
    hFP.coherent.1 hFP.rooted.1 (by rw [hpFrame, hpTime]; exact hw) hPd
  have hDom : (AC.walk sp
      (eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac)
      p.frame p.time true).1.tallies.head?.bind Tally.walkDomain =
      some (ap, dp) := by rw [show _ = _ from hPw]; exact hPd
  have hAp := root_of_extends_left ⟨T, hT, hTr.symm⟩ (recorded_anchor_extends hFP.rooted.1 hDom)
  have hRawS : ∀ X ∈ castWalkSet (sp := sp) A q, X.slot ≤ k →
      q.frame.Anc (if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F) X →
      X ∈ p.frame.tree := by
    intro X hX hXs hGX
    by_contra hXp
    obtain ⟨hStamp, hNo⟩ := hExtra X hX.1 hXs hXp fun hF => by simpa [hF] using hGX
    rcases hX.2 with hEarly | ⟨C, hC, hCs, hXC⟩
    · rw [hTime] at hEarly
      exact (not_lt_of_ge (hStamp A hA hKeep)) hEarly
    · exact hNo C hC (hCs.trans hTime) hXC
  have hSlots X (hX : X ∈ q.frame.tree) : X.slot ≤ k + 1 :=
    (cast_frame_slot_le hv hq hh X hX).trans_eq (hs.trans hk)
  have hUnique D (hD : D ∈ q.frame.tree) (hDs : D.slot = k + 1) : D = Q := by
    have hEq := slot_succ_tree_unique r hv hk hQP hq hh (ht.symm ▸ hQ.2) D hD hDs
    have hR : (eraseBlock D).root = Q.root := congrArg Goldilocks.Block.root hEq
    exact hFQ.coherent.1 hD hMem hR
  have hNe : (q.frame.viableTree (castWalkSet (sp := sp) A q)).Nonempty :=
    ⟨Q, Goldilocks.Frame.mem_viableTree_iff.mpr
      ⟨⟨hMem, Or.inr ⟨Q, hMem, (hTime.trans hk.symm).symm, .refl⟩⟩, hFQ.rooted.2 Q hMem,
        Q, ⟨hMem, Or.inr ⟨Q, hMem, (hTime.trans hk.symm).symm, .refl⟩⟩, hQV, .refl⟩⟩
  have anc C (hC : C ∈ q.frame.tree)
      (hCQ : Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩) : q.frame.Anc C Q := by
    obtain ⟨D, hD, hr, hCD⟩ := anc_of_extends hFQ.coherent.1 hC hCQ
    obtain rfl : D = Q := hFQ.coherent.1 hD hMem hr
    exact hCD
  -- the split's block is at or after the checkpoint
  have above {C : Beacon (Fintype.card V)} (hC : C ∈ q.frame.tree) {u : Status}
      (hPath : Extends p.frame c ⟨C.root, u⟩) :
      (SharedAbove p q k C ∧ ViableBack p q k C) ∧
        ∀ X ∈ castWalkSet (sp := sp) A q, X.slot ≤ k → q.frame.Anc C X → X ∈ p.frame.tree := by
    have hG := deadline_split_floor hFP hFQ hSlotsP hSub hAp hC (hapc.trans hPath)
    exact ⟨shared_viableBack_above hFP.coherent.1 hShare hViable hC hG hPath,
      fun X hX hXs h => hRawS X hX hXs (hG.trans h)⟩
  have lineV C D (hC : C ∈ q.frame.tree) (hD : D ∈ q.frame.tree) {st : Status}
      (hCD : ChildBinds C D st)
      (hDQ : Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩) :
      C ∈ q.frame.viableTree (castWalkSet (sp := sp) A q) :=
    castViable_of_anc_current hC hMem (hTime.trans hk.symm).symm (hFQ.rooted.2 C hC)
      ((Relation.ReflTransGen.single ⟨hC, hD, hCD.1⟩).trans (anc D hD hDQ)) hQV
      ⟨hMem, Or.inr ⟨Q, hMem, (hTime.trans hk.symm).symm, .refl⟩⟩ .refl
  refine ⟨fun C D hC hD hCD hPath hDQ hd hCs => ?_, fun C D hC hD hCD hPath hDQ hd => ?_⟩
  · obtain ⟨⟨hShareC, hViableC⟩, hRawC⟩ := above hC hPath
    refine split_rival_of_subset hPw hA hPd hQd hFQ.coherent hFP.rooted.2 hShareC hViableC hRawC
      hNe hSlots hUnique hC hD .refl hCD
      (anc D hD hDQ) (by decide) (by decide) hd (lineV C D hC hD hCD hDQ) fun _ _ _ => ?_
    -- the fresh FULL rival is ready at the proposal's read
    obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hq hh
    have hr := fullSplit_proposalReady hP hk hjl (hjt ▸ hy) hAE hAO hTime hA hQd hSlots hUnique
      hC hCs hD hCD hd hQV (hFQ.rooted.2 C hC)
    unfold proposerRead at hr
    rw [hk] at hr
    exact hr
  · obtain ⟨⟨hShareC, hViableC⟩, hRawC⟩ := above hC hPath
    exact split_rival_of_subset hPw hA hPd hQd hFQ.coherent hFP.rooted.2 hShareC hViableC hRawC
      hNe hSlots hUnique hC hD .refl hCD
      (anc D hD hDQ) (by decide) (by decide) hd (lineV C D hC hD hCD hDQ)
      (fun _ _ h => by cases h)

end Consensus.EpbsGoldilocks

end
