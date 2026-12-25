module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.RefinedSubset
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd

/-! # A FULL binding in the FG store carries its parent's ready payload

`FullParentSample`'s argument with the whole readiness of the parent: a header binding its parent
FULL is admitted only when the node is ready for the parent's payload (`¬ missingDependency`),
and envelopes and observations only grow. So every block of every node binds its parent FULL
only when that node holds an envelope binding the parent and a sample of its payload
(`run_fullParentsReady`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

section Run

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} 

variable {r : (epbsSystem ep V).Run}

/-- **The proposer is ready for every beacon with a FULL child in its read frame.** At an honest
proposal `C` of slot `s + 1` (event `i`), the erased read frame is the cut-`i` store; a FULL
child there was admitted only with its parent ready (`run_fullParentsReady`), and the read keeps
that readiness (`proposalRead_readyPayload`). -/
theorem proposalRead_childReady {i s : Nat} {Cp : Beacon (Fintype.card V)}
    (hC : Proposed ep r i Cp) (hCs : Cp.slot = s + 1) {B C : Beacon (Fintype.card V)}
    (hB : B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key Cp.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node)).tree)
    (hC' : C ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key Cp.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node)).tree)
    (hbind : ChildBinds B C .full) :
    ReadyPayload B (eraseState (proposalRead ep r i (r.2.key Cp.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).holds
      (eraseState (proposalRead ep r i (r.2.key Cp.proposer)
        (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).sampled id := by
  let v := r.2.key Cp.proposer
  have hfg := proposalRead_fg_eq_atCut r v i s
  obtain ⟨B0, hB0, rfl⟩ := hB
  obtain ⟨C0, hC0, rfl⟩ := hC'
  replace hB0 : B0 ∈ _ ∧ _ := hB0
  replace hC0 : C0 ∈ _ ∧ _ := hC0
  replace hB0 := hB0.1
  replace hC0 := hC0.1
  change B0 ∈ (proposalRead ep r i v (slotStart r (s + 1))).node.fg.tree at hB0
  change C0 ∈ (proposalRead ep r i v (slotStart r (s + 1))).node.fg.tree at hC0
  rw [hfg] at hB0 hC0
  have hR := (run_fullParentsReady r.2 i v).ready_of_binding hB0 hC0 hbind
  have hpos : 0 < Cp.slot := by omega
  have h := proposalRead_readyPayload hC hpos hR
  rw [hCs] at h
  exact h

/-- Supply the restricted split comparisons on the recorded cast input. Only the older
viable-head case needs separate readiness; fresh rivals and reflected FULL children use
receipts from this cast and the proposal's own read, respectively. -/
theorem deadline_splits_of_castState (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {g z : Time} (hnet : NetService r g z) {i j k : Nat} {y : V}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQs : Q.slot = k + 1)
    (hg : g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hrs : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l →
      evtTime r l ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key Q.proposer) (slotStart r k) (slotStart r (k + 1)))
    {p q : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) (hMem : Q ∈ q.frame.tree) (hQV : Q ∈ q.frame.viableHeads)
    {A : State (Fintype.card V)} (hCS : CastState r y j q h A)
    {ap aq dp dq} (hPd : p.walkDomain = some (ap, dp)) (hQd : q.walkDomain = some (aq, dq))
    {G : Beacon (Fintype.card V)} (hShare : SharedAbove p q k G) (hViable : ViableBack p q k G)
    (hRawS : ∀ X ∈ castWalkSet (sp := Family.params (Reads.atCut r y j)) A q,
      X.slot ≤ k → q.frame.Anc G X → X ∈ p.frame.tree) :
    let sp := Family.params (Reads.atCut r y j)
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac
    (∀ B C, B ∈ q.frame.viableHeads → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot < k → OlderFullWins q.frame q.heads B →
      ReadyPayload B P.holds P.sampled id) →
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty → q.frame.Anc G B →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ →
      (B.slot = k ∧ directMajority B (AC.splitCount sp A q.frame (k + 1) false B) ∨
        B.slot < k ∧ OlderFullWins q.frame q.heads B) → dp ⟨B.root, .full⟩) ∧
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .full → q.frame.Anc G B →
      Extends p.frame ap ⟨B.root, .full⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩) := by
  intro sp P hOlder
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hj := (List.getElem?_eq_some_iff.mp hev).1
  have htime : evtTime r j = q.time := by simp only [evtTime, Model.Run.cutTime, hev, het]
  have hit : evtTime r i = slotStart r Q.slot := evtTime_of_getElem hQ.1.1
  have hle : evtTime r i ≤ q.time := by
    rw [hit, ht]
    exact Int.le_add_of_nonneg_right r.1.ΔAC_pos.le
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) :=
    fun hf => hQ.2 (r.2.point.faultyAt_mono (ht ▸ hle) hf)
  have hFrameP := deadline_proposer_frame_ok hQs hQ hp hpk
  have hFrameQ := deadline_cast_frame_ok hv hq hh
  have hSlots B (hB : B ∈ q.frame.tree) : B.slot ≤ k + 1 :=
    (cast_frame_slot_le hv hq hh B hB).trans_eq (hs.trans hQs)
  have hUnique D (hD : D ∈ q.frame.tree) (hDs : D.slot = k + 1) : D = Q := by
    have hEq := slot_succ_tree_unique r hv hQs hQ.1 hq hh (ht.symm ▸ hQ.2) D hD hDs
    have hRoot : (eraseBlock D).root = Q.root := congrArg Goldilocks.Block.root hEq
    exact hFrameQ.coherent.1 hD hMem hRoot
  obtain ⟨-, -, hslot, -, -, -, hA, -, -, -, -, -, -, hAE, hAO, -⟩ := castState_iff.mp hCS
  have hTime : sp.slot q.time = Q.slot := hslot.symm.trans hs
  obtain ⟨-, hpFrame, -, -, -, -⟩ := proposed_read_walk r hQs hQ.1 hp hpk
  refine deadline_splits_of_subset (proposed_read_walkInput r hQs hQ.1 hp hpk) hA hPd hQd
    hMem hQV hTime hQs hFrameQ.coherent hFrameQ.rooted.2 hFrameP.rooted.2 hShare hViable hRawS
    hSlots hUnique ?_ ?_ hOlder
  · intro B C hB hC hBC hd hBs
    exact freshFull_proposalReady hv hS hSS hnet hQ.1 hQs hyi (hle.trans hz) hg hrs hAwake hj
      (htime.symm ▸ hy) hAE hAO (hTime.trans hQs) hA hQd hSlots hUnique hB hBs hC hBC hd hQV
      (hFrameQ.rooted.2 B hB)
  · exact fun _ _ hB hC hBC => proposalRead_childReady hQ.1 hQs (hpFrame ▸ hB) (hpFrame ▸ hC) hBC

open Classical in
/-- The replay floor is the caster's finalized block if it is in the proposer frame, and the
proposer's finalized block otherwise. A block named on the proposer path and present at the
caster lies above this floor. -/
theorem deadline_split_floor {n k : Nat} {p q : Tally n}
    (hp : Goldilocks.FrameOK p.frame) (hq : Goldilocks.FrameOK q.frame)
    (hSlots : ∀ X ∈ p.frame.tree, X.slot ≤ k)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree)
    {a : Node} (ha : ∃ X ∈ p.frame.tree, X.root = a.root)
    {B : Beacon n} (hB : B ∈ q.frame.tree) {st : Status}
    (hPath : Extends p.frame a ⟨B.root, st⟩) :
    q.frame.Anc (if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F) B := by
  classical
  split
  · exact hq.rooted.2 B hB
  · rename_i hNot
    obtain ⟨X, hX, hXr⟩ := root_of_extends ha hPath
    have hAll Y (hY : Y ∈ p.frame.tree) (hYs : Y.slot ≤ k) : Y ∈ q.frame.tree :=
      hSub Y hY hYs fun h => (hNot h).elim
    obtain rfl := hq.coherent.1 (hAll X hX (hSlots X hX)) hB hXr
    exact anc_transport_of_sub hp.coherent hAll (hp.rooted.2 X hX) (hSlots X hX)

/-- Supply the fresh FULL and EMPTY assembler callbacks without an extra floor hypothesis.
The recorded proposer path puts each queried split above the effective replay floor. -/
theorem deadline_split_callbacks (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {g z : Time} (hnet : NetService r g z) {i j k : Nat} {y : V}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQs : Q.slot = k + 1)
    (hg : g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hrs : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l →
      evtTime r l ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key Q.proposer) (slotStart r k) (slotStart r (k + 1)))
    {p q : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) (hMem : Q ∈ q.frame.tree) (hQV : Q ∈ q.frame.viableHeads)
    {A : State (Fintype.card V)} (hCS : CastState r y j q h A)
    {ap aq dp dq} (hPd : p.walkDomain = some (ap, dp)) (hQd : q.walkDomain = some (aq, dq))
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree)
    (hRoot : q.frame.F ∈ p.frame.tree → ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree,
      X.root = Y.root → X = Y)
    (hViable : ∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads)
    (hScore : ∀ Y ∈ p.frame.tree, Y.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ st : Status,
        p.heads.score (Extends p.frame ⟨Y.root, st⟩) true =
          q.heads.score (Extends q.frame ⟨Y.root, st⟩) true) :
    let sp := Family.params (Reads.atCut r y j)
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac
    (∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (k + 1)) ≤
        A.targetStamp ⟨X.root, .pending⟩ ∧
      ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C) →
    (∀ B C, B ∈ q.frame.viableHeads → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot < k → OlderFullWins q.frame q.heads B →
      ReadyPayload B P.holds P.sampled id) →
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot = k →
      directMajority B (AC.splitCount sp A q.frame (k + 1) false B) → dp ⟨B.root, .full⟩) ∧
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .full →
      Extends p.frame ap ⟨B.root, .full⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩) := by
  classical
  intro sp P hExtra hOlder
  have hFP := deadline_proposer_frame_ok hQs hQ hp hpk
  have hFQ := deadline_cast_frame_ok hv hq hh
  have hShare := deadline_shared_above hFP hFQ hSub hRoot hScore
  obtain ⟨-, -, hslot, -, -, -, -, -⟩ := castState_iff.mp hCS
  have hTime : sp.slot q.time = k + 1 := hslot.symm.trans (hs.trans hQs)
  have hTick : r.2.events[i]? = some (Model.Event.tick (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))) := by simpa only [hQs] using hQ.1.1
  obtain ⟨hSlot, -⟩ := Family.lockSlot_proposalRead r hv rfl hTick
  obtain ⟨hw, hpFrame, hpTime, _, _, _⟩ := proposed_read_walk r hQs hQ.1 hp hpk
  have hSlots X (hX : X ∈ p.frame.tree) : X.slot ≤ k := by
    rw [hpFrame] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    exact (AC.lockSlot_iff.mp hSlot).1 Y hY.1
  have hP : WalkInput sp p true P := proposed_read_walkInput r hQs hQ.1 hp hpk
  have hDom : (AC.walk sp P p.frame p.time true).1.tallies.head?.bind Tally.walkDomain =
      some (ap, dp) := by rw [show _ = _ from hP]; exact hPd
  obtain ⟨T, hT, _, hTr, -⟩ := proposer_walk_tip_status sp P p.frame p.time
    hFP.coherent.1 hFP.rooted.1 (by rw [hpFrame, hpTime]; exact hw) hPd
  have hAp := root_of_extends_left ⟨T, hT, hTr.symm⟩ (recorded_anchor_extends hFP.rooted.1 hDom)
  have hRawS : ∀ X ∈ castWalkSet (sp := sp) A q, X.slot ≤ k →
      q.frame.Anc (if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F) X →
      X ∈ p.frame.tree := by
    intro X hX hXs hGX
    by_contra hXp
    obtain ⟨hStamp, hNo⟩ := hExtra X hX.1 hXs hXp fun hF => by simpa [hF] using hGX
    rcases hX.2 with hEarly | ⟨C, hC, hCs, hXC⟩
    · rw [hTime] at hEarly
      exact (not_lt_of_ge hStamp) hEarly
    · exact hNo C hC (hCs.trans hTime) hXC
  obtain ⟨hFull, hEmpty⟩ := deadline_splits_of_castState hv hS hSS hnet hQ hQs hg hrs hAwake
    hp hpk hq hh hs ht hy hz hMem hQV hCS hPd hQd hShare (fun X hX hXs _ => hViable X hX hXs)
    hRawS hOlder
  exact ⟨fun B C hB hC hBC hPath hCQ hd hs hMaj =>
    hFull B C hB hC hBC (deadline_split_floor hFP hFQ hSlots hSub hAp hB hPath)
      hPath hCQ hd (Or.inl ⟨hs, hMaj⟩), fun B C hB hC hBC hPath hCQ hd =>
    hEmpty B C hB hC hBC (deadline_split_floor hFP hFQ hSlots hSub hAp hB hPath) hPath hCQ hd⟩

end Run

end Consensus.EpbsGoldilocks

end
