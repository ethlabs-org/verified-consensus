module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DeclCorrespondence
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.Lemmas.Model.Accepted
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.ProtocolBlocks.Lemmas.Frame

/-! # What a proposal reads, and what an honest voter sees of it

* The proposal duty reads the finality store of the cut before its event: the first duty of the tick
  admits no block (`proposalRead_fg_eq_atCut`).
* A signed proposal of an honest proposer's slot that is in an honest voter's view has the content
  of the proposal that was released (`signedProposal_eq_of_view`). -/

public section

namespace Consensus.EpbsGoldilocks

open Model

set_option backward.isDefEq.respectTransparency false in
private theorem recordOwn_tick_fg {ep : EpbsParams} {p : Model.Public}
    (L : Family.Local ep p) (hTick : L.atTick = true) (o : Wire.Object p.n) (ds)
    (ho : (∃ m, o.msg = .data (.ac m)) ∨ Wire.Forwarding o) :
    (Family.recordOwn L o ds).node.fg = L.node.fg ∧ (Family.recordOwn L o ds).atTick = true := by
  classical
  let R := Family.noteProposals L [o] ds
  let U := Family.ingest R o ds
  have hi : U.node.fg = L.node.fg ∧ U.atTick = true := by
    rcases ho with ⟨m, hm⟩ | hf
    · unfold U Family.ingest
      by_cases h₁ : Wire.Forwarding o
      · rw [ite_eq_left h₁]; exact ⟨rfl, hTick⟩
      rw [ite_eq_right h₁]
      by_cases h₂ : o ∈ R.seen
      · rw [ite_eq_left h₂]; exact ⟨rfl, hTick⟩
      rw [ite_eq_right h₂]
      by_cases h₃ : Family.futureSlot R o
      · rw [ite_eq_left h₃]; exact ⟨rfl, hTick⟩
      rw [ite_eq_right h₃]
      by_cases h₄ : Family.missingDependency R o
      · rw [ite_eq_left h₄]; exact ⟨rfl, hTick⟩
      rw [ite_eq_right h₄, hm]
      dsimp only
      by_cases ha : Wire.authentic o m ∧ o.carried = []
      · rw [ite_eq_left ha]; exact ⟨rfl, hTick⟩
      · rw [ite_eq_right ha]; exact ⟨rfl, hTick⟩
    · unfold U Family.ingest
      rw [ite_eq_left hf]
      exact ⟨rfl, hTick⟩
  have hU : (Family.release U).node.fg = L.node.fg ∧ (Family.release U).atTick = true := by
    unfold Family.release
    constructor <;> dsimp only <;> split
    all_goals first | exact hi.1 | exact hi.2
  rw [Family.recordOwn_of_atTick hTick]
  exact hU

set_option backward.isDefEq.respectTransparency false in
/-- The proposal reads the FG store at the pre-event cut: the first tick duty only
flushes AC messages and wrappers, and recording those does not admit a block. -/
theorem proposalRead_fg_eq_atCut {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} (r : (epbsSystem ep V).Run) (v : V) (i s : Nat) :
    (proposalRead ep r i v (slotStart r (s + 1))).node.fg =
      (Reads.atCut r v i).node.fg := by
  let t := slotStart r (s + 1)
  let nd := r.2.stateBefore i v
  let P := (protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t)
  have hs : (Family.params P).slot t = s + 1 := Family.slot_slotStart P s
  have hts : t = (Family.params P).ts ((Family.params P).slot t) := by rw [hs]; rfl
  have hem := AC.tick_slotStart (eraseState P.node.ac)
    (eraseFrame (Goldilocks.Node.frame P.node)) P.key hts
  change (r.2.dutyStep v ⟨P, nd.seen⟩ (.tick t)).1.st.node.fg = nd.st.node.fg
  rw (config := {transparency := .default}) [r.2.dutyStep_msgs]
  by_cases hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role (.tick t))
  · rw [ite_eq_left hsel]
    suffices h : (let U := (releaseAll (RunProto r) r.2.hash (r.2.ownKey v)
          ⟨(Family.act P (.tick t)).1, nd.seen⟩
          (r.2.signedMsgs v (.tick t) (Family.act P (.tick t)).2)).1.st
        U.node.fg = nd.st.node.fg ∧ U.atTick = true) from h.1
    refine releaseAll_invariant (P := RunProto r) (fun U : Family.Local ep (pubOf r.1) =>
      U.node.fg = nd.st.node.fg ∧ U.atTick = true) _ _ _ _ ?_ ?_
    · intro L o ds ho hL
      have ho' := releaseAll_subset (P := RunProto r) _ _ _ _ o ho
      rw (config := {transparency := .default}) [Model.Run.signedMsgs_eq] at ho'
      split at ho' <;> try contradiction
      obtain ⟨⟨m, parts⟩, hc, he⟩ := List.mem_filterMap.mp ho'
      dsimp only at he
      split at he <;> try contradiction
      cases he
      let x : Wire.Object (Fintype.card V) :=
        .mk (.signed (r.2.ownKey v) (Wire.signRole m)) m parts
      have hm : (∃ a, x.msg = .data (.ac a)) ∨ Wire.Forwarding x := by
        rcases List.mem_append.mp hc with hc | hc
        · left
          change (m, parts) ∈ P.outbox ++ _ at hc
          rcases List.mem_append.mp hc with hc | hc
          · exact (Family.outboxAC_iff _).mp (Family.outboxAC_atCut r v i) _ hc
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
            change (m, parts) ∈ List.map _ (AC.tick (Family.params P) (eraseState P.node.ac)
              (eraseFrame (Goldilocks.Node.frame P.node)) t P.key).2 at hc
            rw [hem] at hc
            cases hc
        · right
          obtain ⟨f, -, hf⟩ := List.mem_map.mp hc
          obtain ⟨tm, hf'⟩ := Family.forwardCandidate_msg f
          exact ⟨tm, hf'.imp ((congrArg Prod.fst hf).symm.trans) fun ⟨a, ha⟩ =>
            ⟨a, (congrArg Prod.fst hf).symm.trans ha⟩⟩
      have h := recordOwn_tick_fg L hL.2 x ds hm
      exact ⟨h.1.trans hL.1, h.2⟩
    · exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hsel]; rfl

/-- `proposalRead_fg_eq_atCut` at the start of a positive slot. -/
theorem proposalRead_fg_of_pos {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) {c : Nat} (hc : 0 < c) :
    (proposalRead ep r i v (4 * r.1.ΔAC * c)).node.fg = (Reads.atCut r v i).node.fg := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  exact proposalRead_fg_eq_atCut r v i k

/-- A signed proposal of the honest proposer's slot in an honest voter's view has the
same content as the proposal released at the duty, even if it is still pending. -/
theorem signedProposal_eq_of_view {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j : Nat} {y : V} {Q B : Beacon (Fintype.card V)}
    {o : Wire.Object (Fintype.card V)} (hQ : Proposed ep r i Q) (hslot : B.slot = Q.slot)
    (hB : SignedProposal ep r o B) (hView : o ∈ r.2.ViewIdx y j)
    (hj : j ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime j))
    (hHonest : r.2.point.HonestAt (r.2.key Q.proposer) (r.2.cutTime j)) : B = Q := by
  obtain ⟨hit, c, hc, q, hcm, hca, hQb⟩ := hQ
  obtain ⟨b, hom, hoa, hBb⟩ := hB
  have hcr := hc
  rw [Run.releasesAt, hit] at hcr
  have hcSel := r.2.tick_selected _ _ _ hcr hca
  have hoSel := r.2.selected_of_observed ⟨y, j, hj, hy, hView⟩ (Obj.Contains.refl o) hoa
  have hcard : (r.2.sel (.proposer Q.slot)).card ≤ 1 := by
    have hs := hv.selValid (.proposer Q.slot)
    change (r.2.sel (.proposer Q.slot)).card = min 1 (Fintype.card V) at hs
    omega
  have hkey := Finset.card_le_one.mp hcard B.proposer (hslot ▸ hoSel) Q.proposer hcSel
  rw [hkey, hslot] at hoa
  have hsign : r.2.signerOf o = some (r.2.key Q.proposer) := by
    cases o with
    | mk auth msg args => cases hoa; rfl
  obtain ⟨k, _, u, hk, ho⟩ := r.2.signed_seen_released hv hj hView hHonest hsign
  have heq := released_proposer_item_unique hv.nodup ⟨k, hk, ho⟩ ⟨i, Or.inl hit, hc⟩
    hom hcm hoa hca
  have hbq := Model.Msg.item.inj (hom.symm.trans ((congrArg Model.Obj.msg heq).trans hcm))
  rw [hBb, hQb, hbq, hkey]

-- Without a resolved-tip witness, a FULL header suffices and an EMPTY header needs eligibility.

end Consensus.EpbsGoldilocks

end
