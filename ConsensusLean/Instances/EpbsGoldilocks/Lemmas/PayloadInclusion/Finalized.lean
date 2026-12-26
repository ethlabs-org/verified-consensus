module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Line
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.AnchorWindow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A finalized block above a payload finalizes the payload

A finalized block is read PENDING, so its own payload is not in the finalized ledger. The payload of
an earlier block `B` is there once a finalized block builds on FULL of `B`.

* `VotedLine.le_proposal`: once the honest votes are for FULL of `B`, every later honest proposal
  builds on FULL of `B`, since the honest votes of its slot are for it.
* `mem_finalized_of_payload`: a reader whose finalized block is above FULL of `B` lists the
  transactions of the payload.
* `exists_final_child`: such a reader has finalized a block whose input is the payload of `B`, so
  the requests in it count for the validator set. -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start} {σ : Nat} {x : Node}

/-- **An honest proposal from slot `σ` on is above `x`**, if its proposer is ready at the slot
start. -/
theorem VotedLine.le_proposal (h : VotedLine r st σ x) (hr : SleepyReadInputs ep V) {i : Nat}
    {A : Beacon (Fintype.card V)} (hA : HonestProposal r i A) (hσ : σ ≤ A.slot)
    (hst : st.slot < A.slot)
    (hready : ReadyRead ep r (r.2.key A.proposer) (4 * r.1.ΔAC * A.slot))
    (hd : 4 * r.1.ΔAC * A.slot + r.1.ΔAC ≤ r.2.horizon) :
    RunExtends r x ⟨A.root, .pending⟩ := by
  have hte := proposed_time hA.1
  have hcast := hr.deadlineCast r st h.run h.service hA.1 hst (by rw [hte]; exact hready)
    (by rw [hte]; exact hA.2)
  have line : VotedLine r st A.slot x :=
    ⟨h.run, h.service, hst.le, fun a j ha has => h.le_vote ha (hσ.trans has.ge)⟩
  obtain ⟨a, j, ha, has⟩ := line.vote_exists (r.2.key A.proposer) hd
  exact heads_target_heldProposal h.run.clean.1 hA hcast ha has ▸ line.votes a j ha has

/-- A finalized block above FULL of `B`, in the store of the reader `y` at `u`. -/
private theorem final_store (hclean : CleanRun r) {B : Beacon (Fintype.card V)}
    (hBH : B ∈ HonestBlocks r) {y : V} {u : Time} (hy : ReadyRead ep r y u)
    (hF : RunExtends r ⟨B.root, .full⟩
      ⟨(Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node.fg.F.root, .pending⟩) :
    let j := ((epbsSystem ep V).trace r).endCut u
    B ∈ (storeFrame r y j).tree ∧ Extends (storeFrame r y j) ⟨B.root, .full⟩
      ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ := by
  intro j
  have hv := hclean.1
  let L := Reads.atCut r y j
  have hcut : HonestCut r y j := ⟨Nat.findGreatest_le _, fun hf =>
    hy.2.2.1 (r.2.faultyAt_mono (cutTime_endCut_le hv hy.1) hf)⟩
  have hFm : ∃ Z ∈ (storeFrame r y j).tree, Z.root = L.node.fg.F.root :=
    ⟨eraseBlock L.node.fg.F, by
      rw [storeFrame_tree]
      exact ⟨_, (Goldilocks.Store.cache_invariants _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1).1, rfl⟩, rfl⟩
  obtain ⟨hext, X, hX, hXr⟩ := extends_store_of_run hclean hcut hFm hF
  have hXB : X = B := by
    have hX' := hX
    rw [storeFrame_tree] at hX'
    obtain ⟨D, hD, rfl⟩ := hX'
    exact honestBlocks_root_inj hclean (store_honest_erased hv hcut hD).1 hBH hXr
  exact ⟨hXB ▸ hX, hext⟩

/-- A node of the reader's store below its finalized block is on its finalized path. -/
private theorem mem_final_path {y : V} {j : Nat} {X : Beacon (Fintype.card V)}
    (hX : X ∈ (storeFrame r y j).tree) {s : Status}
    (h : Extends (storeFrame r y j) ⟨X.root, s⟩ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩) :
    ∃ status, (s = .pending ∨ s = status) ∧
      (X, status) ∈ Family.chain (Reads.atCut r y j) .finalized :=
  mem_refinedPath_of_extends (Φ := storeFrame r y j)
    (blocks := (Reads.atCut r y j).node.ac.blocks.map Prod.fst) (fun D hD => by
      rw [storeFrame_tree] at hD
      obtain ⟨D, hD, rfl⟩ := hD
      exact eraseBlock_mem_retained r y j hD) (Family.retained_headers r y j).2 hX h

/-- **A finalized block above FULL of `B` puts the payload's transactions in the finalized ledger**
of `y` at `u`. -/
theorem mem_finalized_of_payload (hclean : CleanRun r) {B : Beacon (Fintype.card V)}
    (hBH : B ∈ HonestBlocks r) (hpos : B.slot ≠ 0) {y : V} {u : Time} (hy : ReadyRead ep r y u)
    (hF : RunExtends r ⟨B.root, .full⟩
      ⟨(Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node.fg.F.root, .pending⟩)
    {x : Tx} (hx : x ∈ Blocks.decodeTxs B.acPayload.bid.digest) :
    x ∈ ((epbsSystem ep V).trace r).readAt .finalized y u := by
  obtain ⟨hB, hext⟩ := final_store hclean hBH hy hF
  obtain ⟨status, hs, hm⟩ := mem_final_path hB hext
  obtain rfl : Status.full = status := hs.resolve_left (by simp)
  change x ∈ Family.out (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)) .finalized
  rw [out_finalized_eq, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨(B, .full), hm, mem_canonicalTxs_full hpos hx⟩

/-- **A finalized block above FULL of `B` finalizes a block whose input is the payload of `B`**: the
child of `B` on the finalized chain. -/
theorem exists_final_child (hclean : CleanRun r) {B : Beacon (Fintype.card V)}
    (hBH : B ∈ HonestBlocks r) {y : V} {u : Time} (hy : ReadyRead ep r y u)
    (hF : RunExtends r ⟨B.root, .full⟩
      ⟨(Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node.fg.F.root, .pending⟩) :
    let st := (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node.fg
    ∃ C ∈ st.tree, st.Anc C st.F ∧ C.parent.isSome ∧ C.input = B.acPayload.bid.digest := by
  obtain ⟨-, hext⟩ := final_store hclean hBH hy hF
  obtain he | ⟨c, ⟨A, hA, hAr, ⟨h, -⟩ | ⟨hc, C, hC, hCr, hb⟩⟩, hrest⟩ :=
    Relation.ReflTransGen.cases_head hext
  · cases congrArg Node.status he
  · cases h
  obtain rfl : c = ⟨C.root, .pending⟩ := Node.mk.injEq .. |>.mpr ⟨hCr.symm, hc⟩
  obtain ⟨status, -, hm⟩ := mem_final_path hC hrest
  have hCe : eraseBlock C = C := by
    rw [storeFrame_tree] at hC
    obtain ⟨D, -, rfl⟩ := hC
    exact eraseBlock_idem D
  rw [← hCe] at hm
  obtain ⟨D, hD, hDC, hDF⟩ := onChain_held (T := u) hm
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hp : D.parent.isSome := by
    rw [show D.parent = C.parent from congrArg (·.parent) hDC, hb.1]; rfl
  obtain ⟨-, -, -, -, -, hin, -⟩ := FGProjection.RunCuts.block_in_view r.2 hn hD hp
  refine ⟨D, hD, hDF, hp, ?_⟩
  have hAB : A = B := honestBlocks_root_inj hclean (by
    rw [storeFrame_tree] at hA
    obtain ⟨Q, hQ, rfl⟩ := hA
    exact (store_honest_erased hclean.1 ⟨Nat.findGreatest_le _, fun hf =>
      hy.2.2.1 (r.2.faultyAt_mono (cutTime_endCut_le hclean.1 hy.1) hf)⟩ hQ).1) hBH hAr
  rw [hin, show D.acPayload.parentPayload = C.acPayload.parentPayload from
    congrArg (·.acPayload.parentPayload) hDC, show C.acPayload.parentPayload = _ from hb.2.2, hAB]
  rfl

end Consensus.EpbsGoldilocks

end
