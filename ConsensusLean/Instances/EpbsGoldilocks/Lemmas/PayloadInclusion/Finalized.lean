module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Head
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Proposes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.SameState
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Replay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.ProtocolBlocks.Lemmas.Frame
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.AnchorWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained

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
