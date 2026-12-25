module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Line
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.PayloadInclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A finalized block above a payload finalizes the payload

A finalized block is read PENDING, so its own payload is not in the finalized ledger. The payload of
an earlier block `B` is there once a finalized block builds on FULL of `B`.

* `VotedLine.le_proposal`: once the honest votes are for FULL of `B`, every later honest proposal
  builds on FULL of `B`, since the honest votes of its slot are for it.
* `payload_lists_finalized`: a reader whose finalized block is above FULL of `B` lists the
  transactions of the payload. -/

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

/-- **A finalized block above FULL of `B` puts the payload's transactions in the finalized ledger**
of `y` at `u`. -/
theorem payload_lists_finalized (hclean : CleanRun r) {B : Beacon (Fintype.card V)}
    (hBH : B ∈ HonestBlocks r) (hpos : B.slot ≠ 0) {y : V} {u : Time} (hy : ReadyRead ep r y u)
    (hF : RunExtends r ⟨B.root, .full⟩
      ⟨(Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node.fg.F.root, .pending⟩)
    {P : Envelope (Fintype.card V)}
    (hP : P.Binds B id) {x : Tx} (hx : x ∈ Blocks.decodeTxs P.payload) :
    PayloadLists r .finalized y u x := by
  have hv := hclean.1
  let j := ((epbsSystem ep V).trace r).endCut u
  let L := Reads.atCut r y j
  have hcut : HonestCut r y j := ⟨Nat.findGreatest_le _, fun hf =>
    hy.2.2.1 (r.2.faultyAt_mono (cutTime_endCut_le hv hy.1) hf)⟩
  -- `B` is FULL on the reader's finalized chain
  have hFm : ∃ Z ∈ (storeFrame r y j).tree, Z.root = L.node.fg.F.root :=
    ⟨eraseBlock L.node.fg.F, by
      rw [storeFrame_tree]
      exact ⟨_, (Goldilocks.Store.cache_invariants _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1).1, rfl⟩, rfl⟩
  obtain ⟨hext, X, hX, hXr⟩ := extends_store_of_run hclean hcut hFm hF
  have hXB : X = B := by
    rw [storeFrame_tree] at hX
    obtain ⟨D, hD, rfl⟩ := hX
    exact honestBlocks_root_inj hclean (store_honest_erased hv hcut hD).1 hBH hXr
  subst hXB
  obtain ⟨status, hs, hm⟩ := mem_refinedPath_of_extends (Φ := storeFrame r y j)
    (blocks := L.node.ac.blocks.map Prod.fst) (fun D hD => by
      rw [storeFrame_tree] at hD
      obtain ⟨D, hD, rfl⟩ := hD
      exact eraseBlock_mem_retained r y j hD) (Family.retained_headers r y j).2 hX hext
  obtain rfl : Status.full = status := hs.resolve_left (by simp)
  have hd : P.payload = X.acPayload.bid.digest := hP.2.2.2
  refine ⟨?_, X, hpos, hm, hd ▸ hx⟩
  change x ∈ Family.out L .finalized
  rw [out_finalized_eq, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨(X, .full), hm, mem_canonicalTxs_full hpos (hd ▸ hx)⟩

end Consensus.EpbsGoldilocks

end
