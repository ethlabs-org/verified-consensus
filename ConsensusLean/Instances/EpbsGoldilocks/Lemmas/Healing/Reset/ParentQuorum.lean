module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Proposes
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

public section

/-! # The honest validators pass the test of an honest proposal

`HonestPass` on the FG projection of the run says that the validators honest at a proposal are a
quorum for it. Here it is about an honest proposal of the ePBS run and the state of its parent in
the proposer's store. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Family FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The proposer's store at the cut holds the parent of its honest proposal. -/
private theorem parent_mem_atCut (hc : CleanRun r) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) :
    ∃ P ∈ (Reads.atCut r (r.2.key B.proposer) i).node.fg.tree, B.parent = some P.root := by
  have hn : 0 < (pubOf r.1).n := Fin.pos B.proposer
  have hil := (List.getElem?_eq_some_iff.mp hB.1.1).1
  have hP := HonestProposal.proposesAt r.2 hn hc.1 hc.2 hB
  have hy : B.proposer ∈ honestAt r.2 ((runTrace r.2 hn).time (offs r.2 hn i)) := by
    rw [mem_honestAt]
    exact fun hf => hB.2 (r.2.faultyAt_mono (hP.2.2.le.trans
      (le_add_of_nonneg_right r.1.ΔAC_pos.le)) hf)
  obtain ⟨hnode, hlab⟩ := (firstAccept_of_proposesAt r.2 hn hc.1 hc.2 hy hP).2.1
  have hs : (runTrace r.2 hn).projFG.store B.proposer (offs r.2 hn i) =
      (Reads.atCut r (r.2.key B.proposer) i).node.fg := by
    have h := trace_state (r := r) hn (y := r.2.key B.proposer) hil.le
    rw [show r.2.ownKey (r.2.key B.proposer) = B.proposer from r.2.key.symm_apply_apply _] at h
    exact (congrArg Prod.fst (projFG_state r.2 hn _ _)).trans h
  have hl : (runTrace r.2 hn).projFG.label (offs r.2 hn i) = some (.block B true) :=
    (Compose.projFG_callAt.2 ⟨hnode, hlab⟩).2
  rcases fg_exec r.2 hn _ _ hl with ⟨-, h, -⟩ | ⟨h, -⟩
  · rw [show (runTrace r.2 hn).projFG.node (offs r.2 hn i) = B.proposer from hnode] at h
    obtain ⟨pr, -, -, hsome, hpar, -⟩ := Store.onBlock_fields h
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hsome
    have hR := reachable_atCut (r := r) (r.2.key B.proposer) i
    rw [show ((runTrace r.2 hn).projFG.state B.proposer (offs r.2 hn i)).1 = _ from hs] at hP
    have hr : P.root = pr := Goldilocks.Store.Reachable.blocks_root hR hP
    exact ⟨P, by change _ = _; rw [hr, hP], hpar.trans (hr ▸ rfl)⟩
  · cases h

open Classical in
/-- **The validators honest at an honest proposal are a quorum for its parent's rule**, in every
store that the proposer reads during the proposal's event. -/
theorem HealthyFor.honest_quorum {g : Time} (h : HealthyFor r g) (hc : CleanRun r) {i p : Nat}
    {B Pr : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hPr : Pr ∈ (fgBeforeCall r (r.2.key B.proposer) i p).tree)
    (hpar : B.parent = some Pr.root) :
    (Family.params (Reads.atCut r (r.2.key B.proposer) i)).toParams.fg.quorum.On
      (((fgBeforeCall r (r.2.key B.proposer) i p).σ Pr.root).chain.append [B.fgView])
      (Finset.univ.filter fun v => r.2.point.HonestAt (r.2.key v) (evtTime r i)) := by
  have hn : 0 < (pubOf r.1).n := Fin.pos B.proposer
  have he := hB.1.1
  have hil := (List.getElem?_eq_some_iff.mp he).1
  have hP := HonestProposal.proposesAt r.2 hn hc.1 hc.2 hB
  have ht : (runTrace r.2 hn).time (offs r.2 hn i) = evtTime r i := by
    refine hP.2.2.trans ?_
    simp only [evtTime, Model.Run.cutTime, he]
    rfl
  have hi : evtTime r i ≤ r.2.horizon :=
    ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hc.1).cutTime_le_horizon (i + 1) hil
  have hy : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := by
    refine fun hf => hB.2 (r.2.faultyAt_mono ?_ hf)
    simp only [evtTime, Model.Run.cutTime, he]
    exact le_add_of_nonneg_right r.1.ΔAC_pos.le
  -- the call store holds the parent of the store at the cut, in the same state
  obtain ⟨Q, hQ, hQr⟩ := parent_mem_atCut hc hB
  have hsub := (fgBeforeCall_tree_bounds (r := r) (r.2.key B.proposer) i p).1
  have hR := reachable_atCut (r := r) (r.2.key B.proposer) i
  have hR' := reachable_fgBeforeCall (r := r) (r.2.key B.proposer) i p
  have hcoh := (Store.accepted_tree _ _ _ _ hR').2.1
  obtain rfl : Q = Pr := hcoh.1 (hsub hQ) hPr (Option.some.inj (hQr.symm.trans hpar))
  rw [← ProtocolBlocks.σ_eq_of_mem hR hR' hcoh.1 hsub (fun _ h => h) hQ hPr]
  have hs := trace_state (r := r) hn (y := r.2.key B.proposer) hil.le
  rw [show r.2.ownKey (r.2.key B.proposer) = B.proposer from r.2.key.symm_apply_apply _] at hs
  have key := (h.quorum hn).pass B.proposer (offs r.2 hn i) B Q
    ((mem_honestAt r.2).2 (ht.symm ▸ hy)) (ht.symm ▸ hi) hP (hs.symm ▸ hQ) hpar
  rw [hs, ht] at key
  refine FG.QuorumRule.on_mono _ (fun v hv => ?_) key
  have hv' := ((@Finset.mem_filter _ _ (_) _ _).1 hv).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_honestAt r.2).1 hv'⟩

end Consensus.EpbsGoldilocks

end
