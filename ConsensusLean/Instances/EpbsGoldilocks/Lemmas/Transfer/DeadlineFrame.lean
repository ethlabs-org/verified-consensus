module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame

public section

namespace Consensus.EpbsGoldilocks

private theorem erased_frame_ok {n : Nat} {Φ : Frame n} (hΦ : Goldilocks.FrameOK Φ) :
    Goldilocks.FrameOK (eraseFrame Φ) := by
  refine ⟨hΦ.finite.image _, ⟨?_, ?_⟩, ⟨⟨_, hΦ.rooted.1, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    exact congrArg eraseBlock (hΦ.coherent.1 hB hC he)
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    exact hΦ.coherent.2 B hB C hC he
  · rintro _ ⟨C, hC, rfl⟩
    exact anc_erase (hΦ.rooted.2 C hC)
  · rintro _ ⟨C, hC, rfl⟩
    exact ⟨C, hΦ.viableHeads_subset hC, rfl⟩

/-- An emitted HEAD's tally frame is well formed at its actual call, not merely backed by
blocks retained at the next cut. -/
theorem deadline_cast_frame_ok {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) :
    Goldilocks.FrameOK q.frame := by
  obtain ⟨p, -, -, -, -, -, hf⟩ := cast_call_store hv hq hh
  rw [hf]
  exact erased_frame_ok (Goldilocks.Store.frame_realization _ _ _ _
    (reachable_fgBeforeCall (r := r) y j p))

/-- Every parent edge of an emitted HEAD's tally frame binds a status. -/
theorem deadline_cast_frame_bound {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run}
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) : BoundTree q.frame.tree := by
  obtain ⟨st, -, hb, hf, -⟩ := Family.castStore_in_cut hq hh
  rw [hf]
  exact boundTree_erase (boundTree_iff.mpr fun C hC B hB => boundTree_iff.mp hb C hC.1 B hB.1)

/-- The recorded proposer frame is well formed: the advance to the proposal read leaves the
reachable FG store at its pre-event cut unchanged. -/
theorem deadline_proposer_frame_ok {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {i k : Nat}
    {Q : Beacon (Fintype.card V)} (hQs : Q.slot = k + 1) (hQ : HonestProposal r i Q)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) : Goldilocks.FrameOK p.frame := by
  obtain ⟨-, hpFrame, -, -, -, -⟩ := proposed_read_walk r hQs hQ.1 hp hpk
  rw [hpFrame]
  change Goldilocks.FrameOK (eraseFrame
    (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.fg.toFrame)
  rw [proposalRead_fg_eq_atCut]
  exact erased_frame_ok (Goldilocks.Store.frame_realization _ _ _ _
    (reachable_atCut (r := r) (r.2.key Q.proposer) i))

/-- Every block of the recorded proposer frame is of an earlier slot. -/
theorem deadline_proposer_frame_slot_le {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {i k : Nat}
    {Q : Beacon (Fintype.card V)} (hQs : Q.slot = k + 1) (hQ : Proposed ep r i Q)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) : ∀ X ∈ p.frame.tree, X.slot ≤ k := by
  obtain ⟨-, hpFrame, -, -, -, -⟩ := proposed_read_walk r hQs hQ hp hpk
  have hTick : r.2.events[i]? = some (Model.Event.tick (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))) := by simpa only [hQs] using hQ.1
  rw [hpFrame]
  rintro _ ⟨Y, hY, rfl⟩
  exact (AC.lockSlot_iff.mp (Family.lockSlot_proposalRead r hv rfl hTick).1).1 Y hY.1

end Consensus.EpbsGoldilocks

end
