module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStepFull
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.ProposalViability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomainFull

/-! # The candidate's line in the walk domain, from the FG reset obligations -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

/-- **The walk domain holds the line of a ready candidate `⟨b, PENDING⟩` after an FG reset**, at the
erased frame of a reachable store where `b` meets (H1) `LineAboveReset` and (H2)
`HighEntriesBelow` for the reset height `hz`. -/
theorem CastReady.lineWalked_of_reset {sp : ACParams} {A : State sp.n} {t : Time}
    {st : Goldilocks.Store sp.toParams (Header sp.n)}
    (hr : st.Reachable (epbsAC sp).genesisPayload) {b : Beacon sp.n} (hb : b ∈ st.tree)
    (hFb : st.Anc st.F b) (h : CastReady sp st A t b .pending) {hz : Nat}
    (hHigh : Goldilocks.Store.Growing.LineAboveReset st hz b)
    (hCross : Goldilocks.Store.Growing.HighEntriesBelow st hz b) :
    AC.LineWalked sp A (eraseFrame st.toFrame) t ⟨b.root, .pending⟩ := by
  have hbS : eraseBlock b ∈ AC.walkSet sp A (eraseFrame st.toFrame) t :=
    ⟨⟨b, ⟨hb, hFb⟩, rfl⟩, Or.inl (h.line b hb hFb .refl)⟩
  have hFb' : st.toFrame.Anc st.toFrame.F b := Goldilocks.Anc.restrict .refl hFb
  -- a viable block above `b` in the walk set
  obtain ⟨-, -, W, ⟨-, hWS⟩, hWv, hbW⟩ :=
    Goldilocks.Store.Growing.proposal_line_mem_viableTree_of_entries_below
      (S := {B ∈ st.toFrame.tree | eraseBlock B ∈ AC.walkSet sp A (eraseFrame st.toFrame) t})
      hr hFb hb ⟨⟨hb, hFb⟩, hbS⟩ .refl hHigh hCross b ⟨⟨hb, hFb⟩, hbS⟩ hFb' .refl
  exact h.lineWalked hr hb ⟨hbS, anc_erase hFb', eraseBlock W, hWS, ⟨W, hWv, rfl⟩, anc_erase hbW⟩
    fun h => (h rfl).elim

end Consensus.EpbsGoldilocks

end
