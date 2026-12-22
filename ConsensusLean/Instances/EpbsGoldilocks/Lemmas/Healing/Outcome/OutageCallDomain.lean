module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable

/-! # Outage viability at an actual AC call

The compatibility premise ranges over the rows signed before the event while their signers were
honest, including rows first visible during the event. The outer post-cut is used only to establish
that the replayed beacons belong to the honest tree. -/

public section

namespace Consensus.EpbsGoldilocks

open Family FGProjection.RunCuts Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Under the outage fault bound, a beacon on the protected line is viable in
the exact erased AC frame, provided each row signed before the event by a signer honest then
is refined-compatible with the protected node. -/
theorem outage_fg_viable_at_call [ep.Stock] (clean : CleanRun r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) {y : V} {i q : Nat}
    {e : LogEntry (params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[q]? = some e) (hc : e.cut = .ac ℓ)
    (hi : HonestCut r y (i + 1)) {a : Node} {P W : Beacon (Fintype.card V)} :
    let st := fgBeforeCall r y i q
    P ∈ st.tree → P.root = a.root → W ∈ st.tree → st.Anc st.F W → st.Anc W P →
    (∀ row, HonestRow r i row → CompatibleNodes r a ⟨row.T, .pending⟩) →
    eraseBlock W ∈ (eraseFrame ℓ.frame).viableTree (eraseFrame ℓ.frame).tree := by
  intro st hP hPr hW hFW hWP hRows
  rw [acCall_frame_eq_replay he hc]
  have hr := reachable_fgBeforeCall (r := r) y i q
  have hcoh := heldBlocks_coherent clean.1 clean.2
  have hHon : st.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks clean.1 hi.1 hi.2 ((fgBeforeCall_tree_bounds y i q).2 h)
  have hHeld : st.tree ⊆ HeldBlocks r := fun _ h => honestBlocks_subset_held (hHon h)
  have hTargets : ∀ Y ∈ st.tree, ∀ row ∈ Y.fgPayload, HonestRow r i row → 0 < row.h →
      ∀ E ∈ st.tree, E.root = row.T → st.Anc E P ∨ st.Anc P E := by
    intro _ _ row _ hrow _ E hE hEr
    have hcmp := rootsComparable_of_nodesComparable clean.1 clean.2 ⟨P, hHon hP, hPr⟩
      ⟨E, hHon hE, hEr⟩ (nodesComparable_iff.mpr (hRows row hrow))
    rcases rootsComparable_iff.mp hcmp P (hHeld hP) hPr E (hHeld hE) hEr with h | h
    · exact Or.inr (storeAnc_of_held_anc hcoh hr hHeld h hE)
    · exact Or.inl (storeAnc_of_held_anc hcoh hr hHeld h hP)
  obtain ⟨_, hFW', D, _, hD, hWD⟩ := ProtocolBlocks.mem_viableTree_of_line hr
      (certRows_beforeCall clean (outage_faultyShort clean hout) hi q) 0 hTargets
    hW hFW hWP (Goldilocks.Store.entry_input hr W.root).1
  exact ⟨⟨W, ⟨hW, hFW⟩, rfl⟩, anc_erase hFW', eraseBlock D,
    ⟨D, ⟨hD.1, hD.2.1⟩, rfl⟩, ⟨D, hD, rfl⟩, anc_erase hWD⟩

end Consensus.EpbsGoldilocks

end
