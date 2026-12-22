module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FinalizedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.FinalitySlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Entry

/-! # The finalized tip below a candidate, two slots on

`finalized_anc_candidate_run` and `finalized_anc_candidate_before` (NextSlotLine.lean) for
stores of blocks of slot at most `b.slot + 2`, as at a HEAD cast two slots after `b`: strictly
above `b` the finalized tip would be two slots below a block of the store (`store_F_slot`). The
comparability step at cut `j + 1` from the locks up to cut `j` is
`voterFinalized_comparable_before` (FinalizedBefore.lean). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The finalized tip of an honest cut store, two slots after the candidate, is below it in the
honest tree.** -/
theorem finalized_anc_candidate_run_two [ep.Stock] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z) {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r (resetCut r g) Q rh) {b : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hbx : b ∈ (Reads.atCut r x i).node.fg.tree)
    (hbh : rh < ((Reads.atCut r x i).node.fg.σ b.root).h) {y : V} {j : Nat}
    (hj : j ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime j))
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root b.root)
    (hslot : ∀ B ∈ (Reads.atCut r y j).node.fg.tree, B.slot ≤ b.slot + 2) :
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F b := by
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨hR, hBd, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)
  have hFm := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  rcases voterFinalized_comparable hv hnc hD hA hi hx hbx hbh hj hy hlines with h | h
  · have hbF := store_anc_of_held_anc hcoh (h.mono honestBlocks_subset_held) hFm
    rcases AC.slot_lt_of_store_anc hBd hbF with rfl | hlt
    · exact .refl
    rcases store_F_slot hR with hg | ⟨W, hW, hFW⟩
    · have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hR
      have hFg := hacc.2.1.1 hFm hacc.2.2.1 hg
      rw [hFg] at hlt
      exact absurd hlt (by simp [Goldilocks.Params.genesisBlock])
    · have := hslot W hW
      omega
  · exact h

section Before

open FGProjection.RunCuts

/-- **The finalized tip after an event, two slots after the candidate, is below it**, with the
locks only up to the cut before the event. -/
theorem finalized_anc_candidate_before_two [ep.Stock] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z) {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r (resetCut r g) Q rh) {b : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hbx : b ∈ (Reads.atCut r x i).node.fg.tree)
    (hbh : rh < ((Reads.atCut r x i).node.fg.σ b.root).h) {y : V} {j : Nat}
    (hj : j + 1 ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime (j + 1)))
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root b.root)
    (hbj : b ∈ (Reads.atCut r y (j + 1)).node.fg.tree)
    (hslot : ∀ B ∈ (Reads.atCut r y (j + 1)).node.fg.tree, B.slot ≤ b.slot + 2) :
    (Reads.atCut r y (j + 1)).node.fg.Anc (Reads.atCut r y (j + 1)).node.fg.F b := by
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨hR, hBd, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))
  have hFm := (Goldilocks.Store.cache_invariants _ _ _ _ hR).1
  rcases voterFinalized_comparable_before hv hnc hD hA hi hx hbx hbh hj hy hlines with h | h
  · have hbF := store_anc_of_held_anc hcoh (h.mono honestBlocks_subset_held) hFm
    rcases AC.slot_lt_of_store_anc hBd hbF with rfl | hlt
    · exact .refl
    rcases store_F_slot hR with hg | ⟨W, hW, hFW⟩
    · have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hR
      have hFg := hacc.2.1.1 hFm hacc.2.2.1 hg
      rw [hFg] at hlt
      exact absurd hlt (by simp [Goldilocks.Params.genesisBlock])
    · have := hslot W hW
      omega
  · exact store_anc_of_held_anc hcoh (h.mono honestBlocks_subset_held) hbj

end Before

end Consensus.EpbsGoldilocks

end
