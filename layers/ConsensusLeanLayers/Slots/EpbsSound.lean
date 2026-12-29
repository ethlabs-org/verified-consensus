module
public import ConsensusLeanLayers.Slots.EpbsRunObligations
public import ConsensusLeanLayers.Slots.NamesProof
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts

public section

/-! # Blocks and finality of an ePBS run can be read as in `Slots/Names`

`sound` gives what `Slots/Names` asks of a run, so all its facts hold here. `isStore_atCut` and
`isStore_before` say at which moments the store of a node is one of the run. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

theorem Faithful.exec (hc : Faithful r) : (epbsSystem ep V).Valid r := ⟨hc.valid, hc.signed⟩

variable [Nonempty V]

/-- **A clean run gives what is asked.** -/
theorem sound (hc : Faithful r) : (reading r).Sound where
  held B := by
    constructor
    · rintro ⟨y, i, t, h, h0, h1, h2, hB⟩
      exact ⟨_, ⟨y, i, t, h, h0, h1, h2, rfl⟩, hB⟩
    · rintro ⟨_, ⟨y, i, t, h, h0, h1, h2, rfl⟩, hB⟩
      exact ⟨y, i, t, h, h0, h1, h2, hB⟩
  reachable := by
    rintro _ ⟨y, i, t, h, h0, h1, h2, rfl⟩
    exact reachable_atCut y i
  coherent := FGProjection.RunCuts.held_coherent r hc.exec hc.digests
    fun _ ⟨y, i, _, _, _, _, _, h⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, i, h⟩
  keys := r.2.key.injective

/-- **Its quorum rule is the stock one.** -/
theorem stock (hc : Clean r) : (reading r).Stock where
  quorum := hc.quorum _
  all := Nat.card_eq_fintype_card.symm

/-- **Names of blocks have an order**, with genesis below all. -/
theorem ordered (hc : Faithful r) : Ordered r := Reading.ordered (sound hc)

/-- The store of a node at a cut, if it is honest at some time after the events before. -/
theorem isStore_atCut {y : V} {i : Nat} {t : Time} (hi : i ≤ r.2.events.length) (h0 : 0 ≤ t)
    (hle : ∀ k < i, evtTime r k ≤ t) (hy : r.2.point.HonestAt y t) :
    (reading r).IsStore (Reads.atCut r y i).node.fg :=
  ⟨reachable_atCut y i, fun _ hB => ⟨y, i, t, hi, h0, hle, hy, hB⟩⟩

/-- The store before a call is the one that the library replays. -/
theorem before_fg (y : V) (k j : Nat) : (before r y k j).fg = fgBeforeCall r y k j := by
  unfold fgBeforeCall
  refine List.foldl_ext _ _ _ fun st e _ => ?_
  cases h : e.cut with
  | ac a => rfl
  | fg a => rcases a with ⟨B, _ | _⟩ | _ | _ <;> rfl

/-- The store of a node inside one of its events. -/
theorem isStore_before (hc : Faithful r) {y : V} {k : Nat} (hk : k < r.2.events.length)
    (hy : r.2.point.HonestAt y (evtTime r k)) (j : Nat) :
    (reading r).IsStore (before r y k j).fg := by
  obtain ⟨hR, z, n, t, hn, h0, -, hle, hz, hsub⟩ := honestStore_iff.mp
    (honestStore_beforeCall hc.exec (hn := Fintype.card_pos) hk le_rfl hy j)
  rw [before_fg]
  exact ⟨hR, fun _ hB => ⟨z, n, t, hn, h0, hle, hz, hsub hB⟩⟩

end Consensus.Layers.Slots.EpbsRun
end
