module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadsTargetSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- At an adjacent proposal, the source itself is the preceding-slot carrier.
Only the live branch needs FG viability and the anchor comparison in the
actual proposal frame. The finality branch uses the accepting store instead. -/
theorem adjacent_parent_of_heads_target (hclean : CleanRun r)
    {g a z : Time} {u j p : Nat} (hd : DrainedFrom r g rh a u z)
    {B C : Beacon (Fintype.card V)}
    (hC : HonestProposal r j C) (hslot : C.slot = B.slot + 1)
    (hu : u ≤ B.slot) (hz : slotStart r C.slot ≤ z)
    (headsTargetProposal : ∀ b i, EmittedAt r b i → b.slot = B.slot →
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon → b.target = ⟨B.root, .pending⟩)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key C.proposer) j))}
    (he : (eventLog r (r.2.key C.proposer) j)[p]? = some e) (hc : e.cut = .fg (.block C true)) :
    let y := r.2.key C.proposer
    let pre := fgBeforeCall r y j p
    let L := proposalRead ep r j y (slotStart r C.slot)
    let raw := Goldilocks.Node.frame L.node
    let Φ := eraseFrame raw
    let A := eraseState L.node.ac
    (Goldilocks.Anc (HonestBlocks r) B pre.F ∨
      B ∈ raw.viableTree raw.tree ∧
        (∀ x d, (AC.walk (Family.params L) A Φ (slotStart r C.slot) true).1.tallies.head?.bind
          Tally.walkDomain = some (x, d) →
          Extends Φ ⟨B.root, .pending⟩ x ∨ Extends Φ x ⟨B.root, .pending⟩)) →
    ∃ P ∈ HonestBlocks r, C.parent = some P.root ∧ Goldilocks.Anc (HonestBlocks r) B P ∧
      P ∈ pre.tree := by
  intro y pre L raw Φ A hcase
  have hstart : slotStart r C.slot = slotStart r B.slot + 4 * r.1.ΔAC := by
    rw [hslot, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one, slotStart]
  have hΔ := r.1.ΔAC_pos
  have hk := ep.two_le_k
  have hgk := gstSlot_add_le_of_drained hd
  have hgst : g ≤ slotStart r (B.slot - 1) := (gst_le_of_drained hd).trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) (by linarith))
  have hgz : g ≤ slotStart r B.slot := hgst.trans (mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (Nat.sub_le _ _)) (by linarith))
  refine held_parent_of_drained_accept_of_slotStart hclean hd hC hslot hgz hz he hc ?_
  rcases hcase with hfin | ⟨hViable, hAnchor⟩
  · exact Or.inl hfin
  have hfg : L.node.fg = (Reads.atCut r y j).node.fg := proposalRead_fg_of_pos r y j (by omega)
  have hj := (List.getElem?_eq_some_iff.mp hC.1.1).1
  have hHon : r.2.point.HonestAt y (r.2.cutTime j) := by
    intro hf
    apply hC.2 (r.2.faultyAt_mono ?_ hf)
    have ht := proposed_evtTime hC.1
    exact (cutTime_le hclean.1 (Nat.le_succ j) hj).trans
      (ht.symm ▸ le_add_of_nonneg_right hΔ.le)
  have hB : B ∈ HonestBlocks r := store_subset_honestBlocks hclean.1 hj.le hHon
    (hfg ▸ hViable.1.1)
  exact Or.inr ⟨hfg, B, hViable, .refl, by omega, hAnchor,
    opening_directional_majority hclean hd hB (by omega) hgst (by linarith) headsTargetProposal⟩

end Consensus.EpbsGoldilocks

end
