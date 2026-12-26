module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Paid
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Model.Laws

public section

/-! # An honest proposer that builds its own payload releases it at the start of the slot

The proposer's tick at the start of the slot stores its own block (`proposal_held_after`). Its
release duty is quiet at the next cut (`quietRelease_atCut`), so it has released for the slot, and
the block it released for is the only one of the slot, its own. So it holds the envelope of the
block at that cut (`ownEnvelope_held`), which it signed in the same event or before. -/

namespace Consensus.EpbsGoldilocks

open Family Wire

variable {ep : EpbsParams}

/-- **A quiet release has fired** when the node holds a block of its own for the slot of its
clock, with its own bid. -/
private theorem released_of_quiet {p : Model.Public} {L : Local ep p} (hq : QuietRelease L)
    {B : Beacon p.n} {u : Time} (hB : (B, u) ∈ L.node.ac.blocks) (hk : B.proposer = L.key)
    (hb : B.acPayload.bid.builder = L.key) (hs : B.slot = (params L).slot L.time)
    (hp : B.parent.isSome) : ∃ b ∈ L.released, b.slot = (params L).slot L.time := by
  classical
  by_contra hno
  have hany : L.released.any (·.slot == (params L).slot L.time) = false := by
    refine List.any_eq_false.mpr fun b hb' h => hno ⟨b, hb', beq_iff_eq.mp h⟩
  let cs := (L.node.ac.blocks.map Prod.fst).filter fun B =>
    B.acPayload.bid.builder == L.key && B.slot == (params L).slot L.time && B.parent.isSome
  have hBc : B ∈ cs := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hB, rfl⟩, by
    simp only [hb, hs, hp, beq_self_eq_true, Bool.and_self]⟩
  obtain ⟨D, hD⟩ : ∃ D, cs.reverse.find? (fun B => B.proposer == L.key) = some D := by
    refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr
      ⟨B, List.mem_reverse.mpr hBc, beq_iff_eq.mpr hk⟩)
  have hDk : D.proposer = L.key := by
    have := List.find?_some hD
    exact (beq_iff_eq (α := Fin p.n)).mp this
  have hDc : D ∈ cs := List.mem_reverse.mp (List.mem_of_find?_eq_some hD)
  rw [quietRelease_iff] at hq
  unfold Family.release at hq
  dsimp only at hq
  simp only [hany, Bool.false_eq_true, ite_false] at hq
  split at hq
  · rename_i hn
    have := List.find?_eq_none.mp hn D hDc
    simp only [decide_eq_true_eq, hDk, ite_true] at this
    exact this hD
  · have := congrArg List.length hq
    simp at this

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem proposed_parent {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) :
    B.parent.isSome := by
  obtain ⟨-, o, -, it, -, -, hb⟩ := hB
  exact Option.isSome_iff_exists.mpr ⟨_, congrArg Goldilocks.Block.parent hb⟩

/-- **After the tick at which it proposes, an honest proposer that builds its own payload holds the
envelope of its block.** -/
theorem ownEnvelope_held (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs0 : 0 < B.slot)
    (hown : B.acPayload.bid.builder = B.proposer) :
    ∃ P : Envelope (Fintype.card V), P.Binds B id ∧
      (Reads.atCut r (r.2.key B.proposer) (i + 1)).node.ac.holds P := by
  let y := r.2.key B.proposer
  let L := Reads.atCut r y (i + 1)
  have hΔ := r.1.ΔAC_pos
  have htick := hB.1.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp htick).1
  have hky : r.2.ownKey y = B.proposer := r.2.key.symm_apply_apply _
  have hkey : L.key = B.proposer := (atCut_key r y (i + 1)).trans hky
  have htime : L.time = 4 * r.1.ΔAC * B.slot := by
    obtain ⟨h1, h2⟩ := time_succ (r := r) (v := y) (i := i) (lo := 4 * r.1.ΔAC * B.slot)
      (hi := 4 * r.1.ΔAC * B.slot) (fun e he _ => by
        rw [htick] at he; cases he; exact ⟨le_rfl, le_rfl⟩) (Or.inr ⟨_, htick⟩)
    exact le_antisymm h2 h1
  have hslot : (params L).slot L.time = B.slot := by
    obtain ⟨s', hs'⟩ : ∃ s', B.slot = s' + 1 := ⟨B.slot - 1, by omega⟩
    rw [htime, hs']; exact Family.slot_slotStart L s'
  have hBt := proposal_held_after hv hnc hB hs0
  have hBu : ∃ u, (B, u) ∈ L.node.ac.blocks := by
    obtain ⟨⟨C, u⟩, hBu, hC⟩ := List.mem_map.mp ((store_header_retained r y (i + 1) B).mp hBt)
    exact ⟨u, (show C = B from hC) ▸ hBu⟩
  obtain ⟨u, hBu⟩ := hBu
  have hp : B.parent.isSome := proposed_parent hB.1
  have hh : Headers L := headers_atCut r y (i + 1)
  -- the node has released for the slot
  obtain ⟨b, hb, hbs⟩ := released_of_quiet (quietRelease_atCut r hv y (i + 1)) hBu
    hkey.symm (hown.trans hkey.symm) hslot.symm hp
  obtain ⟨e, he, heb, hep, hheld⟩ := paid_atCut hv y hil b hb
  -- for its own block, the only one of the slot
  have hcut : r.2.cutTime (i + 1) = 4 * r.1.ΔAC * B.slot := by
    simp only [Model.Run.cutTime, htick]; rfl
  have hy : r.2.point.HonestAt y (r.2.cutTime (i + 1)) := fun hf => hB.2 (r.2.faultyAt_mono (by
    rw [hcut]; exact le_add_of_nonneg_right hΔ.le) hf)
  obtain ⟨D, o, hDe, hDo, hoV⟩ := (heldBlock_signed hh he hep).1
  have hDs : D.slot = B.slot := by
    have h1 := ((headers_iff _).mp hh e he).1
    rw [← hslot, ← hbs, ← heb, ← h1, ← hDe]; rfl
  have hDB : D = B := signedProposal_eq_of_view hv hB.1 hDs hDo hoV hil hy hy
  have heB : e.1 = B := by
    have := ((headers_iff _).mp hh (B, u) hBu)
    rw [← hDe, hDB]
    obtain ⟨-, -, E, -, hE⟩ := this
    change eraseBlock E = B at hE
    rw [← hE]; exact eraseBlock_idem E
  rw [heB] at hheld
  exact ⟨ownEnvelope B, ⟨hown.symm, rfl, rfl, rfl⟩, hheld hky.symm⟩

/-- **An honest proposer that builds its own payload sends the envelope by the start of the
slot.** -/
theorem ownEnvelope_sent (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs0 : 0 < B.slot)
    (hown : B.acPayload.bid.builder = B.proposer) :
    ∃ j P, P.Binds B id ∧ SendOrAdmitAt r (r.2.key B.proposer) j (.envelope P) ∧
      evtTime r j ≤ 4 * r.1.ΔAC * B.slot := by
  obtain ⟨P, hPb, hP⟩ := ownEnvelope_held hv hnc hB hs0 hown
  obtain ⟨j, hj, hs⟩ := envelope_admitted hv _ hP
  have htick := hB.1.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp htick).1
  exact ⟨j, P, hPb, hs, (evtTime_mono hv (Nat.le_of_lt_succ hj) hil).trans
    (evtTime_of_getElem htick).le⟩

end Run

end Consensus.EpbsGoldilocks

end
