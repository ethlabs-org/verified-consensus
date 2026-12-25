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
release duty is quiet at the next cut (`cutOK_atCut`), so it has released for the slot, and the
block it released for is the only one of the slot, its own. So it holds the envelope of the block
at that cut (`ownEnvelope_held`), which it signed in the same event or before. -/

namespace Consensus.EpbsGoldilocks

open Family Wire

variable {ep : EpbsParams}

/-- A proposal with the proposer's own bid commits to the node's input. -/
private theorem proposal_self_digest {sp : Goldilocks.AC.ACParams} {A A' : State sp.n}
    {Φ : Frame sp.n} {t : Time}
    {d : Goldilocks.DutyHead sp.n (List (Goldilocks.FG.Att sp.n)) (Header sp.n)} {h : Header sp.n}
    (hp : AC.proposal sp A Φ t = (A', some (d, h))) (hb : h.bid.builder = A.proposerKey) :
    h.bid.digest = A.input := by
  classical
  unfold AC.proposal at hp
  split at hp
  · cases hp
  rcases hW : AC.walk sp A Φ t true false with ⟨U, H, d₀⟩
  rw [hW] at hp
  dsimp only at hp
  simp only [Prod.mk.injEq, Option.some.injEq] at hp
  obtain ⟨-, -, rfl⟩ := hp
  dsimp only at hb ⊢
  cases ho : (A.offers.filter fun b =>
      decide (b.slot = sp.slot t ∧ b.builder ≠ A.proposerKey)).head? with
  | none => rfl
  | some b =>
    have hm := (List.mem_filter.mp (List.mem_of_mem_head? ho)).2
    simp only [decide_eq_true_eq] at hm
    rw [ho] at hb
    exact absurd hb hm.2

/-- An item that a proposal duty sends with the proposer's own bid commits to its input. -/
private theorem propose_self_digest {p : Model.Public} {L : Local ep p} {s : Nat} {it : Item p.n}
    {args : List (Object p.n)} (h : (Model.Msg.item it, args) ∈ (Family.act L (.propose s)).2)
    (hk : L.node.ac.proposerKey = L.key) (hb : it.header.bid.builder = L.key) :
    it.header.bid.digest = it.input := by
  classical
  simp only [Family.act] at h
  split at h
  · cases h
  · rename_i d₀ d h₀ hp
    obtain rfl := Model.Msg.item.inj (Prod.mk.inj (List.mem_singleton.mp h)).1
    change (chosenBid L s d.head.root h₀).builder = _ at hb
    change (chosenBid L s d.head.root h₀).digest = L.node.ac.input
    rcases chosenBid_cases L s d.head.root h₀ with hc | hc <;> rw [hc] at hb ⊢
    refine proposal_self_digest (sp := params L) (A := eraseState L.node.ac)
      (Φ := eraseFrame (Goldilocks.Node.frame L.node)) (t := L.time) (d := d) (h := h₀)
      (Prod.ext rfl hp) (hb.trans hk.symm)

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
  obtain ⟨b, hb, hbs⟩ := released_of_quiet (cutOK_iff.mp (cutOK_atCut r hv y (i + 1))).2.1 hBu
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
  refine ⟨ownEnvelope B, ⟨hown.symm, rfl, rfl, ?_⟩, hheld hky.symm⟩
  -- the bid of the proposal commits to the input
  obtain ⟨-, o', ho', it, hm, ha, hbeq⟩ := hB.1
  have hsl : it.slot = B.slot := (congrArg Goldilocks.Block.slot hbeq).symm
  obtain ⟨-, ⟨args, hmem, -⟩, -, -, hQ⟩ := released_item_propose_read hs0 htick ho' hm
  have hkeyL := hQ (fun U => OffersOk U ∧ U.key = B.proposer)
    (fun U d h => ⟨h.1.act d, (congrArg Prod.fst (act_key_time U d)).trans h.2⟩)
    (fun U o ds h => ⟨h.1.recordOwn o ds,
      (congrArg Prod.fst (recordOwn_key_time U o ds)).trans h.2⟩)
    (fun U u tx h => ⟨(offersOk_iff _).mpr ((offersOk_iff U).mp h.1), h.2⟩)
    ⟨offersOk_atCut r y i, (atCut_key r y i).trans hky⟩
  have hd := propose_self_digest hmem ((offersOk_iff _).mp hkeyL.1).1 (by
    rw [hkeyL.2, ← hown]; exact congrArg (fun C => C.acPayload.bid.builder) hbeq.symm)
  have h1 : B.acPayload.bid.digest = it.header.bid.digest :=
    congrArg (fun C => C.acPayload.bid.digest) hbeq
  have h2 : B.input = it.input := congrArg Goldilocks.Block.input hbeq
  change B.input = _
  rw [h1, h2, hd]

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
