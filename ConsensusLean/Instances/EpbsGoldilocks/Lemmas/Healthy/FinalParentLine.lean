module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalParent
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The proposal walk line from next-slot ballots

At any gap of at least two, the predecessor committee's ballots above an earlier
honest proposal `C` put the later proposer's walk above `C`, once `C` is viable in
the proposal frame. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

/-- After the drain, the slot `s` before a proposal is served: the start of slot `s - 1` is after
`g`, and slot `s` ends its first three delays by `z`. -/
private theorem predecessor_window {g a z : Time} {u c d s : Nat}
    (drained : DrainedFrom r g rh a u z) (hu : u ≤ c) (hs : d = s + 1) (hc : c < s)
    (hz : slotStart r d ≤ z) : g ≤ slotStart r (s - 1) ∧ g ≤ slotStart r s ∧
      slotStart r s + 3 * r.1.ΔAC ≤ z := by
  have hΔ := r.1.ΔAC_pos
  have mono : Monotone (slotStart r) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.mul_nonneg (by decide) hΔ.le)
  have hg : g ≤ slotStart r (s - 1) := (gst_le_of_drained drained).trans (mono (by omega))
  refine ⟨hg, hg.trans (mono (Nat.sub_le _ _)), ?_⟩
  simp only [hs, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hz ⊢
  linarith only [hz, hΔ]

open Goldilocks Family in
/-- **Proposal walk line from next-slot ballots.** Let `D` be an honest proposal of slot
`s + 1` and `C` an earlier honest proposal with `u ≤ C.slot < s`, in the drained window
(`slotStart D.slot ≤ z`). If every horizon-honest seat of committee `s` casts its slot-`s`
ballot above `⟨C, PENDING⟩` in the honest tree (`NextBallotsAbove C.root s`, unfolded) and
`C` is viable in the proposer's frame, then the proposer's walk head lies in that frame, extending
`⟨C, PENDING⟩`. This is the gap-two argument without its timing specialisation. -/
theorem proposal_walk_line_of_next_ballots {g a z : Time} {u j s : Nat}
    (healthy : RunHealthy r g) (drained : DrainedFrom r g rh a u z)
    {C D : Beacon (Fintype.card V)} (proposed : HonestProposal r j D)
    (hu : u ≤ C.slot) (hs : D.slot = s + 1) (hCs : C.slot < s) (hz : slotStart r D.slot ≤ z)
    (hcall : IsCall r (r.2.key D.proposer) j)
    (next : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.signer ∈ r.2.sel (.c1 s) → c.slot = s → RunExtends r ⟨C.root, .pending⟩ c.target) :
    let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
    let Φ := Node.frame L.node
    let w := AC.walk (params L) (eraseState L.node.ac) (eraseFrame Φ) (slotStart r D.slot) true
    C ∈ Φ.viableTree Φ.tree →
    ∃ B ∈ Φ.tree, Φ.tree ⊆ HonestBlocks r ∧ Anc (HonestBlocks r) C B ∧
      w.2.2.head ∈ (eraseFrame Φ).tree ∧ Extends (eraseFrame Φ) ⟨B.root, .pending⟩
        ⟨w.2.2.head.root, w.2.1.status⟩ := by
  intro L raw w viable
  classical
  let y := r.2.key D.proposer
  have hv := healthy.clean.1
  have : Nonempty V := ⟨y⟩
  obtain ⟨hg₀, hg, hdeadline⟩ := predecessor_window drained hu hs hCs hz
  have hfg : L.node.fg = (Reads.atCut r y j).node.fg :=
    proposalRead_fg_of_pos r y j (proposed_slot_pos proposed.1)
  have half : CommitteeHonestHalf r s := committeeHonestHalf_of_healthy_gst hv healthy.healthy hg
  have emits := honest_seat_casts hv drained.le_horizon healthy.healthy.awake s (by omega) hg₀
    hdeadline
  let seats := r.2.sel (.c1 s)
  let H := seats.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have size : seats.card = (params L).committeeSize := Compat.headCommittee_card hv s
  have hFault : 2 * (seats \ H).card < seats.card := by
    have h := committeeHonestHalf_iff.mp half s le_rfl
      (by linarith only [hdeadline, drained.le_horizon, r.1.ΔAC_pos,
        (show slotStart r s = 4 * r.1.ΔAC * s from rfl)])
    rwa [Finset.filter_not, ← Compat.headCommittee_card hv s] at h
  have casts : ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧ ∃ b i, b.signer = k ∧
      b.slot = s ∧ EmittedAt r b i ∧ RunExtends r ⟨C.root, .pending⟩ b.target := by
    intro k hk
    obtain ⟨hseat, hh⟩ := Finset.mem_filter.mp hk
    obtain ⟨b, i, hb, rfl, bs⟩ := emits k hseat hh
    exact ⟨hh, b, i, rfl, bs, hb, next b i hb hh hseat bs⟩
  have votes := proposal_votes_of_emitted_casts healthy.clean drained proposed hs hg hz hcall H
    hfg viable casts
  let Φ := eraseFrame raw
  let A := eraseState L.node.ac
  let sp := params L
  let t := slotStart r D.slot
  have hΦ : Φ = eraseFrame (Node.frame (Reads.atCut r y j).node) := by
    change eraseFrame L.node.fg.toFrame = _
    rw [hfg]
    rfl
  obtain ⟨htree, hR, hFm, hF, _⟩ := frame_wellFormed_atCut r y j
  have hroots : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree := by
    rw [hΦ]; exact hR
  have floor : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨C.root, .pending⟩ := by
    rw [hΦ]
    exact hF _ ⟨eraseBlock C, hΦ ▸ ⟨C, viable.1, rfl⟩, rfl⟩
  have hmajority : sp.committeeSize ≤ 2 * H.card := by
    have h : (seats \ H).card + H.card = seats.card := by
      have h := Finset.card_sdiff_add_card_inter seats H
      rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at h
    rw [show sp.committeeSize = seats.card from size.symm]
    omega
  have hslot : sp.slot t = s + 1 := by
    change (params L).slot (slotStart r D.slot) = s + 1
    rw [hs]
    exact slot_slotStart L s
  have recent := final_recent_lock_comparable_of_next_ballots healthy.clean proposed hs half
    next viable.1
  have anchor := proposer_anchor_of_directional_votes hroots floor H hmajority
    (fun k hk => by
      obtain ⟨b, held, key, support, path, _⟩ := votes k hk
      exact ⟨b, support, held, key, path⟩)
    (fun l hl hls => by
      change sp.slot t - 1 ≤ l.slot at hls
      rw [hslot, Nat.add_sub_cancel] at hls
      exact recent l hl hls)
  have cut := proposed.cut_honest hv
  have hraw : raw.tree ⊆ HonestBlocks r := fun X hX =>
    store_subset_honestBlocks hv cut.1 cut.2 (hfg ▸ hX.1)
  have hpart : (AC.views sp A Φ t true).participants ⊆ seats := by
    rw [show AC.views sp A Φ t true = _ from proposal_views_eq (r := r) (j := j) hs]
    exact proposal_participants_seated hv proposed.1
  have hBs : (eraseBlock C).slot < sp.slot t := by
    rw [hslot]; exact Nat.lt_succ_of_lt hCs
  have hV : eraseBlock C ∈ Φ.viableTree Φ.tree := by
    obtain ⟨hB, hFB, W, hW, hv', hBW⟩ := viable
    exact ⟨⟨C, hB, rfl⟩, anc_erase hFB, eraseBlock W, ⟨W, hW, rfl⟩, ⟨W, hv', rfl⟩,
      anc_erase hBW⟩
  obtain ⟨hw, he⟩ := proposer_walk_extends_sampled_viable_carrier (Φ := Φ)
    (hΦ.symm ▸ htree) (hΦ.symm ▸ hR) (hΦ.symm ▸ hFm) hV hBs (hΦ.symm ▸ hF)
    (sampled_full_prefix_of_proposal (B := C) hv proposed.1 hfg) seats H
    (Finset.filter_subset _ _) hFault hpart votes anchor
  exact ⟨C, viable.1, hraw, .refl, hw, he⟩

open Goldilocks Family in
/-- **`FinalParentLine` from next-slot ballots and viability.** At gaps of at least three,
it suffices that the slot-`(D.slot - 1)` honest ballots lie above `⟨C, PENDING⟩` and that
`C` is either below the accepting floor or viable in the proposal frame. -/
theorem finalParentLine_of_next_ballots {g a z : Time}
    (inputs : ∀ u i j (C D : Beacon (Fintype.card V)), RunHealthy r g →
      DrainedFrom r g rh a u z → HonestProposal r i C → HonestProposal r j D → u ≤ C.slot →
      C.slot + 3 ≤ D.slot → slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
      ∀ p e, (eventLog r (r.2.key D.proposer) j)[p]? = some e → e.cut = .fg (.block D true) →
      (∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
        c.signer ∈ r.2.sel (.c1 (D.slot - 1)) → c.slot = D.slot - 1 →
        RunExtends r ⟨C.root, .pending⟩ c.target) ∧
        (Anc (HonestBlocks r) C (fgBeforeCall r (r.2.key D.proposer) j p).F ∨
          let raw := Node.frame (proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)).node
          C ∈ raw.viableTree raw.tree)) :
    FinalParentLine r g rh a z := by
  refine ⟨fun u i j C D healthy drained hC hD hu hgap hclose hz p e he hc => ?_⟩
  obtain ⟨next, hcase⟩ := inputs u i j C D healthy drained hC hD hu hgap hclose hz p e he hc
  refine hcase.imp id fun viable => ?_
  exact proposal_walk_line_of_next_ballots healthy drained hD hu
    (show D.slot = (D.slot - 1) + 1 by omega) (by omega) hz
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1) next viable

open Goldilocks Family in
/-- **`FinalParentLine` from next-slot ballots, a high source and its lock lines.** At gaps of
at least three it suffices that the slot-`(D.slot - 1)` honest ballots lie above
`⟨C, PENDING⟩` (`NextBallotsAbove`, unfolded), that `C` is high above the reset height, and
that every reset-family high lock written at an event `n ≤ j` (up to `D`'s proposal tick) has a
target root comparable with `C`'s. Viability of `C` in the proposal frame, or `C` below the
accepting floor, then follows from `final_seed_viable_or_below_floor_of_lines`. -/
theorem finalParentLine_of_lines {g a z : Time}
    (inputs : ∀ u i j (C D : Beacon (Fintype.card V)), RunHealthy r g →
      DrainedFrom r g rh a u z → HonestProposal r i C → HonestProposal r j D → u ≤ C.slot →
      C.slot + 3 ≤ D.slot → slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
      (∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
        c.signer ∈ r.2.sel (.c1 (D.slot - 1)) → c.slot = D.slot - 1 →
        RunExtends r ⟨C.root, .pending⟩ c.target) ∧
      HighAt r rh C.root ∧
      (∀ l n, n ≤ j → HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh l n →
        RootsComparable r l.target.root C.root)) :
    FinalParentLine r g rh a z := by
  refine finalParentLine_of_next_ballots
    fun u i j C D healthy drained hC hD hu hgap hclose hz p e he hc => ?_
  obtain ⟨next, high, lines⟩ := inputs u i j C D healthy drained hC hD hu hgap hclose hz
  refine ⟨next, ?_⟩
  have hs : D.slot = (D.slot - 1) + 1 := by omega
  have hv := healthy.clean.1
  have : Nonempty V := ⟨r.2.key D.proposer⟩
  obtain ⟨hg₀, hg, hdeadline⟩ := predecessor_window drained hu hs (by omega) hz
  obtain ⟨k, hseat, hh⟩ := exists_honest_seat hv (committeeHonestHalf_of_healthy_gst hv
    healthy.healthy hg) le_rfl (by linarith only [hdeadline, drained.le_horizon, r.1.ΔAC_pos,
      (show slotStart r (D.slot - 1) = 4 * r.1.ΔAC * (D.slot - 1 : Nat) from rfl)])
    (Fintype.card_pos_iff.mpr this)
  obtain ⟨b, ib, hb, rfl, hbs⟩ := honest_seat_casts hv drained.le_horizon healthy.healthy.awake
    (D.slot - 1) (by omega) hg₀ hdeadline k hseat hh
  have held := honestProposal_mem_honestBlocks hv healthy.clean.2 hC (proposed_slot_pos hC.1)
  exact final_seed_viable_or_below_floor_of_lines healthy drained held high hD hs hg hz hb hbs
    (next b ib hb hh hseat hbs) lines he

end Consensus.EpbsGoldilocks

end
