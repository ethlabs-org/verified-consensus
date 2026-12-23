module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Adjacent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadsAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalParent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FinalParentLineRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedOpening
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Healing after the reset in a drained run

`heal_after_reset_of_drained`: in a clean run drained from slot `u`, let `B` and `C` be honest
proposals with `u ≤ B.slot < C.slot` and `slotStart(C.slot) + 6ΔAC ≤ z`. Then `C` extends `B`
(`HealedFrom`). There is no named input. The adjacent proposal's own engine view,
`AdjacentViews` (its accepting floor above the earlier proposal, or that proposal viable in its
proposal frame and comparable with its walk domain), is proved at gap one
(`adjacentViews_of_drained`).
Honest HEADs of a post-drain proposal's slot target it (`heads_target_proposal_of_drained`); the
gap-two and later parent transfer follows from that (`finalParentTransfer_of_line`,
`finalGapTwoInputs_of_heads`, `finalParentLine_of_heads`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The adjacent proposal's engine view.** For honest proposals `B` and `C` of
adjacent slots from the drained slot `u` on, with `ts(C.slot) + 6Δ ≤ z`, at `C`'s own accepting
call `p`: `B` is below the call store's finalized block, or `B` is in the viable tree of `C`'s
proposal frame at `ts(C.slot)` and every walk-domain node of that proposal walk is comparable with
`⟨B, PENDING⟩`. -/
def AdjacentViews (r : (epbsSystem ep V).Run) (u : Nat) (z : Time) : Prop :=
  ∀ i j B C, HonestProposal r i B → HonestProposal r j C → u ≤ B.slot →
    C.slot = B.slot + 1 → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
    ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r (r.2.key C.proposer) j))),
      (eventLog r (r.2.key C.proposer) j)[p]? = some e → e.cut = .fg (.block C true) →
      let y := r.2.key C.proposer
      let L := proposalRead ep r j y (slotStart r C.slot)
      let raw := Goldilocks.Node.frame L.node
      let Φ := eraseFrame raw
      let A := eraseState L.node.ac
      Goldilocks.Anc (HonestBlocks r) B (fgBeforeCall r y j p).F ∨
        B ∈ raw.viableTree raw.tree ∧
          (∀ x d, (AC.walk (Family.params L) A Φ (slotStart r C.slot) true).1.tallies.head?.bind
            Tally.walkDomain = some (x, d) →
            Extends Φ ⟨B.root, .pending⟩ x ∨ Extends Φ x ⟨B.root, .pending⟩)

open Goldilocks Family in
/-- **The adjacent proposal views in a drained run.** The gap-one analogue of
`finalGapTwoInputs_of_heads`, with the earlier proposal `B` as its own carrier and the
predecessor slot `B.slot`: `B` is high (`highAt_proposal_of_drained`), every high joint lock
before `C`'s proposal is on `B`'s line (`highLock_rootsComparable_of_drained_heads`), and the
honest HEADs of `B.slot` extend `⟨B, PENDING⟩` (`slotBallotsAbove_of_heads`), so `B` is below
the accepting floor or viable at the proposal read (`final_seed_viable_or_below_floor_of_lines`).
In the viable case those HEADs are a majority of held supporting views of the proposal walk
(`proposal_votes_of_emitted_casts`), and every recent live lock is comparable with `B`
(`final_recent_lock_comparable_of_next_ballots`), so the walk anchor is comparable with `B`
(`proposer_anchor_of_directional_votes`). -/
theorem adjacentViews_of_drained {g a z : Time} {u : Nat} (hclean : CleanRun r)
    (hd : DrainedFrom r g rh a u z) :
    AdjacentViews r u z := by
  intro i j B C hB hC hu hslot hz p e he hc y L raw Φ A
  classical
  obtain ⟨hv, hnc⟩ := hclean
  have : Nonempty V := ⟨y⟩
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have hgk := gstSlot_add_le_of_drained hd
  have hpos : 0 < B.slot := by omega
  have hstep : slotStart r C.slot = slotStart r B.slot + 4 * r.1.ΔAC := by
    rw [hslot]; simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hzC : slotStart r C.slot ≤ z := by linarith
  have hHT := heads_target_proposal_of_drained hv hnc hd hB hu (by linarith)
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hpos
  have hsb := slotBallotsAbove_of_heads hv hnc hB hpos hHT
  have high := highAt_proposal_of_drained hv hnc hd hB hu (by linarith)
  have hcall := isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1
  have hclose : slotStart r (B.slot + 1) + 2 * r.1.ΔAC ≤ z := by rw [← hslot]; linarith
  have lines : ∀ l n, n ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh l n →
      RootsComparable r l.target.root B.root := fun l n hn hl =>
    highLock_rootsComparable_of_drained_heads hv hnc hd hB hu hHT hclose hl
      (by have := hcall.1; omega) ((cutTime_le hv (by omega) (Nat.succ_le_of_lt hcall.1)).trans
        ((proposed_evtTime hC.1).trans_le hzC))
  have hg1 : g ≤ 4 * r.1.ΔAC * (B.slot - 1 : Nat) := (gst_le_of_drained hd).trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega))
      (Int.mul_nonneg (by decide) hΔ.le))
  have hg : g ≤ slotStart r B.slot := hg1.trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.sub_le ..)) (by linarith))
  have hfg : L.node.fg = (Reads.atCut r y j).node.fg := proposalRead_fg_of_pos r y j (by omega)
  have half := committeeHonestHalf_of_healthy_gst hv hd.healthy hg
  obtain ⟨H, hH, majority, casts⟩ := opening_directional_majority ⟨hv, hnc⟩ hd hBH hpos hg1
    (by linarith) (fun b i he hs _ => headsTargetProposal_iff.mp hHT b i he hs)
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  obtain ⟨-, b, ib, -, hbs, hb, hdir⟩ := casts k hk
  rcases final_seed_viable_or_below_floor_of_lines (hd.run ⟨hv, hnc⟩)
      hd hBH high hC hslot hg hzC hb hbs hdir lines he with hfloor | viable
  · exact Or.inl hfloor
  have votes := proposal_votes_of_emitted_casts ⟨hv, hnc⟩ hd hC hslot hg hzC hcall H
    hfg viable casts
  obtain ⟨_, hR, _, hF, _⟩ := frame_wellFormed_atCut r y j
  rw [show eraseFrame (Node.frame (Reads.atCut r y j).node) = Φ from
    congrArg (fun st => eraseFrame (Store.toFrame st)) hfg.symm] at hR hF
  have hmajority : (params L).committeeSize ≤ 2 * H.card := by
    change min (Fintype.card V) ep.headSeats ≤ 2 * H.card
    rw [← Compat.headCommittee_card hv B.slot]
    exact majority.le
  have hslotL : (params L).slot (slotStart r C.slot) = B.slot + 1 :=
    congrArg (slotStart r) hslot ▸ Consensus.EpbsGoldilocks.Family.slot_slotStart L B.slot
  have recent := final_recent_lock_comparable_of_next_ballots ⟨hv, hnc⟩ hC hslot half
    (fun b i hb hh hseat hbs => nextBallotsAbove_iff.mp hsb b i hb hh hseat hbs) viable.1
  refine Or.inr ⟨viable, ?_⟩
  refine proposer_anchor_of_directional_votes hR (hF _ ⟨eraseBlock B, ⟨B, viable.1, rfl⟩, rfl⟩) H
    hmajority (fun k hk => ?_) ?_
  · obtain ⟨b, held, key, support, path, _⟩ := votes k hk
    exact ⟨b, support, held, key, path⟩
  · intro l hl hls
    change (params L).slot (slotStart r C.slot) - 1 ≤ l.slot at hls
    rw [hslotL, Nat.add_sub_cancel] at hls
    exact recent l hl hls

/-- **Healing after the reset in a drained run** (`HealedFrom`), with no named input:
the adjacent proposal views from `adjacentViews_of_drained`, HEAD targets from
`heads_target_proposal_of_drained`, and the short-horizon parent transfer from them
(`finalParentTransfer_of_line`). -/
theorem heal_after_reset_of_drained (r : (epbsSystem ep V).Run) (g : Time) (rh : Nat)
    (a : Time) (u : Nat) (z : Time)
    (hclean : CleanRun r) (hd : DrainedFrom r g rh a u z) :
    HealedFrom r u z := by
  have heads : ∀ u i (C : Beacon (Fintype.card V)), RunHealthy r g → DrainedFrom r g rh a u z →
      HonestProposal r i C → u ≤ C.slot → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      HeadsTargetProposal r C := fun u i C run hd' hC hu hz =>
    have : Nonempty V := ⟨r.2.key C.proposer⟩
    heads_target_proposal_of_drained run.clean.1 run.clean.2 hd' hC hu
      (by linarith [r.1.ΔAC_pos])
  refine heal_after_reset_of_short_horizon hd hclean
    (finalParentTransfer_of_line r (finalGapTwoInputs_of_heads heads)
      (finalParentLine_of_heads heads)) fun i j B C hB hC hu hslot hz p e he hc => ?_
  have hΔ := r.1.ΔAC_pos
  have hmono : slotStart r B.slot ≤ slotStart r C.slot :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) (by linarith)
  obtain ⟨P, hP, hpar, hBP, _⟩ := adjacent_parent_of_heads_target hclean hd hC hslot hu
    (by linarith) (fun b k hb hs _ =>
      headsTargetProposal_iff.mp (heads u i B (hd.run hclean) hd hB hu (by linarith)) b k hb hs)
    he hc (adjacentViews_of_drained hclean hd i j B C hB hC hu hslot hz p e he hc)
  exact ⟨P, hP, hpar, hBP⟩

/-- **`HealthyReadPoint.proposal` in a clean, admissible run**, with no named input and without
the healed field. The opening's honest HEADs are unanimous (`openingHeadUnanimous_of_drained`),
its raw heads are covered at every ready read after `ts(B.slot) + 6Δ`
(`healedOpeningCovers_of_drained`), and those two give the proposal at every such confirmed read
(`healed_opening_read_heads`). The proposal's `6Δ` margin above `max g 0` covers the `4Δ` these
need, and the read itself gives `ts(B.slot) + 6Δ ≤ z`. The proposer's ready read is unused. -/
theorem healthyReadPoint_proposal_of_drained :
    ∀ (r : (epbsSystem ep V).Run) g rh a i B z,
      CleanRun r → HonestProposal r i B → ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      DrainedFrom r g rh a B.slot z → max g 0 + 6 * r.1.ΔAC ≤ evtTime r i →
      ∀ y t, evtTime r i + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
        RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y t) := by
  intro r g rh a i B z hclean hB _ hd margin6 y t ht htz hy
  have hΔ := r.1.ΔAC_pos
  have margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i := by linarith
  have deadline : evtTime r i + 6 * r.1.ΔAC ≤ z := ht.trans htz
  have unanimous := openingHeadUnanimous_of_drained hclean hB margin deadline hd
  exact healed_opening_read_heads hclean hB margin deadline hd unanimous
    (healedOpeningCovers_iff.mp
      (healedOpeningCovers_of_drained hclean hB margin deadline hd unanimous))
    y t ht htz hy

end Consensus.EpbsGoldilocks

end
