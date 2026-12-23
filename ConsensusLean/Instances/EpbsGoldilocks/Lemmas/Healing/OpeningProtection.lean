module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WarmCarry
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarryPrior
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSources
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress

/-! # Opening protection on the healed path

The two protection premises of `healed_read_of_healedQ` (Outcome/ReadCoverage.lean): at the
opening's regular deadline `d = ts(B.slot) + 6Δ` every ready reader's refined prefix protects the
opening `x = ⟨B, PENDING⟩` (`batch`), and every later event of a ready reader up to `z` keeps it
protected (`keep`). The batch half is `protectedPrefixAt_batch_targets`
(Healthy/ReadProtection.lean) at the reader's actual regular call; its run-level inputs are the
opening's HEAD unanimity (`OpeningHeadUnanimous`), the opening's comparability with the live locks,
and its line's viability (Healing/OpeningBatch.lean). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-! ### The opening's carry to later honest HEADs

`keep` needs every honest HEAD from the opening slot on to extend the opening. In the opening slot
this is the unanimity; later HEADs are above a warm honest proposal whose own slot's HEADs target it
(`ballotAbove_of_headsTarget`). -/

/-- The GST is by the start of the slot before one that starts `4Δ` after it. -/
private theorem gst_le_prev_slot {g : Time} {s : Nat} (hs : 0 < s)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s) : g ≤ slotStart r (s - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simp only [slotStart, Nat.succ_sub_one, Nat.cast_succ, mul_add, mul_one] at hg ⊢
  linarith [le_max_left g 0]

/-- An honest opening cast exists, of the opening's slot, targeting the opening, cast by
`ts(B.slot) + Δ`. -/
theorem opening_cast_of_drained (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    (deadline : slotStart r B.slot + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z) (unanimous : OpeningHeadUnanimous r B z) [Nonempty V] :
    ∃ a j, EmittedAt r a j ∧ a.slot = B.slot ∧ a.target = ⟨B.root, .pending⟩ ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC := by
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hs := proposed_slot_pos hB.1
  have hF := committeeHonestHalf_of_healthy_gst hv hD.healthy (σ := B.slot)
    (show g ≤ slotStart r B.slot by linarith [le_max_left g 0])
  obtain ⟨k, hk, hkh⟩ := exists_honest_seat hv hF le_rfl
    (show slotStart r B.slot ≤ r.2.horizon by linarith [hD.le_horizon]) Fintype.card_pos
  obtain ⟨j, ha⟩ := openingCasts_of_unanimous hv hD.healthy hD.le_horizon hs
    (gst_le_prev_slot hs margin) (by linarith) ((openingHeadUnanimous_iff r B z).mp unanimous)
    k hk hkh
  exact ⟨_, j, ha, rfl, rfl, (emittedAt_time hv ha).2⟩

/-- **The opening is carried to every later honest HEAD.** Every honest HEAD of the opening's slot
or a later one, emitted by `z`, extends `⟨B, PENDING⟩`: the opening is a warm honest proposal
(`ballotAbove_of_headsTarget`). -/
theorem opening_carried (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z) (unanimous : OpeningHeadUnanimous r B z) :
    ∀ b j, EmittedAt r b j → B.slot ≤ b.slot → r.2.cutTime (j + 1) ≤ z →
      RunExtends r ⟨B.root, .pending⟩ b.target := by
  intro b j hb hle hjz
  have hv := hclean.1
  have hnc := hclean.2
  have hΔ := r.1.ΔAC_pos
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  have htime := proposed_evtTime hB.1
  rw [htime] at margin deadline
  have hs := proposed_slot_pos hB.1
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hs
  rcases hle.eq_or_lt with heq | hlt
  · rw [emitted_opening_target hv unanimous hb heq.symm hjz]
    exact ⟨B, hBH, .refl⟩
  have hcasts : HeadsTargetProposal r B := headsTargetProposal_iff.mpr fun c k hc hcs => by
    refine emitted_opening_target hv unanimous hc hcs ((emittedAt_time hv hc).2.trans ?_)
    rw [hcs]
    change slotStart r B.slot + r.1.ΔAC ≤ z
    linarith
  obtain ⟨a, k, ha, has, -, hak⟩ :=
    opening_cast_of_drained hclean hB margin deadline hD unanimous
  have hF := committeeHonestHalf_of_healthy_gst hv hD.healthy (g_le_floor g _ (by linarith))
  have hK := jointCarryStep_of_rowSources hv hnc (g := g) (rh := rh)
    (fun _ _ _ hdr _ => castRowSources_of_drained hv hnc hdr)
  have hcut : r.2.cutTime (i + 1) ≤ slotStart r B.slot + r.1.ΔAC := htime.trans_le (by linarith)
  exact runExtends_pending_of_ballotAbove hv hnc (ballotAbove_of_headsTarget hv hnc hD hF hK hBH
    hcasts hs le_rfl (gst_le_prev_slot hs margin)
    ⟨_, i + 1, (List.getElem?_eq_some_iff.mp hB.1.1).1,
      fun hbad => hB.2 (r.2.point.faultyAt_mono hcut hbad), proposal_held_after hv hnc hB hs, hcut⟩
    ⟨a, k, ha, has, hak.trans (show slotStart r B.slot + r.1.ΔAC ≤ z by linarith)⟩ b j hb hjz hlt)

/-! ### `keep`: the records written after the opening -/

/-- A drain at any slot is a drain at the reset's drain time. -/
theorem drainedFrom_drainTime {g aR z : Time} {u : Nat} (hD : DrainedFrom r g rh aR u z) :
    DrainedFrom r g rh aR (drainTime ep r aR) z := by
  refine { hD with margin := ?_, drain := le_rfl }
  have hΔ := r.1.ΔAC_pos
  have hcut := hD.bound.cut_lt_reset hD.reset.isReset
  have hdrain := (slotStart_drain_bounds (ep := ep) (r := r) (resetCut_nonneg.trans hcut.le)).1
  have hg := g_le_ts_of_floor (g := max g 0) hΔ le_rfl
  change 4 * r.1.ΔAC * ((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) < aR at hcut
  change g ≤ slotStart r (drainTime ep r aR) - r.1.ΔAC
  push_cast at hg hcut
  linarith [le_max_left g 0]

/-- **Every confirmation since the drain time is comparable with the opening.** A confirmation of
slot `m` at an honest event by `z` is below a counted ballot of slot `m`
(`carriedOn_confLock_drained`, from the drain time): from the opening slot on this ballot extends
the opening (`opening_carried`); an older slot's confirmation is below every opening-slot ballot,
hence below the opening. -/
theorem opening_confirmations_comparable (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z) (unanimous : OpeningHeadUnanimous r B z) :
    ∀ v e p x m, ConfirmedEventAt r v e p x m → slotStart r (drainTime ep r aR) ≤ evtTime r e →
      evtTime r e ≤ z → r.2.point.HonestAt v (evtTime r e) →
      CompatibleNodes r ⟨B.root, .pending⟩ x := by
  intro v e p x m hconf hde hez hvh
  have hv := hclean.1
  have hnc := hclean.2
  have hΔ := r.1.ΔAC_pos
  have : Nonempty V := ⟨v⟩
  have htime := proposed_evtTime hB.1
  have hDdt := drainedFrom_drainTime hD
  obtain ⟨⟨c, j, hc, hcs, hcj, hxc⟩, hlater, -⟩ := carriedOn_iff.mp
    (carriedOn_confLock_drained hv hnc hDdt (Int.le_sub_one_of_lt (gst_margin_of_drained hDdt))
      (sub_add_cancel _ _).ge) v e p x m hconf (Int.sub_one_lt_of_le hde) hez hvh trivial
  rcases lt_or_ge m B.slot with hlt | hge
  · obtain ⟨a, k, ha, has, hat, hak⟩ := opening_cast_of_drained hclean hB (htime ▸ margin)
      (htime ▸ deadline) hD unanimous
    rw [htime] at deadline
    exact Or.inr (hat ▸ hlater a k ha (has ▸ hlt)
      (hak.trans (show slotStart r B.slot + r.1.ΔAC ≤ z by linarith)))
  · have hBc := opening_carried hclean hB margin deadline hD unanimous c j hc (hcs ▸ hge)
      (hcj.trans hez)
    exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc hBc hxc)

/-! ### The opening in later confirmed reads, through the raw head -/

/-- **The opening is in every later confirmed read** (the third conjunct of
`healed_read_of_healedQ`): a reader ready at `t` with `evtTime i + 6Δ ≤ t ≤ z` confirms above
`⟨B, PENDING⟩`. The reader is ready at `d` (`readyRead_batch_of_drained`), where the opening is
below its record or floor (the `batch` protection); every later confirmation is comparable with
the opening (`opening_confirmations_comparable`); and `head` covers the opening at the read cut
(the shared head-cover input). -/
theorem healed_opening_read (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z) (unanimous : OpeningHeadUnanimous r B z)
    (batch : ∀ y, ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC) →
      ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut
        (slotStart r B.slot + 6 * r.1.ΔAC)) ⟨B.root, .pending⟩)
    (head : ∀ y t, slotStart r B.slot + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      HealedHeadCovers r y (((epbsSystem ep V).trace r).endCut t) ⟨B.root, .pending⟩) :
    ∀ y t, evtTime r i + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y t) := by
  intro y t ht htz ready
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have htime := proposed_evtTime hB.1
  have hdt : slotStart r B.slot + 6 * r.1.ΔAC ≤ t := by simpa only [htime] using ht
  let d := slotStart r B.slot + 6 * r.1.ΔAC
  let tr := (epbsSystem ep V).trace r
  have readyD := readyRead_batch_of_drained hD hdt ready
  have prot := batch y readyD
  obtain ⟨-, hkr⟩ := ready.readyCut_endCut hv
  obtain ⟨-, hjr⟩ := readyD.readyCut_endCut hv
  have hk : HonestCut r y (tr.endCut t) := ⟨hkr.1, hkr.2.1⟩
  have hj : HonestCut r y (tr.endCut d) := ⟨hjr.1, hjr.2.1⟩
  have hjk : tr.endCut d ≤ tr.endCut t := read_endCut_le hdt
  have hs : RunExtends r ⟨B.root, .pending⟩
        (Reads.atCut r y (tr.endCut d)).node.ac.latestConfirmed ∨ RunExtends r ⟨B.root, .pending⟩
        ⟨(Reads.atCut r y (tr.endCut d)).node.fg.F.root, .pending⟩ := by
    have hread := prot.runExtends_read_of_honest hv hj
    obtain ⟨-, atFloor | belowRecord⟩ := confirmedReadAtCut_record_or_floor r y (tr.endCut d)
    · exact Or.inr (atFloor ▸ hread)
    · exact Or.inl (runExtends_trans hread (runExtends_of_honestCut hv hj belowRecord))
  have hcmp : ∀ e, tr.endCut d ≤ e → e < tr.endCut t → ∀ p w, ConfirmedEvent r y e p w →
      NodesComparable r ⟨B.root, .pending⟩ w := by
    intro e hde het p w hw
    obtain ⟨m, hm⟩ := hw.at
    have hel : e < r.2.events.length := het.trans_le hk.1
    have hdlt : d < evtTime r e := by
      by_contra hn
      exact absurd (event_lt_endCut hel (not_lt.mp hn)) (not_lt.mpr hde)
    have het' : evtTime r e ≤ t := by
      have h1 := cutTime_le hv (show e + 1 ≤ tr.endCut t by omega) hk.1
      exact h1.trans (le_of_eq (ready.readyCut_endCut hv).1)
    have hon : r.2.point.HonestAt y (evtTime r e) := fun hf =>
      hk.2 (r.2.point.faultyAt_mono (het'.trans (ready.readyCut_endCut hv).1.symm.le) hf)
    have hdB : slotStart r (drainTime ep r aR) ≤ slotStart r B.slot :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hD.drain) (by linarith)
    exact nodesComparable_iff.mpr (opening_confirmations_comparable hclean hB margin deadline
      hD unanimous y e p w m hm (hdB.trans (by linarith)) (het'.trans htz) hon)
  exact node_forward_of_comparable_writes hclean hjk hk hs hcmp (head y t hdt htz ready)

end Consensus.EpbsGoldilocks

end
