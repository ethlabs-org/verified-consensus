module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedWalk
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

/-! # The opening is covered at every healed ready read

`healedHeadCovers_opening_at_update` covers a drained honest opening `B` with HEAD unanimity at
any honest cut `k` by `z` after the reader's tick at the update time `ts(m) + 6Δ` of a slot
`m ≥ B.slot`, with its clock in `[ts(m) + 6Δ, ts(m + 1) + 6Δ)`; `healedOpeningCovers_of_drained`
applies it at the end cut of a ready read (`HealedOpeningCovers`). With
`d = ts(B.slot) + 6Δ ≤ ts(m) + 6Δ`:

* the floor covers `B`, or `B` is viable in the reader's frame, above its finalized tip
  (`opening_viable_at_cut`);
* the raw anchor is comparable with `B` (`opening_anchor_comparable`). Below the anchor, `B` is
  covered; above it, the raw walk passes `B` (`headReadAtCut_extends_of_drained_tick`, with the
  walk's domain and splits from `walk_line_of_viable` and the score slot's horizon-honest casts
  above `B` from `opening_carried`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The opening is covered at every ready read.** For a drained honest opening
`B` with `d = ts(B.slot) + 6Δ`: a reader ready at `t ∈ [d, z]` has its raw head at the end cut of
`t` covering `⟨B, PENDING⟩` (`HealedHeadCovers`). -/
def HealedOpeningCovers (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (z : Time) :
    Prop :=
  ∀ y t, slotStart r B.slot + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
    HealedHeadCovers r y (((epbsSystem ep V).trace r).endCut t) ⟨B.root, .pending⟩

theorem healedOpeningCovers_iff {B : Beacon (Fintype.card V)} {z : Time} :
    HealedOpeningCovers r B z ↔
    ∀ y t, slotStart r B.slot + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      HealedHeadCovers r y (((epbsSystem ep V).trace r).endCut t) ⟨B.root, .pending⟩ :=
  Iff.rfl

/-- **The opening is covered at a healed cut after an update tick.** At an honest cut `k` by
`z` of a reader that ticked at the update time `ts(m) + 6Δ` of a slot `m ≥ B.slot` before `k`,
with its clock in `[ts(m) + 6Δ, ts(m + 1) + 6Δ)`, the raw head covers `⟨B, PENDING⟩`. -/
theorem healedHeadCovers_opening_at_update (hclean : CleanRun r) {g aR z : Time}
    {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z) (unanimous : OpeningHeadUnanimous r B z)
    {y : V} {k : Nat} (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z) {m jt : Nat}
    (hBm : B.slot ≤ m) (hjt : r.2.events[jt]? = some (.tick y (updateTime r m))) (hjtk : jt < k)
    (hlo : updateTime r m ≤ (Reads.atCut r y k).time)
    (hhi : (Reads.atCut r y k).time < updateTime r m + 4 * r.1.ΔAC) :
    HealedHeadCovers r y k ⟨B.root, .pending⟩ := by
  have hv := hclean.1
  have hnc := hclean.2
  have : Nonempty V := ⟨y⟩
  have hΔ := r.1.ΔAC_pos
  rw [healedHeadCovers_iff]
  have hBm' : slotStart r B.slot ≤ slotStart r m :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hBm) (by linarith)
  rcases opening_viable_at_cut hclean hB margin deadline hD unanimous hk hkz hjt hjtk
      (add_le_add_left hBm' _) with hcover | ⟨hFB, hBv⟩
  · exact Or.inl hcover
  refine Or.inr ?_
  have hBΦ := hBv.1
  -- the score window of the read: `ts(m + 1) + 2Δ ≤ time < ts(m + 2) + 2Δ`
  have hupd : updateTime r m = 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC := by
    change 4 * r.1.ΔAC * (m : Int) + 6 * r.1.ΔAC = _; push_cast; ring
  have hts : 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) ≤ (Reads.atCut r y k).time := by linarith
  have hσ : ((m + 1 : Nat) : Int) ≤
      (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time :=
    (ProtocolBlocks.ts_le_iff_le_slot _
      ((mul_nonneg (by linarith) (Int.natCast_nonneg _)).trans hts) _).mp hts
  have hσB : B.slot + 1 ≤ (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time :=
    (Nat.succ_le_succ hBm).trans (by exact_mod_cast hσ)
  rcases opening_anchor_comparable hclean hB margin deadline hD unanimous hk hkz hσB
      ⟨B, hBΦ, rfl⟩ with hbelow | habove
  · obtain ⟨-, -, hFr, -⟩ := rawFrame_wellFormed r y k
    exact hbelow.trans (outputHead_extends_anchor hFr)
  have hFH : (Reads.atCut r y k).node.fg.F ∈ HonestBlocks r :=
    store_subset_honestBlocks hv hk.1 hk.2
      (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2
  refine headReadAtCut_extends_of_drained_tick hclean hD
    (show g ≤ slotStart r m by
      rw [proposed_evtTime hB.1] at margin; linarith [le_max_left g 0])
    (hupd ▸ hjt) le_rfl hjtk hk hkz
    (runExtends_pending_of_anc (honestChildBinds hv hnc) hFH hFB .pending) ⟨B, hBΦ, rfl⟩
    (fun a j he has _ =>
      opening_carried hclean hB margin deadline hD unanimous a j he (by omega) ?_)
    ⟨hupd ▸ hlo, ?_, Or.inr habove, walk_line_of_viable hv hk.1 hBΦ hBv (Nat.le_of_succ_le hσB) _⟩
  · have hat := (emittedAt_time hv he).2
    have hjtz : evtTime r jt ≤ z := (cutTime_le hv hjtk hk.1).trans hkz
    rw [evtTime_of_getElem hjt] at hjtz
    change updateTime r m ≤ z at hjtz
    rw [has] at hat
    linarith
  · change _ < 4 * r.1.ΔAC * ((m + 2 : Nat) : Int) + 2 * r.1.ΔAC
    push_cast at hupd ⊢
    linarith

/-- **The opening is covered at every healed ready read** (`HealedOpeningCovers`): at the end
cut of a ready read, at its clock, after the reader's tick at the update time of its score slot
(`healedHeadCovers_opening_at_update`). -/
theorem healedOpeningCovers_of_drained (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z) (unanimous : OpeningHeadUnanimous r B z) :
    HealedOpeningCovers r B z := by
  refine healedOpeningCovers_iff.mpr fun y t hdt htz ready => ?_
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  rw [← (ready.readyCut_endCut hv).1] at htz
  have hk := (honestCut_endCut_of_readyRead ready).1
  -- the reader ticks before the cut at every time since the GST
  have tick {u : Time} (hgu : max g 0 ≤ u) (hut : u ≤ t) :
      ∃ j < ((epbsSystem ep V).trace r).endCut t, r.2.events[j]? = some (.tick y u) := by
    have hyu : r.2.point.HonestAt y u := fun hf => ready.2.2.1 (r.2.point.faultyAt_mono hut hf)
    have huH := hut.trans ready.2.1
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hv.tick_total y u ((le_max_right g 0).trans hgu)
      huH hyu (hD.healthy.awake y u hgu huH hyu))
    exact ⟨j, event_lt_endCut (List.getElem?_eq_some_iff.mp hj).1
      ((evtTime_of_getElem hj).trans_le hut), hj⟩
  -- the score window: `ts(m) + 6Δ ≤ t < ts(m + 1) + 6Δ`, with `B.slot ≤ m`
  obtain ⟨m, hBm, hlo, hhi⟩ : ∃ m : Nat, B.slot ≤ m ∧ updateTime r m ≤ t ∧
      t < updateTime r m + 4 * r.1.ΔAC := by
    have h0 : (B.slot : Int) ≤ (t - 6 * r.1.ΔAC) / (4 * r.1.ΔAC) := by
      refine (Int.le_ediv_iff_mul_le hL).mpr ?_
      rw [mul_comm]
      exact le_sub_right_of_add_le hdt
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg _).trans h0)
    have hlo := Int.ediv_mul_le (t - 6 * r.1.ΔAC) hL.ne'
    have hhi := Int.lt_ediv_add_one_mul_self (t - 6 * r.1.ΔAC) hL
    rw [hm] at h0 hlo hhi
    refine ⟨m, Int.ofNat_le.mp h0, ?_, ?_⟩
    · change 4 * r.1.ΔAC * (m : Int) + 6 * r.1.ΔAC ≤ t
      linarith
    · change t < 4 * r.1.ΔAC * (m : Int) + 6 * r.1.ΔAC + 4 * r.1.ΔAC
      linarith
  have hgm : max g 0 ≤ updateTime r m := by
    have hBm' : slotStart r B.slot ≤ slotStart r m :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hBm) hL.le
    rw [proposed_evtTime hB.1] at margin
    change max g 0 ≤ slotStart r m + 6 * r.1.ΔAC
    linarith
  obtain ⟨jt, hjtk, hjt⟩ := tick (hgm.trans hlo) le_rfl
  obtain ⟨jm, hjmk, hjm⟩ := tick hgm hlo
  have hclock : (Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)).time = t :=
    le_antisymm ((Family.key_time_queuedHeads r hv y hk.1).2.2.1.trans
      (ready.readyCut_endCut hv).1.le) (clock_ge_of_event hv hjt rfl hjtk)
  exact healedHeadCovers_opening_at_update hclean hB margin deadline hD unanimous hk htz hBm hjm
    hjmk (hclock.symm ▸ hlo) (hclock.symm ▸ hhi)

end Consensus.EpbsGoldilocks

end
