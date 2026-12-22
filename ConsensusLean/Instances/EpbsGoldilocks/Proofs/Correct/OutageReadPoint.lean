module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # The outage read point: the reader side

`OutageReadPoint` from the proved `outagePrefixSupply` and the reader-side facts at the restored
gate. A post-recovery reader at `t ≥ b₁ + 9Δ` is awake through its latest regular gate
`g = ts(s) + 6Δ` of a restored slot (`outage_reader_window`), and that gate's tick is logged
(`regular_gate_logged`). The source read `a` is genesis-rooted, or carried by the pre-stop
prefix (`outage_prefix_vote_line`). At the gate the finalized tip covers `a`, or the regular
result extends `a` and the record then does too (`restored_gate_record_extends`); comparable
later confirmations, a comparable finalized tip and the reader's head cover transport the record
to the read (`recordTransport_compat`, `read_extends_of_cover`). The gate cover, anchor
comparability, later confirmations, finalized tip and head cover are the reader-side input
`OutageReaderCover`. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC Consensus.ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- A selected holder counted at the restored regular gate supplies an actual HEAD by the
slot timeout. The gate's look-back reaches the preceding slot, so a holder cannot miss
the cast through a restart. No claim about the target's ancestry is needed here. -/
theorem restored_gate_holder_cast {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {s : Nat} (hs : 1 ≤ s) {k : Fin (Fintype.card V)} (hk : k ∈ r.2.sel (.c1 s)) :
    let Δ := r.1.ΔAC
    let d := 4 * Δ * s + 6 * Δ
    let η := (12 * (ep.k : Time) + 7) * Δ
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    d ≤ r.2.horizon → r.2.key k ∈ (r.2.point.retain d).readyAt c d →
    ∃ (i : Nat) (v : HeadVote (Fintype.card V)),
      v.signer = k ∧ v.slot = s ∧ EmittedAt r v i ∧ evtTime r i ≤ 4 * Δ * s + Δ := by
  intro Δ d η c hd hready
  let u := 4 * Δ * s + Δ
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hud : u ≤ d := by dsimp only [u, d]; linarith
  obtain ⟨hon, awake⟩ := (Finset.mem_filter.mp hready).2
  have hu : r.2.point.HonestAt (r.2.key k) u :=
    fun hf => hon (r.2.point.faultyAt_mono hud hf)
  have hs' : ((s - 1 : Nat) : Time) = (s : Time) - 1 := by
    exact_mod_cast (Int.natCast_sub hs : ((s - 1 : Nat) : Int) = (s : Int) - 1)
  have hband : max 0 (d - c - 1) ≤ 4 * Δ * (s - 1 : Nat) := by
    have hc : η - 1 ≤ c := le_max_right _ _
    have hep : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    have hη : 10 * Δ ≤ η := by
      dsimp only [η]
      nlinarith [mul_nonneg (sub_nonneg.mpr hep) hΔ.le]
    apply max_le (by positivity)
    rw [hs']
    dsimp only [d]
    linarith
  have haw : r.2.point.AwakeOnClosed (r.2.key k) (4 * Δ * (s - 1 : Nat)) u :=
    fun t ht htu => awake t (hband.trans ht) (htu.trans hud)
  obtain ⟨j, _, _, hj, -⟩ := outage_holder_timeout_logged hv hs (hud.trans hd) hu haw
  have hrestart := restart_le_of_awake_tick hv hj haw
  rw [hs'] at hrestart
  have hseat : r.2.ownKey (r.2.key k) ∈ r.2.sel (.c1 s) := by simpa [Model.Run.ownKey] using hk
  obtain ⟨v, i, _, hem, hvk, hvs⟩ := seat_casts_by_deadline hv hj hseat hrestart hu
  obtain ⟨q, hq, hvq, _⟩ := emittedAt_iff.mp hem
  have ht := (head_cast_sends hv hq hvq).2.2.2
  exact ⟨i, v, by simpa [Model.Run.ownKey] using hvk, hvs, hem, hvs ▸ ht⟩

end Consensus.EpbsGoldilocks.Correct

end
