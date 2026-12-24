module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledFinal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.CoverLabel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
/-! # A pre-stop regular row is above the outage source read

A regular tally comes from its event's regular gate (`regular_gate_of_tally`): the reader was joined
at the read, so it has been awake since `ts m` (`awake_since_of_restarts`). An honest regular read
of a row `m` after the source label `σ`, whose early support cut `ts m + 2Δ` is by the stop `b₀`,
confirms a node above the source read `a`, provided the reader's finalized floor at the read is
comparable with `a`: the pre-stop gate result extends `a` (`outage_prefix_gate_result_of_awake`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC Consensus.ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **The gate of a regular tally**: its event is the regular gate of its slot, of a validator awake
since the slot's start, and the tally records the views of the gate's first call. -/
theorem regular_gate_of_tally (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .regular) :
    ∃ e ℓ, RegularGate r y i q.slot e ℓ ∧
      r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * q.slot) (evtTime r i) ∧
      let sp := Family.params (Reads.atCut r y i)
      let A := eraseState e.acPre
      let Φ := eraseFrame ℓ.frame
      q.frame = Φ ∧ q.heads = { A.headView Φ q.slot ⊤ with
        support := (A.headView Φ q.slot (.of (sp.ts q.slot + 2 * sp.Δ))).support } := by
  obtain ⟨t, m, hev, hjoin, hslot, hphase, rfl⟩ := regularTally_native
    (by simpa only [tallyDelta_eq] using (mem_talliesAt_iff hv (y := y) (j := i) (q := q)))
    (fun {_} he' {_} hc' => eventLog_ac_step r hv he' hc') hq hk
  have hg : t = 4 * r.1.ΔAC * m + 6 * r.1.ΔAC := by
    rw [hslot] at hphase
    rw [hphase]
    change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
    push_cast; ring
  have hm0 : (0 : Time) ≤ 4 * r.1.ΔAC * (m : Int) := by have := r.1.ΔAC_pos; positivity
  -- joined at the read: no restart since `ts m`, so awake since then
  have since := (awake_since_of_restarts hv hev hm0 fun k hk u hu => by
    have hj := (le_restartTime_atCut hv y i k hk u hu).trans hjoin
    rw [hslot, show ((m + 1 : Nat) : Int) - 1 = m by omega] at hj
    exact WithBot.coe_le_coe.mp hj).2
  subst hg
  obtain ⟨e, ℓ, G⟩ := regular_gate_of_tick hv hev since
  refine ⟨e, ℓ, G, by rwa [evtTime_of_getElem hev], congrArg eraseFrame G.frame.symm, ?_⟩
  -- the gate's first call reads the pools of the cut
  obtain ⟨henv, _, hblocks, hheads⟩ := tick_first_payload_state hv hev
    (hv.tick_awake _ _ (List.mem_of_getElem? hev)) G.log
  have view (c) := Family.headView_eq_of (A := eraseState e.acPre)
    (B := eraseState (Reads.atCut r y i).node.ac) hheads
    (congrArg (List.map fun b : Beacon _ × Time => (eraseBlock b.1, b.2)) hblocks) henv
    (eraseFrame ℓ.frame) m c
  dsimp only
  rw [view, view, G.frame]

open Classical in
/-- **A pre-stop regular row is above the source read.** -/
theorem outage_pre_stop_row_above (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {σ : Nat} {a P : Node}
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P) (below : RunExtends r a P)
    {y : V} {i m : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (hRead : RegularRead r y i q m x) (hσm : σ < m)
    (hmcut : 4 * r.1.ΔAC * (m : Int) + 2 * r.1.ΔAC ≤ b₀)
    (hcmpi : CompatibleNodes r a ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩) :
    RunExtends r a x := by
  have hv := clean.1
  obtain ⟨hil, hHi, hq, hk, rfl, hconf⟩ := regularRead_iff.mp hRead
  obtain ⟨e, ℓ, G, since, hf, hheads⟩ := regular_gate_of_tally hv hq hk
  have hHi' : HonestCut r y i := honestCut_of_le hv (Nat.le_succ i) ⟨hil, hHi⟩
  rw [hf, hheads] at hconf
  rcases outage_prefix_gate_result_of_awake clean hout hn pre kernel origin below hσm G hcmpi
      (by have := r.1.ΔAC_pos; positivity) le_rfl hmcut since
      (fun u hu hf => hHi (r.2.faultyAt_mono hu hf)) with hF | ⟨x', -, hresult, hax, -⟩
  · obtain ⟨B, ⟨B₀, hB₀, rfl⟩, -, hBr, -⟩ := (Confirmation.deepest_spec hconf).1.1
    rw [G.frame] at hB₀
    exact hF.trans (runExtends_of_honestCut hv hHi'
      ((rawFrame_wellFormed r y i).2.2.2 x ⟨B₀, hB₀, hBr⟩))
  · obtain rfl : x' = x := Option.some.inj (hresult.symm.trans hconf)
    exact runExtends_of_tally hv hil hHi hq (hf ▸ hax)

end Consensus.EpbsGoldilocks.Correct

end
