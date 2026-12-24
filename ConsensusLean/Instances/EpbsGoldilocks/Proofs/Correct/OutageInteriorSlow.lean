module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.CoverLabel
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutagePreStopRow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

/-- Compare a fresh interior slow target using a pre-stop-served row of its
creation window: the writing tally itself, or the row of the cover label saved before the
writer. The floor input is from before the writer, not its output. -/
theorem outage_interior_slow_writer_compatible
    {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}
    (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) (kernel : PrefixKernel r b₀) {σ : Nat} {a P : Node}
    (origin : OriginBy r b₀ σ P) (below : RunExtends r a P)
    (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    {y : V} {i : Nat} {l : Lock} {q : Tally (Fintype.card V)} {x : Node}
    (written : WrittenBy r l (i + 1) y i q x) (regular : q.kind = .regular)
    (gate : evtTime r i = 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC) (afterStop : b₀ < evtTime r i)
    (beforeRestore : 4 * r.1.ΔAC * q.slot + r.1.ΔAC < b₁)
    (floor : CompatibleNodes r a ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩)
    (saved : ∀ m : Nat, (q.slot : Int) - ep.k < m → m < q.slot →
      ∃ u, (Reads.atCut r y i).node.ac.saved m = some u ∧ Extends q.frame l.target u) :
    CompatibleNodes r a l.target := by
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  let sp := clock ep (Model.pubOf r.1) hn
  obtain ⟨hT0, hlag, hstop, hbudget⟩ := outage_times hout
  obtain ⟨-, hil, hHi, hq, -, -, hconf, hlx⟩ := writtenBy_iff.mp written
  -- the cover label: the last row whose early support cut is by the stop
  let M := coverLabel sp b₀
  have hkpos : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
  obtain ⟨hMlo, hMhi⟩ : 4 * r.1.ΔAC * (M : Int) + 2 * r.1.ΔAC ≤ b₀ ∧
      b₀ < 4 * r.1.ΔAC * (M : Int) + 6 * r.1.ΔAC := coverLabel_gates (sp := sp) (by
    change 2 * r.1.ΔAC ≤ b₀; linarith)
  have hσM : σ + ep.k < M := (armed_label_lt (sp := sp) hT0 hlag sourceStart).1
  rw [gate] at afterStop
  have hMq : M ≤ q.slot := by
    by_contra! h
    have : (q.slot : Time) + 1 ≤ M := by exact_mod_cast h
    nlinarith
  have hfirst : q.slot < M + ep.k := by
    by_contra! h
    have : (M : Time) + ep.k ≤ q.slot := by exact_mod_cast h
    nlinarith
  have hHonI : HonestCut r y i := honestCut_of_le hv (Nat.le_succ i) ⟨hil, hHi⟩
  rcases hMq.eq_or_lt with hqM | hMq
  · -- the current row: the writing read itself is pre-stop
    have hget := ((Compat.confirms_iff.mp hconf).resolve_right fun h => by
      rw [regular] at h; cases h.1).2
    have hRead : RegularRead r y i q M x :=
      regularRead_iff.mpr ⟨hil, hHi, hq, regular, hqM.symm, hqM ▸ hget⟩
    exact run_extends_total clean (outage_pre_stop_row_above clean hout hn pre kernel origin below
      hRead (by omega) hMlo floor) hlx
  · -- an older row: the cover label's saved result before the call
    obtain ⟨u, hu, hlu⟩ := saved M (by omega) hMq
    obtain ⟨j, hji, q', hRead⟩ := regularRead_of_savedRow hv hil.le hHonI.2 hu
    have hFji := finalized_pending_runExtends hv clean.2 hji.le hHonI
    have hau := outage_pre_stop_row_above clean hout hn pre kernel origin below hRead (by omega)
      hMlo (floor.elim (fun h => run_extends_total clean h hFji) fun h => Or.inr (hFji.trans h))
    exact run_extends_total clean hau (runExtends_of_tally hv hil hHi hq hlu)

end Consensus.EpbsGoldilocks.Correct

end
