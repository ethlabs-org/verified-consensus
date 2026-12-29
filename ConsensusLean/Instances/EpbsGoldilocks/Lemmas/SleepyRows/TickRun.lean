module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.ProtocolBlocks.Lemmas.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

/-! # The regular update tick in the run

A node's tick at `t_m + 6Δ = t_{m+1} + 2Δ` logs, as its first call, the AC tick that runs the
regular update of slot `m`; no later call of the event writes the record. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- The time of the regular update of slot `m`: `t_m + 6Δ = t_{m+1} + 2Δ`. -/
abbrev updateTime (r : (epbsSystem ep V).Run) (m : Nat) : Time := 4 * r.1.ΔAC * m + 6 * r.1.ΔAC

variable {r : (epbsSystem ep V).Run}

/-- The slot of an update time. -/
theorem slot_updateTime (L : Family.Local ep (Model.pubOf r.1)) (m : Nat) :
    (Family.params L).slot (updateTime r m) = m + 1 := by
  have hΔ := r.1.ΔAC_pos
  have h0 : 0 ≤ updateTime r m := by unfold updateTime; positivity
  have h := ProtocolBlocks.slot_eq (Family.params L) h0
  have hq : updateTime r m / (4 * (Family.params L).Δ) = (m + 1 : Nat) := by
    change (4 * r.1.ΔAC * m + 6 * r.1.ΔAC) / (4 * r.1.ΔAC) = _
    rw [show 4 * r.1.ΔAC * m + 6 * r.1.ΔAC = 2 * r.1.ΔAC + 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) by
      push_cast; ring]
    rw [Int.add_mul_ediv_left _ _ (by positivity : (4 * r.1.ΔAC) ≠ 0)]
    rw [Int.ediv_eq_zero_of_lt (by positivity) (by linarith), zero_add]
  rw [hq] at h
  exact_mod_cast h

/-- The time of a tick event. -/
theorem time_of_tick {k : Nat} {y : V} {d : Time} (hk : r.2.events[k]? = some (.tick y d)) :
    evtTime r k = d := by
  simp only [evtTime, Model.Run.cutTime, hk]
  rfl

end Consensus.EpbsGoldilocks

end
