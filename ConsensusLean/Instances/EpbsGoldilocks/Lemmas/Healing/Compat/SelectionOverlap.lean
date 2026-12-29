module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain

/-! # Optimistic selections meeting a three-quarter reference set

An optimistic selection counts three quarters of the committee among actual signers. Against a
reference set `A₀` of three quarters of the seats, at least half of the seats count for both; with
fewer than half of the seats bad, a good signer counts for both. When every good reference signer's
support extends `x`, the selection is comparable with `x`; with `x` itself permitted, the
selection is at or above `x` (`select_above`), and a selection exists (`select_exists_above`). -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {Φ : Frame sp.n} {t : Time}

/-! ### Locks on a node's line -/

/-! ### Support grows with the pool, the receipts and the frame -/

/-- A stamp is finite exactly when some entry matches. -/
theorem stamp_lt_top_iff {α : Type} (entries : List (α × Time)) (p : α → Prop) :
    State.stamp entries p < ⊤ ↔ ∃ e ∈ entries, p e.1 := by
  classical
  unfold State.stamp
  suffices ∀ (u : Goldilocks.AC.ETime),
      entries.foldl (fun u e => if p e.1 then min u (Goldilocks.AC.ETime.of e.2) else u) u < ⊤ ↔
        u < ⊤ ∨ ∃ e ∈ entries, p e.1 by
    rw [this ⊤]; simp
  induction entries with
  | nil => intro u; simp
  | cons e es ih =>
    intro u
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rw [ih]
    split
    · rename_i hp
      have : min u (Goldilocks.AC.ETime.of e.2) < ⊤ :=
        lt_of_le_of_lt (min_le_right _ _) (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
      simp only [this, true_or, hp, true_or, or_true]
    · rename_i hp
      simp only [hp, false_or]

end Consensus.EpbsGoldilocks.AC

end
