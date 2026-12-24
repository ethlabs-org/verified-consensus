module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotFullPreCutoff
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.EarlyReadCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadFrameProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.RecordLockSeedProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWildcardQuorum
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadReach

/-! # Directional read extension in a sleepy run
 If no finalized block settles the earlier read (`later_covered_or_read`), the later read is either
in an update window whose next slot votes above the earlier read, or in the window of a selection of
its own slot (`LaterRead.window_or_sameSlot`). In the first case the score view covers the earlier
read (`UpdateWindow.cover`). In the second the record's lock covers it
(`LaterRead.coveringLock_of_ne`); if the earlier read is the record itself at FULL, the lock covers
it before the slot's support cutoff (`LaterRead.coveringLock_before_cutoff`) and the selection's
quorum from then on (`LaterRead.cover_after_cutoff`). A covered walk target is at or below the
output head, so the reads extend each other (`read_extension_of_headCover`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **The output head at the later cut covers the earlier read.** -/
theorem LaterRead.head {y : V} {i k j₀ q s : Nat} (h : LaterRead r s₀ y i k j₀ q s) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) (confirmedReadAtCut r y i)
      (headReadAtCut r y k) := by
  rcases h.window_or_sameSlot with hc | hs
  · exact h.walkTarget.head_of_cover hc
  by_cases hfc : confirmedReadAtCut r y i = (Reads.atCut r y i).node.ac.latestConfirmed ∧
      (confirmedReadAtCut r y i).status = .full
  · rcases lt_or_ge (Reads.atCut r y k).time (4 * r.1.ΔAC * s + 2 * r.1.ΔAC) with hpre | hpost
    · exact h.walkTarget.head_of_lock (h.coveringLock_before_cutoff hs.slot hfc.1 hfc.2 hpre)
    · exact h.walkTarget.head_of_cover (h.cover_after_cutoff hs hfc.1 hpost)
  · exact h.walkTarget.head_of_lock (h.coveringLock_of_ne hs (not_and_or.mp hfc))

/-- **Directional read extension in a sleepy run**: a reader's confirmed read from the start on is
at or below its confirmed read at every later ready cut. -/
theorem read_extension_of_sleepy (hrun : SleepyFrom r s₀) (hsvc : ACService r s₀.gst r.2.horizon) :
    ∀ y i j, i ≤ j → ReadFrom r s₀ y i → ReadyCut r y j →
      RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j) := by
  intro y i k hik hi hk
  refine read_extension_of_headCover hrun hsvc hik hi hk (healedHeadCovers_iff.mpr ?_)
  exact (later_covered_or_read hrun hsvc hik hi hk).imp_right fun ⟨_, _, _, h⟩ => h.head

end Consensus.EpbsGoldilocks

end
