module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun

/-! # Counted provenance of every source lock (`RefinedCountedBefore` for `SourceLock`)

`refinedCountedBefore_of_run` covers the fast (joint) locks: their writers count a committee
quorum, which the committee fault bound makes contain an honest ballot. A slow lock is written by
`AC.regular` (Spec/AC.lean:243-262) below a regular confirmation, a majority of the read's
participants, not of the committee: an honest supporter needs every honest awake ballot of the
slot in the read and an honest majority of the awake committee, as stock's clean results do
(Goldilocks/Lemmas/Growing/Obligations/Healthy/CurrentSources.lean:126-150, `ResultAt` covers).
That synchrony fact is the named input `RegularCounted`; from it every source lock, fast or slow,
has counted refined provenance. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The high source family**: source locks whose target names a block above height `H` in
some store, as `HighLock` restricts the joint locks. The status carry (`StatusCarried`) is stated
over it: finality may skip a low FULL or EMPTY source (withheld finality), but not a high one,
whose finalized blocks are above honest high fast-lock targets. Stock restricts its sources the
same way (high origins above the reset height). -/
def HighSourceLock (r : (epbsSystem ep V).Run) (σ H : Nat) (l : Lock) (n : Nat) : Prop :=
  SourceLock r σ l n ∧ HighAt r H l.target.root

theorem highSourceLock_iff {σ H : Nat} {l : Lock} {n : Nat} : HighSourceLock r σ H l n ↔
    SourceLock r σ l n ∧ HighAt r H l.target.root := Iff.rfl

/-- A high joint lock is a high source lock. -/
theorem HighLock.highSource {σ H : Nat} {l : Lock} {n : Nat} (h : HighLock r σ H l n) :
    HighSourceLock r σ H l n :=
  highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inl (highLock_iff.mp h).1), (highLock_iff.mp h).2⟩

end Consensus.EpbsGoldilocks

end
