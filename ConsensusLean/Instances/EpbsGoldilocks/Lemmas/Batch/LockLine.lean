module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Locks on a candidate's line

The per-call state steps of obligation O1 of G4(b), in one frame. The invariant is that every rooted
stored lock of slot at least `lo` is comparable with the candidate node `b`. Every AC call keeps it,
when an optimistic step of a slot at least `lo` reads a pool whose honest ballots of that slot are
on `b`'s line, and an unlock against a batch supporting `b` extends it to every slot. The lift
through node events is separate.

An AC call but a restart is a sequence of three kinds of write (`CallWrite`): a voter walk, the PTC
walk, or a write that keeps the voting guard and appends no voter tally. A relation between the
states before and after a call follows from these cases alone (`callWrite_step`), without opening
the handlers again. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- A held ballot of a pool view is a pool entry of that slot. -/
theorem mem_headView_held {s : Nat} {cut : ETime} {a : HeadVote sp.n}
    (h : a ∈ (A.headView Φ s cut).held) : ∃ u, (a, u) ∈ A.heads ∧ a.slot = s := by
  obtain ⟨u, hu, hs, -⟩ := mem_read_held.mp h
  exact ⟨u, hu, hs⟩

end Consensus.EpbsGoldilocks.AC

end
