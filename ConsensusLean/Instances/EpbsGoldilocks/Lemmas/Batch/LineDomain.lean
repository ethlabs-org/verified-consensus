module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability

/-! # A viable beacon line is in the voter's walk domain

The FG side of G4(b) gives the beacon line of the candidate `b` in the viable tree of the
voter's domain `S`. The walk domain is over refined nodes: a PENDING or EMPTY node on `b`'s line
is in it by the line alone; a FULL node also needs its local sample and its timing clause, the
separate status checks. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {Φ : Frame n}

/-- Refined ancestry gives beacon ancestry. -/
theorem anc_of_extends (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {B : Beacon n} (hB : B ∈ Φ.tree) {i : Status} {y : Node} (h : Extends Φ ⟨B.root, i⟩ y) :
    ∃ C ∈ Φ.tree, C.root = y.root ∧ Φ.Anc B C := by
  induction h with
  | refl => exact ⟨B, hB, rfl, .refl⟩
  | tail _ he ih =>
    obtain ⟨C, hC, hCr, hBC⟩ := ih
    obtain ⟨A, hA, hAr, he | ⟨-, D, hD, hDr, hbind⟩⟩ := he
    · exact ⟨C, hC, hCr.trans (hAr.symm.trans he.2.1.symm), hBC⟩
    · obtain rfl := hRoot hA hC (hAr.trans hCr.symm)
      exact ⟨D, hD, hDr, hBC.tail ⟨hA, hD, hbind.1⟩⟩

namespace AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

end AC

end Consensus.EpbsGoldilocks

end
