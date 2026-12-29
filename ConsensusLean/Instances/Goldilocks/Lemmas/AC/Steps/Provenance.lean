module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.ProtocolBlocks.Lemmas.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks

public section

/-! # Goldilocks AC: where a node's fast locks come from

Every fast lock that an honest node holds sits below (inside `U`) the block of a fast lock of the
same slot that the node itself wrote at an earlier cut, by the fast test of an update
(`FastUpdateAt`) or by an optimistic confirmation (`OptimisticLockAt`): the AC's lock functions
only move locks back (A0.4 (c)), a restart keeps the locks (A0.7), and the only writers of fast
locks are those two events. A1.5 and A1.9 read this. Likewise every lock, fast or slow, sits below
a lock of its slot written by an optimistic confirmation or by the update of that slot
(`lock_provenance`). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}
  {ini : Fin sp.n → ACState sp.n}

/-! ## Locks that sit below others -/

/-! ## What each AC function does to the locks -/

variable {U : Set (Blk sp.n FGP)} {Φ : Frm sp.n FGP}

/-! ## Over an AC trace -/

variable {H : Set (Fin sp.n)} {tr : GTrace sp FGP}

/-- The frame of an honest node's call is well formed and inside `U`. -/
theorem frameIn_of_callAt
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt x i ℓ) :
    FrameOK ℓ.frame ∧ ℓ.frame.tree ⊆ U := by
  rcases hr.frameLaw x hx i ℓ hc with ⟨-, Φ₀, -, -, h⟩ | ⟨j, ℓ', -, -, -, h⟩ <;> exact h.1

end Consensus.Goldilocks.AC

end
