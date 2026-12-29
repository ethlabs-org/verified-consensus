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

/-! # Goldilocks AC: the frame of a call

The frame of an honest node's call is well formed and lies in the block universe `U`. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}
  {ini : Fin sp.n → ACState sp.n}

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
