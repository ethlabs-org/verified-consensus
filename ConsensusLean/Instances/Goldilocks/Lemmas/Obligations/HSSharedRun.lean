module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.NetworkTransport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeCrossing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.RunBlocks
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks Obligations: the attestation delay of a healthy run

The healthy regime of a contract `K` delivers slow messages, for Goldilocks the FG attestations,
within `slowDur K E`. For the contract `K S A` this is `(4·fgSlots − 6)·ΔAC`, so with the six delays
of a round before them the attestations take at most `fgSlots` slots (`slowDur_delivery`). -/

namespace Consensus.Goldilocks.Obligations

open AsChainShape Blocks

variable {V : Type}

/-- The time within which slow messages arrive in the healthy regime of `K`. -/
abbrev slowDur (K : Contract ProgressReq) (E : Env V) : Time :=
  (K.params.slowDelay : Time) * E.ΔAC

theorem slowDur_pos (K : Contract ProgressReq) (E : Env V) : 0 < slowDur K E :=
  mul_pos (by exact_mod_cast K.params.slowDelay.pos) E.ΔAC_pos

/-- **The attestation delay of `K S A` in slots**: `6Δ + slowDur ≤ 4Δ·fgSlots`. -/
theorem slowDur_delivery {S : Setup} (A : ContractAssumptions S) (E : Env V) :
    6 * E.ΔAC + slowDur (K S A) E ≤ 4 * E.ΔAC * (A.fgSlots : Time) := by
  have h : ((A.fgDelay : Nat) : Time) + 6 = 4 * (A.fgSlots : Time) := by
    have : (A.fgDelay : Nat) + 6 = 4 * A.fgSlots := by
      rw [A.fgDelay_val]; have := A.two_le_fgSlots; omega
    exact_mod_cast this
  change 6 * E.ΔAC + ((A.fgDelay : Nat) : Time) * E.ΔAC ≤ _
  rw [show 4 * E.ΔAC * (A.fgSlots : Time) = 4 * (A.fgSlots : Time) * E.ΔAC by ring, ← h]
  exact le_of_eq (by ring)

end Consensus.Goldilocks.Obligations

end
