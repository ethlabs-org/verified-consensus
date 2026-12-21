module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierRuntimeDecode
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Clock

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape Goldilocks.Simulation

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

/-- Every retained native clock is nonnegative on a valid schedule, including
cuts past the end of the event list. -/
theorem now_nonneg (hv : rho.ExecutionValid) (v : V) (i : Nat) :
    0 ≤ (stateAt S epochOf rho hn v i).envelope.now := by
  rw [now_eq_lastClock]
  induction i with
  | zero => rw [lastClock_zero]
  | succ i ih =>
    rw [lastClock_succ]
    cases he : rho.events[i]? with
    | none => exact ih
    | some e =>
      have ht := (hv.in_horizon e (List.mem_of_getElem? he)).1
      cases e <;> dsimp only at ht ⊢
      · split <;> assumption
      · exact ih
      · split <;> assumption

end Consensus.Goldilocks.Dynasty.Simulation
