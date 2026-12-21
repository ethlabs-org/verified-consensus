module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptService
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MessageReceipt
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

/-- Valid delivery schedules retain the receipt time in the native pre-store.
This equality, rather than only an upper bound, preserves service lower bounds. -/
theorem receipt_clock_eq (hv : rho.ExecutionValid) {v : V} {i : Nat}
    {o : Wire (Fintype.card V) S.vote} {t : Time}
    (he : rho.events[i]? = some (.deliver v o t)) :
    (stateAt S epochOf rho hn v i).envelope.now = t := by
  rw [now_eq_lastClock]
  exact lastClock_of_deliver S epochOf rho hv v he

/-- Strictly earlier network clocks give strictly earlier engine events,
including the delivery/tick ordering at equal times. -/
theorem event_before_of_time_lt (hv : rho.ExecutionValid) {i r : Nat}
    {e f : Model.Event V
        (dynastyProto S epochOf E).Object}
    (he : rho.events[i]? = some e) (hf : rho.events[r]? = some f)
    (ht : e.time < f.time) : i < r := by
  by_contra h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt h) with h | h
  · subst i
    cases Option.some.inj (he.symm.trans hf)
    exact (lt_irrefl _ ht).elim
  · have ho := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hf he h
    exact (not_lt_of_ge (ho.elim le_of_lt (fun h => h.1.le)) ht).elim

end Consensus.Goldilocks.Dynasty.Simulation
