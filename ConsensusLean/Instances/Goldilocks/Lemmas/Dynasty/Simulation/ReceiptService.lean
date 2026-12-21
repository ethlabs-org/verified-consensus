module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Network
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.AttestationReceipt
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.GenericPremises
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

/-- Holding before a reader comes from an actual earlier release or receipt.
The release case cannot be replaced by a fictitious network delivery. -/
theorem held_before_origin (hv : rho.ExecutionValid) {w : V} {r : Nat}
    {e : Model.Event V
        (dynastyProto S epochOf E).Object}
    (he : rho.events[r]? = some e) {o : Wire (Fintype.card V) S.vote} {d : Time}
    (hh : rho.log.Held rho.point w o d) (hd : d < e.time) :
    ∃ j < r, ∃ u ≤ d, (rho.SendsAt w j u ∧ o ∈ rho.releasesAt j) ∨
      rho.events[j]? = some (.deliver w o u) := by
  obtain ⟨u, hu, hs, _⟩ := hh
  have before {j : Nat} {f} (hf : rho.events[j]? = some f) (ht : f.time = u) : j < r := by
    by_contra hnlt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hnlt) with h | h
    · subst j
      rw [he] at hf
      cases hf
      exact (not_lt_of_ge hu (ht ▸ hd)).elim
    · have horder := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv he hf h
      have hle : e.time ≤ f.time := horder.elim le_of_lt (fun h => h.1.le)
      exact (not_lt_of_ge (ht ▸ hle) (hu.trans_lt hd)).elim
  rcases hs with ⟨j, hj, ho⟩ | ⟨j, hj⟩
  · refine ⟨j, ?_, u, hu, Or.inl ⟨hj, ho⟩⟩
    rcases hj with hj | ⟨q, hj⟩ <;> exact before hj rfl
  · exact ⟨j, before hj rfl, u, hu, Or.inr hj⟩

end Consensus.Goldilocks.Dynasty.Simulation
