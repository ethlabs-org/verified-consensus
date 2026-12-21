module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.QueueAdmission
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.HeldTick
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

/-- Own publication supplies actual local processing in the publishing event. -/
theorem released_attestation_processed (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time} (hs : rho.SendsAt v i t)
    {a : FG.Att (Fintype.card V)}
    (ha : attObj (binding := S.vote) a ∈ rho.releasesAt i) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S epochOf rho hn).time k = t := by
  rcases hs with he | ⟨o, he⟩
  · exact tick_released_attestation_admitted S epochOf rho hn hv he ha
  · exact delivery_released_attestation_admitted S epochOf rho hn hv he ha

/-- A held row has a real processing cut strictly before a later reader.
The original processing clock is bounded by the holding time, including self releases. -/
theorem held_attestation_processed_before_reader (hv : rho.ExecutionValid)
    {w : V} {j : Nat} {a : FG.Att (Fintype.card V)}
    (hwf : a.WellFormed) {d : Time}
    (hh : rho.log.Held rho.point w (attObj (binding := S.vote) a) d)
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (projectedTrace S epochOf rho hn).CallAt (rho.ownKey w) j c)
    (hread : d < (projectedTrace S epochOf rho hn).time j) :
    ∃ k < j, (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey w) k a ∧
      (projectedTrace S epochOf rho hn).time k ≤ d := by
  have hr := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hreader
  obtain ⟨r, q, e, he, hj, hjt, _, _⟩ := nativeTrace_time_event S epochOf rho hn hv hr.2
  have hd : d < e.time := by
    simpa only [projectedTrace_time, hjt] using hread
  obtain ⟨i, hir, u, hud, hs | hrecv⟩ := held_before_origin S epochOf rho hv he hh hd
  · obtain ⟨k, _, hk, hp, ht⟩ := released_attestation_processed S epochOf rho hn hv hs.1 hs.2
    refine ⟨k, hk.trans_le ((nativeCutMap_mono S epochOf rho hn hir).trans ?_), hp, ?_⟩
    · rw [hj]; exact Nat.le_add_right _ _
    · exact ht ▸ hud
  · obtain ⟨k, _, hk, hp, ht⟩ := received_attestation_processAt S epochOf rho hn hrecv hwf
    refine ⟨k, hk.trans_le ((nativeCutMap_mono S epochOf rho hn hir).trans ?_), hp, ?_⟩
    · rw [hj]; exact Nat.le_add_right _ _
    · rw [ht]
      exact (now_le_event S epochOf rho hn hv w hrecv).trans hud

end Consensus.Goldilocks.Dynasty.Simulation

end
