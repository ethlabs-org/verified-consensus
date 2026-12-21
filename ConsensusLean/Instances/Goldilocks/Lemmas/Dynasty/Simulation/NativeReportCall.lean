module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignGap

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

/-- A public signing opportunity executes an actual native source-report call,
whether or not its following attestation attempt succeeds. -/
theorem projectedTrace_toFG_of_signing_time (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {t : Time}
    (hh : rho.key y ∉ rho.faultyAt t)
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t)
    (hw : (projectedTrace S epochOf rho hn).awake y t)
    (hs : S.sign (pubOf E) y t = true) :
    ∃ k l, (projectedTrace S epochOf rho hn).projAC.CallAt y k l ∧
      l.call = .toFG ∧ (projectedTrace S epochOf rho hn).time k = t := by
  obtain ⟨haw, ht, hhor⟩ := (nativeTrace_awake_iff S epochOf rho hn y t).mp
    ((projectedTrace_awake S epochOf rho hn y t).mp hw)
  obtain ⟨i, he⟩ := List.mem_iff_getElem?.mp (hv.tick_total (rho.key y) t ht hhor hh haw)
  have hq : NativeTickQuery S epochOf rho hn y (nativeCutMap S epochOf rho hn i) t true i := by
    rw [nativeTickQuery_iff]
    exact ⟨he, rfl, hp, hs.symm⟩
  have hc := nativeTickQuery_calendar S epochOf rho hn hv hq
  have hm : true ∈ Compose.calendarCalls
      ((timedCutsAt S epochOf rho hn (rho.key y) i).map Prod.snd) := by
    rw [hc]; simp
  obtain ⟨l, hl, hcall⟩ := (Compose.calendarCalls_mem _ true).mp hm
  obtain ⟨tc, htc, htc'⟩ := List.mem_map.mp hl
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp htc
  have hclock := timedCutsAt_clock S epochOf rho hn hv he rfl htc
  have ha := nativeTrace_at S epochOf rho hn he hj
  refine ⟨nativeCutMap S epochOf rho hn i + j, l, ?_, ?_, ?_⟩
  · apply (projectedTrace_projAC_callAt S epochOf rho hn _ _ _).mpr
    apply (nativeACTrace_callAt S epochOf rho hn _ _ _).mpr
    refine ⟨?_, ?_⟩
    · simpa only [Model.Event.node, Model.Run.ownKey, rho.key.symm_apply_apply] using ha.1
    · rw [ha.2.2.2.2.1, htc']
  · simpa using hcall
  · rw [projectedTrace_time, ha.2.1]
    exact hclock

end Consensus.Goldilocks.Dynasty.Simulation

end
