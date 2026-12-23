module
public import ConsensusLean.Spec.Model.Leaders
public import ConsensusLean.Milestones.Progress
public import ConsensusLean.Milestones.SysOf

@[expose] public section

/-! # The progress reader of slot leaders (L1)

`Leaders.progress` is the L0 progress reader that slot leaders give: the leader pattern of a
requirement recurs, honest and ready, or few validators are not ready. The proofs use it to bring
the system-level definition (`Milestones/CorrectProtocol`) to single runs. -/

namespace Consensus.Model

open Blocks

/-- The progress reader of the leaders `L`: a recurrence reads the selections of the slots'
leading roles; a bound on the validators that are not ready reads the environment point alone. -/
def Leaders.progress {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (V : Type)
    [Fintype V] [DecidableEq V] : Progress (sysOf O F V) ProgressReq where
  toExternal := sysExternal O F V
  holds π c s e p x := match π with
    | .recur ρ => PatternRecurrence p x.1 (fun s => x.2 (L.role (pubOf p.env) s))
        (L.grid (pubOf p.env)) ρ c s e
    | .notReadyAtMost m => NotReadyOn p m c s e
  mono := by
    intro π c s s' e e' p x hs he h
    cases π <;>
      exact fun t ht hst hh => h t (le_trans (max_le_max hs le_rfl) ht) (le_trans hst he) hh
  shrink := by
    intro π c s e p x b hb h
    cases π with
    | recur ρ =>
      intro t ht hst hh
      obtain ⟨s, h1, h2, h3⟩ := h t ht hst (le_trans hh hb)
      refine ⟨s, h1, h2, fun j hj => ?_⟩
      obtain ⟨hne, hk⟩ := h3 j hj
      exact ⟨hne, fun k hk' => ⟨(hk k hk').1, fun hf =>
        (hk k hk').2 (p.faultyAt_mono (min_le_min_left _ hb) hf)⟩⟩
    | notReadyAtMost m => exact fun t ht hst hh => h t ht hst (le_trans hh hb)
  submit_irrel := by
    intro π c s e p x σ h
    cases π <;> exact h

end Consensus.Model

end
