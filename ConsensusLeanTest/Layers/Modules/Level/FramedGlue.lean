module
public import ConsensusLeanTest.Layers.Modules.Level.Framed
public import ConsensusLeanTest.Layers.Modules.Feature.FramesGlue
public import ConsensusLeanTest.Layers.Modules.Feature.FinalityGlue
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.ProposalsObligations

public section

/-! # The claims with limits follow from the obligations -/

namespace Consensus.Layers.Modules.Framed

theorem claims (start : Chain.SafeFromStart) (survives : Chain.SurvivesOutage)
    (progress : Proposals.Progress) (fits : Slow.Fits) (steady : Slow.Steady)
    (accountable : Finality.Accountable) (stays : Finality.StaysOnChain)
    (limits : Frames.FromFinality) (heads : Frames.HeadExists) : Claims := by
  intro V B _ _ _ k hk f K hf D
  have hD : ∀ s, Measure (D.size s) := fun _ => measure_ncard
  have fit := fun r : Run k f K => limits V B f K r.led.chain r.honest hf r.tied
  have reading := fun r : Run k f K => Frames.reading hD r.led.follows (fit r)
  have slow := Slow.sound fits steady hk hD
  have sound : D.locks.Sound D (K.frames f).Fit k :=
    Frames.sound { slow with steady := fun r hr _ => slow.steady r hr trivial }
  have covers : D.locks.Covers D (K.frames f).Fit k k :=
    Frames.covers hD (by omega) Slow.covers fun _ h => h
  have safe := fun r : Run k f K => start V B D k hD sound.backed _ r.led.follows (reading r)
  exact ⟨meets_final accountable (fun _ => hf) (((meets_calm fun r => (safe r).1).and
      (meets_due fun r => progress V B D _ hD r.led (safe r).1 (reading r) (safe r).2
        fun g s h => ⟨h.2 s, h⟩)).and (meets_outage fun r =>
          survives V B D _ k k (by omega) le_rfl hD sound covers _ r.led.follows (fit r)
            (reading r))),
    fun r => ⟨stays V B D _ k k (by omega) le_rfl hD sound covers _ r.led.follows (fit r)
      (reading r) f hf, fun fin few => heads V B f K _ _ k _ r.honest hD (Slow.backed (by omega))
        Slow.shrinks (fits V B k hk) hf r.tied r.led.follows fin few⟩⟩

end Consensus.Layers.Modules.Framed
end
