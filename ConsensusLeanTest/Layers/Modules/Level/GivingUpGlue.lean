module
public import ConsensusLeanTest.Layers.Modules.Level.GivingUp
public import ConsensusLeanTest.Layers.Modules.Chain.CombineGlue
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.FastLocksGlue
public import ConsensusLeanTest.Layers.Modules.Feature.GiveUpGlue
public import ConsensusLeanTest.Layers.Modules.Feature.ProposalsObligations

public section

/-! # The claims with locks that nodes give up follow from the obligations -/

namespace Consensus.Layers.Modules.GivingUp

theorem claims (head : Chain.HeadExists) (start : Chain.SafeFromStart)
    (survives : Chain.SurvivesOutage) (progress : Proposals.Progress) (fits : Slow.Fits)
    (steady : Slow.Steady) (recovers : GiveUp.Recovers) (atOnce : GiveUp.SafeAtOnce) :
    Claims := by
  intro V B _ _ _ committee k c hc hk D
  have hD : ∀ s, Measure (D.size s) := fun _ => measure_ncard
  have parts := (Slow.sound fits steady (by omega) hD (D := D)).and
    (Fast.sound (committee := committee) hD hk)
  simp only [true_and] at parts
  have sound : D.locks.Sound D (FewOthers (fun _ => Set.ncard) committee) k := GiveUp.sound parts
  have covers : D.locks.Covers D (FewOthers (fun _ => Set.ncard) committee) k k :=
    GiveUp.covers hD (Slow.covers.and (c := fun _ => True) fun _ _ => trivial) fun _ h => h
  have safe : ∀ r : Led D, r.chain.SafeIn (calm committee k c) := fun r => by
    have h := (start V B D k hD sound.backed r.chain r.follows (.simple hD r.follows)).1
    have h' : r.chain.SafeIn (attended D (2 * k - 2)) := recovers V B _ committee _ k
      (by omega) hD parts.backed (fun _ _ _ _ _ hX => hX.imp (·.1) (·.2.1)) r.chain r.follows
    refine ⟨fun g s hs => hs.elim (h.locks g s) (h'.locks g s),
      fun g s hs => hs.elim (h.stays g s) (h'.stays g s), fun g s s' hs hs' => ?_⟩
    rcases hs with ⟨rfl, hs⟩ | hs
    · exact h.agree 0 s s' ⟨rfl, hs⟩ ⟨rfl, hs⟩
    · rcases hs' with ⟨rfl, hs'⟩ | hs'
      · exact h.agree 0 s s' ⟨rfl, hs'⟩ ⟨rfl, hs'⟩
      · exact h'.agree g s s' hs hs'
  have now := fun r : Led D => atOnce V B _ committee _ k hD parts.backed r.chain r.follows
  exact ⟨offers head survives hD (by omega) le_rfl sound covers (·.follows) safe
      fun r => progress V B D _ hD r (safe r) (.simple hD r.follows)
      (.simple hD r.follows _) fun g s h => h.elim (fun h => ⟨h.2 s, Or.inl h⟩)
        fun ⟨h, h1⟩ => ⟨(h s (by omega)).1, Or.inr ⟨h, by omega⟩⟩,
    .of_chain (fun _ r _ _ _ _ _ _ ⟨g, h1, h2⟩ hC hC' =>
        (now r g _ h1 _ _ hC).2 _ _ _ h2 hC')
      (fun _ r _ _ w _ _ ⟨h1, h2, g, h3⟩ hC => ((now r g _ h3 _ _ hC).1 _ h1).2 w h2)
      (fun _ _ _ _ _ _ hr => hr.elim) fun _ _ _ _ _ hr => hr.elim⟩

end Consensus.Layers.Modules.GivingUp
end
