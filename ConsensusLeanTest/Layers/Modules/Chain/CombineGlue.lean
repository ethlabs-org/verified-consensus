module
public import ConsensusLeanTest.Layers.Modules.Chain.Combine
public import ConsensusLeanTest.Layers.Modules.Chain.Glue
public import ConsensusLeanTest.Layers.Modules.Chain.ReadingGlue

public section

/-! # The laws of a combination follow from those of its parts -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B] [OrderBot B] {D : Design V B}

namespace LockRule

variable {ρ ρ' : LockRule V B} {k l : Nat}

theorem Sound.and {c c' : Run V B → Prop} (h : ρ.Sound D c k) (h' : ρ'.Sound D c' k) :
    (ρ.and ρ').Sound D (fun r => c r ∧ c' r) k where
  backed r v j s X hX := hX.elim (h.backed r v j s X) (h'.backed r v j s X)
  shrinks r v j s s' hs := Set.union_subset_union (h.shrinks r v j s s' hs)
    (h'.shrinks r v j s s' hs)
  fits r v ht hr hs j s h2 X hX := hX.elim (h.fits r v ht hr hs j s h2 X)
    (h'.fits r v ht hr hs j s h2 X)
  steady r hr hc q s j C h1 h2 h3 v s' X hX := hX.elim
    (h.steady r hr hc.1 q s j C h1 h2 h3 v s' X) (h'.steady r hr hc.2 q s j C h1 h2 h3 v s' X)

theorem Covers.and {c c' : Run V B → Prop} (h : ρ.Covers D c k l) (hc : ∀ r, c' r → c r) :
    (ρ.and ρ').Covers D c' k l := fun r hr hd v j s X h1 h2 h3 h4 h5 =>
  Or.inl (h r hr (hc r hd) v j s X h1 h2 h3 h4 h5)

end LockRule

/-- **The offer of a level** with simple results and heads, from the laws of its
locks, safety in calm periods, and progress. -/
theorem offers [Finite V] {R : Type} {chain : R → Run V B} {p : Calm V B}
    {due : R → B → V → Nat → Prop} {during : Run V B → Prop} {k l : Nat} (head : Chain.HeadExists)
    (survives : Chain.SurvivesOutage) (hD : ∀ s, Measure (D.size s)) (h1 : 1 ≤ l) (h2 : l ≤ k)
    (sound : D.locks.Sound D during k) (covers : D.locks.Covers D during k l)
    (follows : ∀ r, (chain r).Follows D) (safe : ∀ r, (chain r).SafeIn p)
    (progress : ∀ r X v s, due r X v s → (chain r).Confirms v s X)
    (simple : D = .simple D.size D.locks := by rfl) : Offers D chain p due during k l := by
  have lasts := fun r hc => survives V B D during k l h1 h2 hD sound covers (chain r) (follows r)
    hc (simple ▸ .simple hD (simple ▸ follows r))
  refine ⟨((meets_calm safe).and (meets_due progress)).and ?_, ?_, fun fin r => ?_⟩
  · exact .of_chain (fun _ r _ _ _ _ _ _ ⟨hc, m, e, h1, h2, h3, h4, h5⟩ hC hC' =>
        (lasts r hc).during m e h1 _ _ _ h2 hC _ h5 _ h3 h4 _ hC')
      (fun _ _ _ _ _ _ _ hr => hr.2.elim)
      (fun r _ _ w _ _ ⟨hc, m, e, h1, h2, h3, h4⟩ hC =>
        (lasts r hc).after m e h1 _ _ _ h2 hC _ h3 w h4) fun _ _ _ _ _ hr => hr.2.elim
  · intro r v s C hC hs s' hs'
    rcases hs with ⟨g, hg⟩ | ⟨hc, m, e, h1, h2⟩
    · exact ((safe r).stays g s hg v C hC s' hs').1
    · exact (lasts r hc).votes m e h1 s v C h2 hC s' hs'
  · rw [simple]
    exact head V B D.size D.locks k hD sound.backed sound.shrinks sound.fits (follows r).tree
      fin (chain r) (follows r).writes

end Consensus.Layers.Modules
end
