module
public import ConsensusLeanTest.Layers.Modules.Feature.Lifetime
public import ConsensusLeanTest.Layers.Modules.Chain.Laws

public section

/-! # A shorter lifetime keeps the laws -/

namespace Consensus.Layers.Modules.LockRule

variable {V B : Type} [PartialOrder B] {ρ : LockRule V B} {k l : Nat}

theorem Backed.upTo (h : ρ.Backed k) : (ρ.upTo l).Backed l := fun r v j s X hX =>
  ⟨hX.2, (h r v j s X hX.1).2⟩

theorem Rooted.upTo (h : ρ.Rooted k) : (ρ.upTo l).Rooted k := fun r v j s X hX =>
  h r v j s X hX.1

variable [OrderBot B] {D : Design V B} {during : Run V B → Prop}

theorem Covers.upTo (h : ρ.Covers D during k k) (hl : l ≤ k) : (ρ.upTo l).Covers D during k l :=
  fun r hr hd v j s X h1 h2 h3 h4 h5 => ⟨h r hr hd v j s X h1 h2 (by omega) h4 h5, h3⟩

theorem Sound.upTo (h : ρ.Sound D during k) (hl : l ≤ k) : (ρ.upTo l).Sound D during k where
  backed r v j s X hX := ⟨hX.2.trans (by omega), (h.backed r v j s X hX.1).2⟩
  shrinks r v j s s' hs _ hX := ⟨h.shrinks r v j s s' hs hX.1, hs.trans hX.2⟩
  fits r v tree back shrinks j s hs X hX := h.fits r v tree back shrinks j s hs X hX.1
  steady r hr hd q s j C h1 h2 h3 v s' X hX := h.steady r hr hd q s j C h1 h2 h3 v s' X hX.1

end Consensus.Layers.Modules.LockRule
end
