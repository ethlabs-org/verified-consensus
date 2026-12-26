module
public import ConsensusLeanTest.Layers.Modules.Feature.Lifetime
public import ConsensusLeanTest.Layers.Modules.Chain.Laws

public section

/-! # A shorter lifetime keeps the laws -/

namespace Consensus.Layers.Modules.LockRule

variable {V B : Type} [PartialOrder B] {ρ : LockRule V B} {k l : Nat}

theorem Backed.upTo (h : ρ.Backed k) : (ρ.upTo l).Backed l := fun r v j L ⟨M, hM, h1, h2⟩ =>
  ⟨by omega, h1 ▸ (h r v j M hM).2⟩

theorem Rooted.upTo (h : ρ.Rooted k) : (ρ.upTo l).Rooted k := fun r v j _ ⟨M, hM, h1, _⟩ =>
  h1 ▸ h r v j M hM

theorem Covers.upTo (h : ρ.Covers k k) (hl : l ≤ k) : (ρ.upTo l).Covers k l := fun r v j X hX =>
  let ⟨M, hM, h1, h2⟩ := h r v j X hX
  ⟨⟨X, min M.last (j + l)⟩, ⟨M, hM, h1.symm, rfl⟩, rfl, le_min (by omega) le_rfl⟩

theorem Sound.upTo [OrderBot B] {D : Design V B} {during : Run V B → Prop}
    (h : ρ.Sound D during k) (hl : l ≤ k) : (ρ.upTo l).Sound D during k where
  backed r v j L hL := ⟨(h.backed.upTo r v j L hL).1.trans (by omega),
    (h.backed.upTo r v j L hL).2⟩
  fits r v tree back j _ := fun ⟨M, hM, h1, _⟩ => h1 ▸ h.fits r v tree back j M hM
  steady r hr hd s j C h1 h2 v _ := fun ⟨M, hM, h3, _⟩ => h3 ▸ h.steady r hr hd s j C h1 h2 v M hM

end Consensus.Layers.Modules.LockRule
end
