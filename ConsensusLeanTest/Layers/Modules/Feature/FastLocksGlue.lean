module
public import ConsensusLeanTest.Layers.Modules.Feature.FastLocks
public import ConsensusLeanTest.Layers.Modules.Chain.Laws

public section

/-! # The laws of fast locks -/

namespace Consensus.Layers.Modules.Fast

variable {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat}
  {committee : Nat → Set V} {c k : Nat} {D : Design V B}

/-- In slot `j`, a voter supports the locked block, unless the others are half of the committee. So
the lock is on one chain with what all voters voted for. -/
theorem sound (hs : ∀ s, Measure (size s)) (hck : c ≤ k) :
    (fast size committee c : LockRule V B).Sound D (FewOthers size committee) k where
  backed _ _ _ _ hL := ⟨by have := hL.1; omega, hL.2.1.1⟩
  fits r v tree back j L hL i hij M hM h := by
    rcases hij.lt_or_eq with h1 | rfl
    · exact hL.2.2.2 i h1 M hM (by omega)
    · obtain ⟨R, h1, h2⟩ := hL.2.1.1
      obtain ⟨-, R', h3, h4⟩ := back i M hM
      obtain rfl := Option.some.inj (h1.symm.trans h3)
      exact tree _ _ _ h2 h4
  steady r hr hf s j C hall h v L hL := by
    have hsj : s < j := let ⟨_, h1, h2, _⟩ := h; h1.trans_le h2
    obtain ⟨x, ⟨⟨X, hX, hLX⟩, -⟩, hx⟩ :
        ∃ x ∈ support (r.seen v j 2) (r.seen v j 6) L.block, x ∈ r.voters j := by
      by_contra hn
      have h1 := (hs j).mono _ (r.others j) fun x hx => ((hr.genuine v j 2 x _
        hx.1.choose_spec.1).1).resolve_left fun h => hn ⟨x, hx, h⟩
      have h2 := hL.2.1.2
      have h3 := hf j
      omega
    exact hr.tree _ _ _ (hall j hsj le_rfl x hx) ((hr.genuine v j 2 x X hX).2 hx ▸ hLX)

end Consensus.Layers.Modules.Fast
end
