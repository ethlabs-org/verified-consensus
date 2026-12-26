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
  backed _ _ _ _ _ hX := ⟨hX.1.trans (by omega), hX.2.1.1⟩
  shrinks _ _ _ _ _ h _ hX := ⟨h.trans hX.1, hX.2⟩
  fits r v tree back shrinks j s hs X hX i hij Y hY := by
    rcases hij.lt_or_eq with h1 | rfl
    · exact hX.2.2.2 i h1 Y (shrinks i s (j + 1) (by omega) hY)
    · obtain ⟨R, h1, h2⟩ := hX.2.1.1
      obtain ⟨-, R', h3, h4⟩ := back i s Y hY
      obtain rfl := Option.some.inj (h1.symm.trans h3)
      exact tree _ _ _ h2 h4
  steady r hr hf _ s j C hall h _ v s' X hX := by
    have hsj : s < j := let ⟨_, h1, h2, _⟩ := h; h1.trans_le h2
    obtain ⟨x, ⟨⟨Y, hY, hXY⟩, -⟩, hx⟩ :
        ∃ x ∈ support (r.seen v j 2) (r.seen v j 6) X, x ∈ r.voters j := by
      by_contra hn
      have h1 := (hs j).mono _ (r.others j) fun x hx => ((hr.genuine v j 2 x _
        hx.1.choose_spec.1).1).resolve_left fun h => hn ⟨x, hx, h⟩
      have h2 := hX.2.1.2
      have h3 := hf j
      omega
    exact hr.tree _ _ _ (hall j hsj le_rfl x hx) ((hr.genuine v j 2 x Y hY).2 hx ▸ hXY)

end Consensus.Layers.Modules.Fast
end
