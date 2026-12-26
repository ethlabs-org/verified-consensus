module
public import ConsensusLeanTest.Layers.Modules.Feature.FinalityObligations

public section

/-! # A chain keeps its claims when finality is added -/

namespace Consensus.Layers.Modules

variable {V B : Type} [Finite V] [PartialOrder B] {R : Type} {chain : R → Run V B}
  {fin : R → Finality V B}

theorem meets_final (o : Finality.Accountable) (hf : ∀ r, (fin r).Rules)
    {A : Terms (chainSystem chain)} (m : Meets (chainSystem chain) A) :
    Meets (finalSystem chain fin) (finalTerms chain fin A) where
  nested c c' o o' hc ho ho' r v s x _ hx := by
    cases c <;> cases c' <;> cases ho <;> cases ho' <;> first
    | exact hx
    | exact absurd hc (by decide)
    | obtain ⟨b, p, ⟨⟨R, h1, h2⟩, h3⟩, h4, h5⟩ := hx
      have hb := ((hf r).finalize b p.1 p.2 h4).2.2.1
      exact ⟨⟨R, h1, h5.trans (hb.trans h2)⟩, fun X hX => (h3 X hX).elim
        (fun h => Or.inl (h5.trans (hb.trans h))) fun h => (hf r).tree _ _ _ (h5.trans hb) h⟩
  agree c q ho r v s w s' x y hr hx hy := by
    cases c <;> cases ho
    · obtain ⟨b, p, -, h1, h2⟩ := hx
      obtain ⟨b', p', -, h1', h2'⟩ := hy
      have key : OneChain p.2 p'.2 := by
        by_contra hn
        exact absurd (o V B (fin r) (hf r) b b' p p' h1 h1' hn) (Nat.not_le.2 hr)
      exact key.elim (fun h => (hf r).tree _ _ _ (h2.trans h) h2')
        fun h => (hf r).tree _ _ _ h2 (h2'.trans h)
    · exact m.agree .stable _ rfl r v s w s' x y hr hx hy
    · exact m.agree .available _ rfl r v s w s' x y hr hx hy
  keep c q ho r v s w s' x hr hx := by
    cases c <;> cases ho
    · obtain ⟨b, p, h1, h2⟩ := hx
      exact ⟨b, p, m.keep .stable _ rfl r v s w s' b hr h1, h2⟩
    · exact m.keep .stable _ rfl r v s w s' x hr hx
    · exact m.keep .available _ rfl r v s w s' x hr hx
  survive q ho r v s w s' x hr hx := by
    cases ho
    exact m.survive _ rfl r v s w s' x hr hx
  live c q ho r X v s hr := by
    cases c <;> cases ho
    · exact hr.elim
    · exact m.live .stable _ rfl r X v s hr
    · exact m.live .available _ rfl r X v s hr

end Consensus.Layers.Modules
end
