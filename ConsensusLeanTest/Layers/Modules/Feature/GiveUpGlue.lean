module
public import ConsensusLeanTest.Layers.Modules.Feature.GiveUpObligations

public section

/-! # Giving up locks keeps the laws -/

namespace Consensus.Layers.Modules.GiveUp

variable {V B : Type} [PartialOrder B] {size : Nat → Set V → Nat} {committee : Nat → Set V}
  {ρ : LockRule V B} {k l : Nat}

/-- Who opposes a block opposes all blocks above it. -/
theorem opposers_mono (tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b) (votes : Votes V B)
    {X Y : B} (h : X ≤ Y) : opposers votes X ⊆ opposers votes Y := fun _ hx => hx.imp_left
  fun ⟨Z, hZ, hn⟩ => ⟨Z, hZ, fun hc => hn <| hc.elim (fun h' => Or.inl (h.trans h'))
    fun h' => tree _ _ _ h h'⟩

/-- **The rule is the one of the text**: if `Z` is the highest block below `Y` that is not opposed
in slot `t`, the blocks below `Y` that remain are those below `Z`. -/
theorem moves (hs : ∀ s, Measure (size s)) (tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b)
    {r : Run V B} {v : V} {t : Nat} {Y Z : B} (hZ : Z ≤ Y ∧ ¬ Opposed size committee r v t Z)
    (top : ∀ X ≤ Y, ¬ Opposed size committee r v t X → X ≤ Z) (X : B) :
    X ≤ Y ∧ ¬ Opposed size committee r v t X ↔ X ≤ Z :=
  ⟨fun h => top X h.1 h.2, fun h => ⟨h.trans hZ.1, fun ho => hZ.2 <| ho.trans <|
    Nat.mul_le_mul_left 2 ((hs t).mono _ _ (opposers_mono tree _ h))⟩⟩

theorem backed (h : ρ.Backed k) : (ρ.givingUp size committee).Backed k :=
  fun r v j s _ ⟨⟨Y, hY, hXY⟩, _⟩ => let ⟨h1, R, h2, h3⟩ := h r v j s Y hY
    ⟨h1, R, h2, hXY.trans h3⟩

variable [OrderBot B] {D : Design V B} {during : Run V B → Prop}

theorem sound (h : ρ.Sound D during k) : (ρ.givingUp size committee).Sound D during k where
  backed := backed h.backed
  shrinks r v j s s' hs _ := fun ⟨⟨Y, hY, hXY⟩, hX⟩ =>
    ⟨⟨Y, h.shrinks r v j s s' hs hY, hXY⟩, fun t h1 h2 => hX t h1 (h2.trans_le hs)⟩
  fits r v tree back shrinks j s hs _ := fun ⟨⟨Y, hY, hXY⟩, _⟩ i hij Z hZ =>
    (h.fits r v tree back shrinks j s hs Y hY i hij Z hZ).elim (fun h => Or.inl (hXY.trans h))
      fun h => tree _ _ _ hXY h
  steady r hr hd q s j C h1 h2 h3 v s' _ := fun ⟨⟨Y, hY, hXY⟩, _⟩ =>
    (h.steady r hr hd q s j C h1 h2 h3 v s' Y hY).elim (fun h => hr.tree _ _ _ h hXY)
      fun h => Or.inr (hXY.trans h)

/-- A lock that covers an outage is not given up: the voters all vote for it, and the others are
fewer than half of the committee. -/
theorem covers (hs : ∀ s, Measure (size s)) (h : ρ.Covers D during k l)
    (few : ∀ r, during r → FewOthers size committee r) :
    (ρ.givingUp size committee).Covers D during k l := by
  intro r hr hd v j s X h1 h2 h3 hall h4
  refine ⟨⟨X, h r hr hd v j s X h1 h2 h3 hall h4, le_rfl⟩, fun t ht hts _ ho => ?_⟩
  have sub : opposers (r.view v t) X ⊆ r.others t := by
    have gen : ∀ x Y, (x, Y) ∈ r.view v t →
        (x ∈ r.voters t ∨ x ∈ r.others t) ∧ (x ∈ r.voters t → Y = r.vote t x) :=
      fun x Y hx => hx.elim (hr.genuine v t 3 x Y) fun hx => hr.genuine v t 5 x Y hx.1
    rintro x (⟨Y, hY, hn⟩ | ⟨Y, Y', hY, hY', hn⟩)
    · exact (gen x Y hY).1.resolve_left fun hx =>
        hn (Or.inl ((gen x Y hY).2 hx ▸ hall t ht hts x hx))
    · exact (gen x Y hY).1.resolve_left fun hx =>
        hn (((gen x Y hY).2 hx).trans ((gen x Y' hY').2 hx).symm)
  have h5 := (hs t).mono _ _ sub
  have h6 := few r hd t
  unfold Opposed at ho
  omega

end Consensus.Layers.Modules.GiveUp
end
