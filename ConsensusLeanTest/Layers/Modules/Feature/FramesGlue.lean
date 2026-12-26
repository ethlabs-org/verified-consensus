module
public import ConsensusLeanTest.Layers.Modules.Feature.FramesObligations
public import ConsensusLeanTest.Layers.Modules.Chain.ReadingGlue

public section

/-! # A limited chain keeps the laws, if its limits have theirs -/

namespace Consensus.Layers.Modules.Frames

variable {V B : Type} [PartialOrder B] [OrderBot B] {F : Frames V B} {size : Nat → Set V → Nat}
  {ρ : LockRule V B} {k l : Nat}

/-- Results and heads of a limited chain have a reading. A block is clear if nobody was locked
against it. -/
def reading (hs : ∀ s, Measure (size s)) {r : Run V B} (h : r.Follows (.framed F size ρ))
    (fit : F.Fit r) : r.Reading (.framed F size ρ) where
  floor := F.root
  clear s C := ∀ u t X, t < s → r.Locked u t X → OneChain C X
  fromLock := fit.rooted
  isClear _ _ h := h
  sound v s R C hR hC := by
    by_cases hv : v ∈ r.awake s
    · obtain ⟨R', h1, -, h2, -⟩ := h.results s v hv
      obtain rfl := Option.some.inj (hR.symm.trans h1)
      exact h2.symm.imp (Majority.mono (hs s) hC) (hC.trans ·.le)
    · exact absurd ((h.asleep s v hv).symm.trans hR).symm (Option.some_ne_none R)
  complete s v hv C hC held := by
    obtain ⟨R, h1, h2, -, h3⟩ := h.results s v hv
    refine ⟨R, h1, ?_⟩
    have root : OneChain C (F.root v (s + 1)) := (fit.rooted v (s + 1)).elim
      (fun h => h ▸ Or.inr bot_le) fun ⟨u, t, h4, h5⟩ => held u t _ h4 h5
    exact root.elim (·.trans h2) (h3 C hC)
  locks _ _ _ _ hH := hH.aboveLocks
  reaches s v _ votes sub H hH C hC hX held := by
    have root : OneChain C (F.root v (s + 1)) := (fit.rooted v (s + 1)).elim
      (fun h => h ▸ Or.inr bot_le) fun ⟨u, t, h4, h5⟩ => held u t _ h4 h5
    obtain ⟨x, Y, hY, hCY⟩ := hC.voter (hs s)
    refine root.elim (·.trans hH.aboveRoot) fun hr => ?_
    exact (fit.stays v s (s + 1) C (by omega) (Or.inl ⟨x, Y, sub hY, hCY⟩) held).elim
      (fun ha => hH.aboveMajorities C ha hr hC hX) (·.trans hH.aboveRoot)
  agrees s v _ w _ votes sub sub' H H' h1 h2 hm held := by
    have le : ∀ {v w : V} {H H' : B}, votes ⊆ r.seen w s 5 →
        (Majority (size s) votes votes (F.root v (s + 1)) ∧
          ∀ X, r.Locked v (s + 1) X → Majority (size s) votes votes X) →
        (Majority (size s) votes votes (F.root w (s + 1)) ∧
          ∀ X, r.Locked w (s + 1) X → Majority (size s) votes votes X) →
        r.FramedHead F size v s votes H → r.FramedHead F size w s votes H' → H ≤ H' := by
      intro v w H H' sub hv hw h1 h2
      have hH : Majority (size s) votes votes H :=
        h1.isOne.elim (fun h => h ▸ hv.1) fun h => h.elim (hv.2 H) id
      have one : ∀ X, Majority (size s) votes votes X → OneChain H X := fun X hX =>
        let ⟨_, h3, h4⟩ := share (hs s) subset_rfl subset_rfl hH hX
        h.tree _ _ _ h3 h4
      obtain ⟨x, Y, hY, hHY⟩ := hH.voter (hs s)
      refine (one _ hw.1).elim (·.trans h2.aboveRoot) fun hr => ?_
      exact (fit.stays w s (s + 1) H (by omega) (Or.inl ⟨x, Y, sub hY, hHY⟩) (held H hH)).elim
        (fun ha => h2.aboveMajorities H ha hr hH fun X hX => one X (hw.2 X hX))
        (·.trans h2.aboveRoot)
    have hv := hm v (Or.inl rfl)
    have hw := hm w (Or.inr rfl)
    exact (le sub' hv hw h1 h2).antisymm (le sub hw hv h2 h1)

omit [OrderBot B] in
theorem backed (h : ρ.Backed l) : (ρ.within F).Backed l := fun r v j s X hX => h r v j s X hX.1

/-- Locks that move back keep the laws. -/
theorem sound {D : Design V B} {during : Run V B → Prop} (h : ρ.Sound D during k) :
    (ρ.within F).Sound D during k where
  backed := backed h.backed
  shrinks r v j s s' hs _ hX :=
    ⟨h.shrinks r v j s s' hs hX.1, fun t h1 h2 => hX.2 t h1 (h2.trans hs)⟩
  fits r v tree back shrinks j s hs X hX := h.fits r v tree back shrinks j s hs X hX.1
  steady r hr hd q s j C h1 h2 h3 v s' X hX := h.steady r hr hd q s j C h1 h2 h3 v s' X hX.1

/-- A lock stays where it is as long as nobody holds a lock against it. -/
theorem covers (hs : ∀ s, Measure (size s)) (hk : 1 ≤ k) {during : Run V B → Prop}
    (h : ρ.Covers (.framed F size ρ) during k l) (fit : ∀ r, during r → F.Fit r) :
    (ρ.within F).Covers (.framed F size ρ) during k l := by
  intro r hr hd v j s X h1 h2 h3 h4 h5
  refine ⟨h r hr hd v j s X h1 h2 h3 h4 h5, fun t h6 h7 => ?_⟩
  refine (fit r hd).stays v j t X h6 ?_ fun u t' Y h8 => h5 t' (by omega) u Y
  obtain ⟨R, h8, h9⟩ := h1.2 j (by omega) le_rfl
  refine ((reading hs hr (fit r hd)).sound v j R X h8 h9).imp (fun hm => ?_) id
  obtain ⟨x, Y, hY, hXY⟩ := hm.voter (hs j)
  have hv : v ∈ r.awake j := by
    by_contra hv
    exact Option.some_ne_none R (h8.symm.trans (hr.asleep j v hv))
  exact ⟨x, Y, hr.keeps j v hv 2 5 (by omega) hY, hXY⟩

end Consensus.Layers.Modules.Frames
end
