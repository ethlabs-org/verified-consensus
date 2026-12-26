module
public import ConsensusLeanTest.Layers.Modules.Node.Obligations
public import ConsensusLeanTest.Layers.Modules.Generic.Transfer

public section

/-! # The node level refines the level with restarts, for any code -/

namespace Consensus.Layers.Modules.Node

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {c : Code V B}

/-- What the obligations say about one code. -/
structure Linked (c : Code V B) : Prop where
  follows : ∀ r : Net V B, r.Valid c →
    (r.chain c).Follows c.restarting ∧ (r.proposals c).Rules c.restarting (r.chain c)
  locks : ∀ r : Net V B, ∀ s, ∀ v ∈ r.awake s, ∀ X, (r.chain c).Locked v (s + 1) X ↔
    ∃ Y, (r.state c v (4 * s + 6)).Bound c (s + 1) Y ∧ X ≤ Y
  good : ∀ r : Net V B, r.Valid c → ∀ s, r.Good c s → (r.chain c).Good c.restarting s ∧
    ∀ p, r.proposer (s + 1) = some p → ∀ v ∈ r.awake s,
      (r.proposals c).received (s + 1) v = some (r.proposal c s p)

theorem linked {D : Design V B} (follows : Follows) (locks : SameLocks) (good : GoodSlots)
    (hD : ∀ s, Measure (D.size s)) (h1 : 2 ≤ c.life) (h2 : c.life ≤ c.keep)
    (h : (∀ a b c : B, a ≤ c → b ≤ c → OneChain a b) → (∀ X : B, {Y | Y ≤ X}.Finite) →
      c.Implements D) (hb : D.locks.Backed c.life) (hs : D.locks.Shrinks)
    (hf : D.locks.Fits c.life) (hk : D.locks.Rooted c.keep) : Linked c where
  follows r hr := follows V B c D hD h1 h2 (h hr.tree hr.finite) hb hs hf hk r hr
  locks r s v hv X := by
    have e := locks V B c r s v hv
    refine ⟨fun ⟨j, h1, ⟨Y, h2, h3⟩, h4⟩ => ⟨Y, ⟨(j, Y), e ▸ h2, rfl, h1, h4⟩, h3⟩, ?_⟩
    rintro ⟨Y, ⟨⟨j, Y'⟩, h1, rfl, h2, h3⟩, h4⟩
    exact ⟨j, h2, ⟨Y', by rw [e] at h1; exact h1, h4⟩, h3⟩
  good r hr := good V B c r hr

omit [Finite V] in
/-- **The output is the same** at both levels. -/
theorem Linked.confirms (h : Linked c) {r : Net V B} (hr : r.Valid c) (v : V) (s : Nat) (C : B) :
    (r.state c v (4 * s + 6)).Confirms c s C ↔ (r.chain c).Confirms v s C := by
  refine and_congr_right fun ⟨R, hR, _⟩ => ?_
  have hv : v ∈ r.awake s := by
    by_contra hn
    exact Option.some_ne_none R (hR.symm.trans ((h.follows r hr).1.asleep s v hn))
  constructor
  · intro hC X hX
    obtain ⟨Y, hY, hXY⟩ := (h.locks r s v hv X).1 hX
    exact (hC Y hY).elim (fun h => hr.tree _ _ _ h hXY) fun h => Or.inr (hXY.trans h)
  · exact fun hC Y hY => hC Y ((h.locks r s v hv Y).2 ⟨Y, hY, le_rfl⟩)

omit [Finite V] in
theorem Linked.outage (h : Linked c) {r : Net V B} (hr : r.Valid c) {m e : Nat}
    (o : r.Outage c m e) : (r.chain c).Outage c.restarting c.keep c.life m e :=
  ⟨fun i hi => (h.good r hr i (o.before i hi)).1, fun i hi => (h.good r hr i (o.after i hi)).1,
    o.short, o.stayed⟩

omit [Finite V] in
/-- **The node level refines the level with restarts.** -/
noncomputable def Linked.refines (h : Linked c) {p : Calm V B}
    (hp : ∀ r : Net V B, r.Valid c → ∀ g s, r.Calm c g s → p (r.chain c) g s) :
    Refines (system c) (terms c) (chainSystem (Led.chain (D := c.restarting)))
      (((calmTerms _ p).and (dueTerms _ (Led.Due p))).and
        (outageTerms c.restarting _ c.keep c.life)) where
  run r := ⟨r.1.chain c, r.1.proposals c, (h.follows r.1 r.2).1, (h.follows r.1 r.2).2⟩
  time _ _ s := s
  content _ C := C
  mono _ _ _ h := h
  outputs k o ho := ⟨fun q v s => q.chain.Confirms v s, by cases k <;> cases ho <;> rfl, by
    cases k <;> cases ho <;> exact fun r v s C => (h.confirms r.2 v s C).trans
      ⟨fun hC => ⟨C, hC, le_rfl⟩, fun ⟨E, ⟨⟨R, h1, h2⟩, h3⟩, hCE⟩ => ⟨⟨R, h1, hCE.trans h2⟩,
        fun X hX => (h3 X hX).elim (fun h => Or.inl (hCE.trans h)) fun h => r.2.tree _ _ _ hCE h⟩⟩⟩
  missing k hk := by cases k <;> cases hk; rfl
  honest _ _ _ hv := Or.inl (Or.inl hv)
  agree _ r _ _ _ _ := fun ⟨_, _, ha⟩ => ha.imp
    (fun ⟨g, h1, h2⟩ => Or.inl ⟨g, hp _ r.2 g _ h1, hp _ r.2 g _ h2⟩)
    fun ⟨m, e, o, ha⟩ => ⟨m, e, h.outage r.2 o, ha⟩
  keep _ r _ _ _ _ := fun ⟨_, h2, h3, g, h4⟩ => Or.inl (Or.inl ⟨h3, h2, g, hp _ r.2 g _ h4⟩)
  survive r _ _ _ _ := fun ⟨_, h2, m, e, o, h3, h4⟩ => Or.inr ⟨m, e, h.outage r.2 o, h3, h4, h2⟩
  due _ r X v _ := fun ⟨hv, g, s, ht, hc, ⟨q, hq⟩, hX⟩ => ⟨X, Or.inl (Or.inr ⟨g, s, q,
    r.1.proposal c s q, ht, hp _ r.2 g s hc, by simp [Net.proposals, hq],
    (h.good r.1 r.2 s (hc.1 s (by rcases hc.2 with h | h <;> omega))).2 q hq, ht ▸ hv, hX⟩),
    fun _ hy => hy⟩

omit [Finite V] in
/-- Without finitely many ancestors there are no runs. -/
theorem meets_infinite (h : ¬ ∀ X : B, {Y | Y ≤ X}.Finite) : Meets (system c) (terms c) where
  nested _ _ _ _ _ _ _ r := absurd r.2.finite h
  agree _ _ _ r := absurd r.2.finite h
  keep _ _ _ r := absurd r.2.finite h
  survive _ _ r := absurd r.2.finite h
  live _ _ _ r := absurd r.2.finite h

omit [Finite V] in
/-- **The claims of a node level** follow from those of the level with restarts. -/
theorem Linked.meets (h : Linked c) {p : Calm V B}
    (hp : ∀ r : Net V B, r.Valid c → ∀ g s, r.Calm c g s → p (r.chain c) g s)
    (m : Meets (chainSystem (Led.chain (D := c.restarting)))
      (((calmTerms _ p).and (dueTerms _ (Led.Due p))).and
        (outageTerms c.restarting _ c.keep c.life))) :
    Meets (system c) (terms c) := (h.refines hp).meets (fun r => r.2.tree) m

end Consensus.Layers.Modules.Node
end
