module
public import ConsensusLeanTest.Layers.Modules.Chain.Obligations
import Mathlib.Data.Set.Card.Arithmetic

public section

/-! # From the obligations to the claims

Two terms are met together if each is met. So a level collects what it offers piece by piece. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B] [OrderBot B] {D : Design V B}

theorem Meets.and {V T P X : Type} [LE P] {S : System V T P X} {A A' : Terms S} (h : Meets S A)
    (h' : Meets S A') : Meets S (A.and A') where
  nested c c' o o' hc ho ho' r v t x hr := hr.elim (h.nested c c' o o' hc ho ho' r v t x)
    (h'.nested c c' o o' hc ho ho' r v t x)
  agree c o ho r v t w u x y hr := hr.elim (h.agree c o ho r v t w u x y)
    (h'.agree c o ho r v t w u x y)
  keep c o ho r v t w u x hr := hr.elim (h.keep c o ho r v t w u x) (h'.keep c o ho r v t w u x)
  survive o ho r v t w u x hr := hr.elim (h.survive o ho r v t w u x) (h'.survive o ho r v t w u x)
  live c o ho r i v t hr := hr.elim (h.live c o ho r i v t) (h'.live c o ho r i v t)

omit [OrderBot B] in
/-- Claims about runs are claims about what they show. -/
theorem Meets.of_chain {R : Type} {chain : R → Run V B} {A : Terms (chainSystem chain)}
    (agree : ∀ c r v s w s' C C', A.agree c r v s w s' → (chain r).Confirms v s C →
      (chain r).Confirms w s' C' → OneChain C C')
    (keep : ∀ c r v s w s' C, A.keep c r v s w s' → (chain r).Confirms v s C →
      (chain r).Confirms w s' C)
    (survive : ∀ r v s w s' C, A.survive r v s w s' → (chain r).Confirms v s C →
      (chain r).Confirms w s' C)
    (live : ∀ c r X v s, A.due c r X v s → (chain r).Confirms v s X) :
    Meets (chainSystem chain) A where
  nested c c' o o' hc ho ho' := by cases c <;> cases c' <;> cases ho <;> cases ho' <;> intros <;>
    assumption
  agree c o ho r v s w s' C C' hr := by cases c <;> cases ho <;> exact agree _ r v s w s' C C' hr
  keep c o ho r v s w s' C hr := by cases c <;> cases ho <;> exact keep _ r v s w s' C hr
  survive o ho r v s w s' C hr := by cases ho; exact survive r v s w s' C hr
  live c o ho r X v s hr := by cases c <;> cases ho <;> exact ⟨X, live _ r X v s hr, le_rfl⟩

omit [OrderBot B] in
theorem meets_calm {R : Type} {chain : R → Run V B} {p : Calm V B}
    (h : ∀ r, (chain r).SafeIn p) : Meets _ (calmTerms chain p) :=
  .of_chain (fun _ r _ _ _ _ _ _ ⟨g, h1, h2⟩ => (h r).agree g _ _ h1 h2 _ _ _ _)
    (fun _ r _ _ w _ _ ⟨h1, h2, g, h3⟩ hC => ((h r).stays g _ h3 _ _ hC _ h1).2 w h2)
    (fun _ _ _ _ _ _ hr => hr.elim) fun _ _ _ _ _ hr => hr.elim

omit [OrderBot B] in
theorem meets_outage {R : Type} {chain : R → Run V B} {k l : Nat}
    (h : ∀ r, (chain r).SurvivesIn D k l) : Meets _ (outageTerms D chain k l) :=
  .of_chain (fun _ r _ _ _ _ _ _ ⟨m, e, h1, h2, h3, h4, h5⟩ hC hC' =>
      (h r).during m e h1 _ _ _ h2 hC _ h5 _ h3 h4 _ hC')
    (fun _ _ _ _ _ _ _ hr => hr.elim)
    (fun r _ _ w _ _ ⟨m, e, h1, h2, h3, h4⟩ hC => (h r).after m e h1 _ _ _ h2 hC _ h3 w h4)
    fun _ _ _ _ _ hr => hr.elim

omit [OrderBot B] in
/-- Two kinds of calm periods, if the second is the first when it begins in slot 0. -/
theorem Run.SafeIn.or {r : Run V B} {d : Nat} (h : r.SafeIn (fromStart D))
    (h' : r.SafeIn (healed D d)) : r.SafeIn (recovering D d) where
  locks g s hs := hs.elim (h.locks g s) (h'.locks g s)
  stays g s hs := hs.elim (h.stays g s) (h'.stays g s)
  agree g s s' hs hs' := by
    rcases hs with ⟨rfl, hs⟩ | hs
    · exact h.agree 0 s s' ⟨rfl, hs⟩ ⟨rfl, hs⟩
    · rcases hs' with ⟨rfl, hs'⟩ | hs'
      · exact h.agree 0 s s' ⟨rfl, hs'⟩ ⟨rfl, hs'⟩
      · exact h'.agree g s s' hs hs'

omit [PartialOrder B] [OrderBot B] in
/-- Calm periods are good and go on. -/
theorem calm_good {d : Nat} {r : Run V B} (g s : Nat) (h : recovering D d r g s) :
    r.Good D s ∧ recovering D d r g (s + 1) :=
  h.elim (fun h => ⟨h.2 s, Or.inl h⟩) fun h => ⟨h.1 s (by have := h.2; omega),
    Or.inr ⟨h.1, by have := h.2; omega⟩⟩

omit [OrderBot B] in
theorem votes_follow {r : Run V B} {p : Calm V B} {k l : Nat} (h : r.SafeIn p)
    (h' : r.SurvivesIn D k l) : r.VotesFollow D p k l := fun v s C hC hs s' hs' =>
  hs.elim (fun ⟨g, hg⟩ => (h.stays g s hg v C hC s' hs').1)
    fun ⟨m, e, h1, h2⟩ => h'.votes m e h1 s v C h2 hC s' hs'

omit [OrderBot B] in
theorem meets_due {R : Type} {chain : R → Run V B} {due : R → B → V → Nat → Prop}
    (h : ∀ r X v s, due r X v s → (chain r).Confirms v s X) : Meets _ (dueTerms chain due) :=
  .of_chain (fun _ _ _ _ _ _ _ _ hr => hr.elim) (fun _ _ _ _ _ _ _ hr => hr.elim)
    (fun _ _ _ _ _ _ hr => hr.elim) fun _ r X v s hr => h r X v s hr

theorem measure_ncard [Finite V] : Measure (Set.ncard : Set V → Nat) where
  empty := Set.ncard_empty V
  mono _ _ h := Set.ncard_le_ncard h (Set.toFinite _)
  add A A' := Set.ncard_union_add_ncard_inter A A' (Set.toFinite _) (Set.toFinite _)

end Consensus.Layers.Modules
end
