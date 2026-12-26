module
public import ConsensusLeanTest.Layers.Modules.Level.Nodes
public import ConsensusLeanTest.Layers.Modules.Level.RestartsGlue
public import ConsensusLeanTest.Layers.Modules.Node.Glue
public import ConsensusLeanTest.Layers.Modules.Generic.Compose

public section

/-! # The claims of the node level follow from those of the level with restarts -/

namespace Consensus.Layers.Modules.Nodes

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k : Nat}

theorem linked (fits : Slow.Fits) (coded : Slow.Coded) (follows : Node.Follows)
    (locks : Node.SameLocks) (good : Node.GoodSlots) (hk : 2 ≤ k) :
    Node.Linked (Slow.code k : Node.Code V B) :=
  Node.linked (D := Paper.design k) follows locks good (fun _ => measure_ncard) hk le_rfl
    (coded V B k (by omega)) (Slow.backed (by omega)) Slow.shrinks (fits V B k hk) Slow.rooted

omit [Finite V] in
theorem calm (h : Node.Linked (Slow.code k : Node.Code V B)) (r : Node.Net V B)
    (hr : r.Valid (Slow.code k)) (g s : Nat) (hs : r.Calm (Slow.code k) g s) :
    Restarts.calm k (r.chain (Slow.code k)) g s := by
  have hg := fun i hi => (h.good r hr i (hs.1 i hi)).1
  rcases hs with ⟨-, rfl | hs⟩
  · exact Or.inl ⟨rfl, fun i => hg i (Nat.zero_le i)⟩
  · exact Or.inr ⟨hg, by simp only [Slow.code] at hs; omega⟩

/-- **The link to the paper level is still there**: it is made of the two steps. -/
noncomputable def refinesPaper (h : Node.Linked (Slow.code k : Node.Code V B)) (coded : Slow.Coded)
    (remembers : Node.Remembers) (hk : 2 ≤ k) (fin : ∀ X : B, {Y | Y ≤ X}.Finite) :
    Refines (Node.system (Slow.code (V := V) (B := B) k)) (Node.terms (Slow.code k))
      (chainSystem (Led.chain (D := Paper.design (V := V) (B := B) k))) (Paper.terms k) :=
  (h.refines (calm h)).comp (Restarts.refines coded remembers hk fin)

theorem claims (restarts : Restarts.Claims) (fits : Slow.Fits) (coded : Slow.Coded)
    (follows : Node.Follows) (locks : Node.SameLocks) (good : Node.GoodSlots) : Claims := by
  intro V B _ _ _ k hk
  have h := linked (V := V) (B := B) fits coded follows locks good hk
  by_cases fin : ∀ X : B, {Y | Y ≤ X}.Finite
  · exact h.meets (calm h) (restarts V B fin k hk).1
  · exact Node.meets_infinite fin

end Consensus.Layers.Modules.Nodes
end
