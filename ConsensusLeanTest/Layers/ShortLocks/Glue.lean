module
public import ConsensusLeanTest.Layers.Paper.Glue
public import ConsensusLeanTest.Layers.ShortLocks.Level
public import ConsensusLeanTest.Layers.ShortLocks.Obligations

public section

/-! # The obligations give the claims with a shorter lifetime -/

namespace Consensus.Layers.ShortLocks

open Chain Paper

theorem fair {V B : Type} [PartialOrder B] [OrderBot B] {ρ : LockRule V B} {r : Run V B}
    {P : Parts V B} {k : Nat} (h : ρ.Fair r P k) (l : Nat) : (ρ.upTo l).Fair r P k := by
  rintro v j H _ ⟨L, hL, rfl⟩ hj
  exact h v j H L hL (hj.trans (min_le_left _ _))

/-- All claims for slow locks with a shorter life, with any way of counting and of proposing. -/
theorem shortClaims (h : ChainWorks) (hl : SlowLocks) (hf : SlowFair) (hw : ShorterWorks)
    {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat}
    {b : Ballot V B} {k l : Nat} (hk : l ≤ k) (hc : Counts size) (hb : Balloting b)
    (hs : ∀ s, b.Smooth s) (r : Run V B) :
    let P := simple size { writes := (slowLocks k).upTo l } b
    r.Follows P → r.HasHeads P ∧ (∀ g, (r.outcome P).Safe l g) ∧ (∀ g, (r.outcome P).Live l g) ∧
      (r.outcome P).Survives k l := by
  intro P hr
  obtain ⟨l1, l2, l3⟩ := hl V B k
  obtain ⟨w1, w2, w3, w4⟩ := hw V B _ k l hk l1
  obtain ⟨m1, m2⟩ := still ((slowLocks (V := V) (B := B) k).upTo l)
  have c := h.counting V B P r hc hr
  obtain ⟨q, _⟩ := h.reads V B P r rfl c hr
  obtain ⟨h1, h2⟩ := h.again hc w1 m1 (w4 l2) hb hs hr
  exact ⟨(h.fromStart hc w1 m1 hb hs hr l).1, h1, h2,
    (h.through hk hc w2 m1 (fair (hf V B P r k q c hr) l) (w3 k hk l3) (m2 r P) hb hr).1⟩

theorem claims (h : ChainWorks) (hn : NumbersCount) (hl : SlowLocks) (hf : SlowFair)
    (hw : ShorterWorks) (ho : OneProposal) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]
    {k l : Nat} (hk : l ≤ k) : Claims V B k l :=
  shortClaims h hl hf hw hk (hn V) (ho V B).1 (ho V B).2

end Consensus.Layers.ShortLocks
end
