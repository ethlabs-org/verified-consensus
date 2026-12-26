module
public import ConsensusLeanTest.Layers.Steps.Chain.Glue
public import ConsensusLeanTest.Layers.Steps.FastLocks.Level
public import ConsensusLeanTest.Layers.Steps.FastLocks.Obligations
public import ConsensusLeanTest.Layers.Steps.Paper.Obligations

public section

/-! # The obligations give the claims with fast locks -/

namespace Consensus.Layers.Steps.FastLocks

open Chain Paper

/-- What is still to be proved about fast locks on any other locks. -/
structure FastWorks : Prop where
  locking : FastLocking
  backed : FastBacked

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]

/-- **Fast locks on any locks `base`, with any way of counting and proposing.** All levels with fast
locks get their claims from here. -/
theorem FastWorks.claims (f : FastWorks) (h : ChainWorks) {size : Nat → Set V → Nat}
    {b : Ballot V B} {r : Run V B} {committee : Nat → Set V} {c k hold life : Nat}
    {base : (Nat → Note V B) → Nat → Set B}
    (hc : Counts size) (hch : c ≤ hold) (hl : Locking base hold) (hs : Steady base c)
    (ha : Arms base k life) (hb : Balloting b) (hsm : ∀ s, b.Smooth s) :
    let P := simple size (withFast size committee c base) b
    r.Backed P (fun _ => base) k life → r.Follows P →
      r.HasHeads P ∧ (r.outcome P).Safe hold 0 ∧ (r.outcome P).Live hold 0 ∧
        ((∀ s, 2 * P.size s (r.others s) < P.size s (committee s)) →
          (r.outcome P).Survives k life) := by
  intro P hB hr
  have hl' := f.locking V B size committee c hold base hr.tree hch hl hs
  obtain ⟨h1, h2, h3⟩ := h.fromStart hc hl' hb hsm hr
  exact ⟨h1, h2, h3, fun ho => h.through hc hl'
    (fun n m C hk hC s h1 h2 => Or.inl (ha n m C hk hC s h1 h2))
    (f.backed V B P r committee c k life base hc hr ho hB) hb hr⟩

theorem claims (f : FastWorks) (h : ChainWorks) (hn : NumbersCount) (hl : SlowLocks)
    (hB : SlowLocksBacked) (ho : OneProposal) (hs : SlowSteady) {k c : Nat} (hc : c ≤ k) :
    Claims V B k c := by
  intro committee r P hr
  obtain ⟨l1, -, l3⟩ := hl V B k hr.tree
  have hC := h.counting V B _ r (hn V) hr
  exact f.claims h (hn V) hc l1 (hs V B k c hc) l3 (ho V B).1 (ho V B).2
    (hB V B _ r k hr hC (h.chooses V B _ _ _ r hC).1) hr

end Consensus.Layers.Steps.FastLocks
end
