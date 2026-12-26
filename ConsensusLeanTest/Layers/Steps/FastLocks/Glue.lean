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
theorem FastWorks.claims (f : FastWorks) (h : ChainWorks) {P : Parts V B} {r : Run V B}
    {committee : Nat → Set V} {c k hold life : Nat} {base : (Nat → Note V B) → Nat → Set B}
    (hP : P.locks = withFast P.size committee c base) (hc : Counts P.size) (hh : hold ≤ k)
    (hch : c ≤ hold) (hl : Locking base hold) (hs : Steady base c) (ha : Arms base k life)
    (hB : r.Backed P base k hold life) (hb : Balloting P.ballot) (hsm : ∀ s, P.ballot.Smooth s)
    (hr : r.Follows P) : r.HasHeads P ∧ (r.outcome P).Safe hold 0 ∧ (r.outcome P).Live hold 0 ∧
      ((∀ s, 2 * P.size s (r.others s) < P.size s (committee s)) →
        (r.outcome P).Survives k life) := by
  have hl' : Locking P.locks hold :=
    hP ▸ f.locking V B P.size committee c hold base hr.tree hch hl hs
  obtain ⟨h1, h2, h3⟩ := h.fromStart hc hl' hb hsm hr
  exact ⟨h1, h2, h3, fun ho => h.through hh hc hl'
    (hP ▸ fun n m C hk hC s h1 h2 => Or.inl (ha n m C hk hC s h1 h2))
    (hP ▸ f.backed V B P r committee c k hold life base hc hr hch ho hB) hb hr⟩

theorem claims (f : FastWorks) (h : ChainWorks) (hn : NumbersCount) (hl : SlowLocks)
    (hB : SlowLocksBacked) (ho : OneProposal) (hs : SlowSteady) {k c : Nat} (hc : c ≤ k) :
    Claims V B k c := by
  intro committee r P hr
  obtain ⟨l1, -, l3⟩ := hl V B k hr.tree
  exact f.claims h (base := slowLocks k) rfl (hn V) le_rfl hc l1 (hs V B k c hc) l3
    (hB V B _ r k hr (h.counting V B _ r (hn V) hr)) (ho V B).1 (ho V B).2 hr

end Consensus.Layers.Steps.FastLocks
end
