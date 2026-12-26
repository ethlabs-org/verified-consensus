module
public import ConsensusLeanTest.Layers.FastLocks.Level
public import ConsensusLeanTest.Layers.FastLocks.Obligations
public import ConsensusLeanTest.Layers.Paper.Glue

public section

/-! # The obligations give the claims with fast locks -/

namespace Consensus.Layers.FastLocks

open Chain Paper

/-- What is still to be proved about fast locks beside any others. -/
structure FastWorks : Prop where
  sound : FastSound
  fair : FastFair

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B]

/-- **Slow and fast locks, with any way of counting, proposing and moving locks**, and any expiry of
fast locks within `k` slots. All levels with fast locks get their claims from here. -/
theorem FastWorks.claims (f : FastWorks) (h : ChainWorks) (hl : SlowLocks) (hf : SlowFair)
    {size : Nat → Set V → Nat} {b : Ballot V B} {committee : Nat → Set V}
    {last : Nat → Set (Lock B) → Nat} {k : Nat} {moves : V → Nat → Look V B → Lock B → Lock B}
    (hc : Counts size) (hlast : ∀ j H, last j H ≤ j + k) (hb : Balloting b)
    (hs : ∀ s, b.Smooth s) (r : Run V B) :
    let Λ : Locks V B := 
      { writes := (slowLocks k).and (fastLocks size committee last), moves := moves }
    let P := simple size Λ b
    let few := ∀ s, 2 * size s (r.others s) < size s (committee s)
    Λ.Lowers → (few → r.Follows P → Λ.Keeps r P) → r.Follows P →
      (r.outcome P).Guarantees k k (recovers := False) (outages := few) := by
  intro Λ P few hm hk hr
  obtain ⟨l1, -, l3⟩ := hl V B k
  have s := h.both V B _ _ k l1 (f.sound V B size committee last k hlast)
  have c := h.counting V B P r hc hr
  obtain ⟨q, _⟩ := h.reads V B P r rfl c hr
  exact h.fromStart hc s hm hb hs hr fun ho => (h.through le_rfl hc s hm
    ((hf V B P r k q c hr).and (f.fair V B P r committee last k hc hr ho)) (l3.and _) (hk ho hr)
      hb hr).1

theorem claims (hp : Plain.SpecialCase) (f : FastWorks) (h : ChainWorks) (hn : NumbersCount)
    (hl : SlowLocks) (hf : SlowFair) (ho : OneProposal) {k c : Nat} (hc : c ≤ k) : Claims V B k c :=
  fun _ r => hp.guarantees (ho V B).1 (f.claims h hl hf (hn V)
    (fun _ _ => Nat.add_le_add_left hc _) (ho V B).1 (ho V B).2 r.core
      (still _).1 fun _ _ => (still _).2 r.core _)

end Consensus.Layers.FastLocks
end
