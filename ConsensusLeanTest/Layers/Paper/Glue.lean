module
public import ConsensusLeanTest.Layers.Chain.Glue
public import ConsensusLeanTest.Layers.Paper.Level
public import ConsensusLeanTest.Layers.Paper.Obligations
public import ConsensusLeanTest.Layers.Plain.Core

public section

/-! # The obligations give the claims of the paper level -/

namespace Consensus.Layers.Paper

open Chain

/-- With slow locks alone, no lock is against what was confirmed long enough before an outage.
Finality needs this. -/
theorem slowStay (h : ChainWorks) (hl : SlowLocks) (hf : SlowFair) {V B : Type} [Finite V]
    [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {b : Ballot V B} {k : Nat}
    (hc : Counts size) (hb : Balloting b) (r : Run V B) :
    let P := simple size { writes := slowLocks k } b
    r.Follows P → ∀ m e v s C, (r.outcome P).Outage k k m e → s + k + 1 ≤ m → r.Confirms P v s C →
      ∀ s', (r.outcome P).GoodFrom e s' → ∀ u, ∀ t ≤ s' + 1, ∀ X ∈ r.mayBind P u t,
        OneChain C X := by
  intro P hr
  obtain ⟨l1, -, l3⟩ := hl V B k
  obtain ⟨m1, m2⟩ := still (slowLocks (V := V) (B := B) k)
  have c := h.counting V B P r hc hr
  obtain ⟨q, _⟩ := h.reads V B P r rfl c hr
  exact (h.through le_rfl hc l1 m1 (hf V B P r k q c hr) l3 (m2 r P) hb hr).2

/-- All claims for slow locks alone, with any way of counting and of proposing. -/
theorem slowClaims (h : ChainWorks) (hl : SlowLocks) (hf : SlowFair) {V B : Type} [Finite V]
    [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {b : Ballot V B} {k : Nat}
    (hc : Counts size) (hb : Balloting b) {progress : Nat → Prop}
    (hs : ∀ s, progress s → b.Smooth s) (r : Run V B) :
    let P := simple size { writes := slowLocks k } b
    r.Follows P → (r.outcome P).Guarantees k k (progress := progress) := by
  intro P hr
  obtain ⟨l1, l2, l3⟩ := hl V B k
  obtain ⟨m1, m2⟩ := still (slowLocks (V := V) (B := B) k)
  have c := h.counting V B P r hc hr
  obtain ⟨q, _⟩ := h.reads V B P r rfl c hr
  exact h.again hc l1 m1 l2 hb hs hr
    (h.through le_rfl hc l1 m1 (hf V B P r k q c hr) l3 (m2 r P) hb hr).1

theorem coreClaims (h : ChainWorks) (hn : NumbersCount) (hl : SlowLocks) (hf : SlowFair)
    (ho : OneProposal) (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k : Nat) :
    CoreClaims V B k := slowClaims h hl hf (hn V) (ho V B).1 fun s _ => (ho V B).2 s

theorem claims (hp : Plain.SpecialCase) (ho : OneProposal) {V B : Type} [PartialOrder B]
    [OrderBot B] {k : Nat} (core : CoreClaims V B k) : Claims V B k :=
  fun r => hp.guarantees (ho V B).1 (core r.core)

/-- What a node confirms is closed downwards. -/
theorem closed {V B : Type} [PartialOrder B] [OrderBot B] {P : Plain.Parts V B}
    {r : Plain.Run V B} (hr : r.Follows P) : Closed (r.outcome P) :=
  fun _ _ _ _ ⟨⟨R, hR, hC⟩, hX⟩ hD => ⟨⟨R, hR, hD.trans hC⟩, fun L hL =>
    (hX L hL).elim (fun h => Or.inl (hD.trans h)) fun h => hr.tree _ _ _ hD h⟩

/-- **The paper level solves the generic problem**, with an available and a stable ledger, for
whatever it is asked to order. -/
theorem problem {V B Item : Type} [Finite V] [PartialOrder B] [OrderBot B] {k : Nat}
    (I : Intake V B (Plain.Run V B) Item) (h : Claims V B k) :
    Solves (fun r : Plain.Run V B => r.Follows (goldilocks V B k))
      (fun r => r.outcome (goldilocks V B k)) Plain.Run.leaders I k k :=
  solves (fun _ hr => closed hr) (fun _ _ _ _ hl => hl.1.superset rfl) h (fun _ => trivial) trivial

end Consensus.Layers.Paper
end
