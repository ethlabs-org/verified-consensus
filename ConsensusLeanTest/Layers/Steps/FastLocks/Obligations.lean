module
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts
public import ConsensusLeanTest.Layers.Steps.FastLocks.Rule
public import ConsensusLeanTest.Layers.Steps.Paper.SlowLocks

@[expose] public section

/-! # Still to be proved for fast locks

The first two are about fast locks on top of any other locks and with any way of counting. They ask
one thing more of the other locks than the contracts of the chain. -/

namespace Consensus.Layers.Steps.FastLocks

open Chain

/-- What fast locks need of the locks below them: a lock that binds in slot `s` was held already in
slot `j + 1`, or the result of `j` extends it, for the slots `j` whose fast locks bind in `s`. So a
fast lock written after `j` was checked against it, or rests on the same result. -/
abbrev Steady {V B : Type} [PartialOrder B] (base : (Nat → Note V B) → Nat → Set B) (c : Nat) :
    Prop :=
  ∀ n s, ∀ X ∈ base n s, ∀ j R, j + 2 ≤ s → s ≤ j + c → (n j).result = some R →
    X ∈ base n (j + 1) ∨ X ≤ R

/-- With fast locks, all locks held at one time are still on one chain, and rest on a result. -/
def FastLocking : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (committee : Nat → Set V) (c hold : Nat) (base : (Nat → Note V B) → Nat → Set B), Tree B →
    c ≤ hold → Locking base hold → Steady base c → Locking (withFast size committee c base) hold

/-- **Fast locks in an outage**: half of the committee is more than the others, so one of the voters
supported the block. -/
def FastBacked : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (committee : Nat → Set V) (c k hold life : Nat)
  (base : (Nat → Note V B) → Nat → Set B), Counts P.size → r.Follows P → c ≤ hold →
    (∀ s, 2 * P.size s (r.others s) < P.size s (committee s)) → r.Backed P base k hold life →
      r.Backed P (withFast P.size committee c base) k hold life

/-- Slow locks are steady. -/
def SlowSteady : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat), c ≤ k →
  Steady (slowLocks (V := V) (B := B) k) c

end Consensus.Layers.Steps.FastLocks
end
