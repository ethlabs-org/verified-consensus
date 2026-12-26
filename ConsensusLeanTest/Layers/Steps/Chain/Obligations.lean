module
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts

@[expose] public section

/-! # Still to be proved, once for all levels with this chain -/

namespace Consensus.Layers.Steps.Chain

/-- Sizes that add up give the four facts. -/
def CountingWorks : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B), Counts P.size → r.Follows P → r.Counted P

/-- Counting by majority meets the contract for results and heads. -/
def MajorityChooses : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (locks : (Nat → Note V B) → Nat → Set B) (b : Ballot V B)
    (r : Run V B), r.Counted (simple size locks b) → r.Chooses (simple size locks b) ∧
      r.Exact (simple size locks b) ∧
        ∀ s, r.Good size s → r.HeadsAgree (simple size locks b) s

/-- There is always a head. -/
def HeadsExist : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (locks : (Nat → Note V B) → Nat → Set B) (b : Ballot V B)
    (r : Run V B) (life : Nat), Counts size → r.Counted (simple size locks b) →
      Locking locks life → r.HasHeads (simple size locks b)

/-- **From a good start** the chain is safe and live. -/
def StartWorks : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (life : Nat), r.Counted P → r.Chooses P → r.Resting P → Balloting P.ballot →
    r.Follows P → (r.outcome P).Safe life 0 ∧ r.LiveIfSmooth P life 0

/-- **After a disturbance** it is safe and live again, once old locks have expired. -/
def RecoveryWorks : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (life : Nat), r.Counted P → r.Chooses P → r.Exact P → r.Resting P →
    (∀ v, Rooted (P.locks v) life) → Balloting P.ballot → r.Follows P →
      ∀ g, (r.outcome P).Safe life g ∧ r.LiveIfSmooth P life g

/-- **Through an outage** the output survives, if after `k` results in a row a lock binds for `life`
slots. -/
def OutageWorks : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (k life : Nat), r.Counted P → r.Chooses P → r.Resting P → r.Armed P k life →
    r.Backed P P.locks k life → Balloting P.ballot → r.Follows P → (r.outcome P).Survives k life

end Consensus.Layers.Steps.Chain
end
