module
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts

@[expose] public section

/-! # Still to be proved, once for all levels with this chain -/

namespace Consensus.Layers.Steps.Chain

/-- Sizes that add up give the four facts. -/
def CountingWorks : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B), Counts P.size → r.Follows P → r.Counted P

/-- There is always a head. -/
def HeadsExist : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (life : Nat), Counts P.size → r.Counted P → Locking P.locks life → r.Follows P →
    r.HasHeads P

/-- **From a good start** the chain is safe and live. -/
def StartWorks : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (life : Nat), r.Counted P → Locking P.locks life → Balloting P.ballot →
    r.Follows P →
      (r.outcome P).Safe life 0 ∧ r.LiveIfSmooth P life 0

/-- **After a disturbance** it is safe and live again, once old locks have expired. -/
def RecoveryWorks : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (life : Nat), r.Counted P → Locking P.locks life → Rooted P.locks life →
    Balloting P.ballot → r.Follows P →
      ∀ g, (r.outcome P).Safe life g ∧ r.LiveIfSmooth P life g

/-- **Through an outage** the output survives, if after `k` results in a row a lock binds for `life`
slots, and no lock binds for more than `hold ≤ k` slots. -/
def OutageWorks : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (k hold life : Nat), hold ≤ k → r.Counted P → Locking P.locks hold →
    Arms P.locks k life → r.Backed P P.locks k hold life → Balloting P.ballot → r.Follows P →
      (r.outcome P).Survives k life

end Consensus.Layers.Steps.Chain
end
