module
public import ConsensusLeanTest.Layers.Combined.TodayLocks
public import ConsensusLeanTest.Layers.FastLocks.Glue
public import ConsensusLeanTest.Layers.GiveUp.Obligations

public section

/-! # The laws of today's locks

They follow from those of slow locks, of fast locks and of giving up. Every theorem that takes any
locks can be used with them, for example `Framed.LimitsWork.claims`. -/

namespace Consensus.Layers.Today

open Chain Paper FastLocks GiveUp

/-- **What the chain needs of today's locks**: they are sound and move down only. And if in every
slot the others are fewer than half of the committee, they last through an outage. -/
theorem locks_laws (h : ChainWorks) (f : FastWorks) (ha : AddsUpWithin) (hl : SlowLocks)
    (hF : SlowFair) (hg : GivingUpLowers) (hk : GivingUpKeeps) {V B : Type} [Finite V]
    [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat) (committee : Nat → Set V) (k c : Nat)
    (hc : Counts size) :
    let Λ : Locks V B := locks size committee k c
    Λ.writes.Sound k ∧ Λ.Lowers ∧ Λ.writes.Covers k k ∧ ∀ (P : Parts V B) (r : Run V B),
      P.size = size → r.Follows P → (∀ s, 2 * size s (r.others s) < size s (committee s)) →
        r.Reading P → Λ.writes.Fair r P k ∧ Λ.Keeps r P := by
  obtain ⟨l1, -, l3⟩ := hl V B k
  refine ⟨h.both V B _ _ k l1 (f.sound V B size committee _ k (ha B k c)), hg V B _ _ _, l3.and _,
    ?_⟩
  rintro P r rfl hr few q
  exact ⟨(hF V B P r k q (h.counting V B P r hc hr) hr).and
    (f.fair V B P r committee _ k hc hr few),
    hk V B P r _ committee hc hr few⟩

end Consensus.Layers.Today
end
