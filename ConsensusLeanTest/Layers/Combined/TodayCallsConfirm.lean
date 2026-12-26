module
public import ConsensusLeanTest.Layers.Combined.TodayCalls

public section

/-! # What confirming early changes at a node

It changes only locks, and nothing at all at a level that has no rule for it. -/

namespace Consensus.Layers.TodayCalls

open Chain Node State

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B}

omit [OrderBot B] in
/-- **Confirming early changes only locks.** -/
theorem confirm_eq (n : State P) (t : Nat) : ∃ l, n.confirm t = { n with locks := l } := by
  classical
  unfold State.confirm
  split
  · exact ⟨_, rfl⟩
  · split
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

/-- Today's Goldilocks without optimistic confirmation has no rule for it. -/
instance {k c : Nat} {committee : Nat → Set V} {x : Text V B} :
    Fact ((goldilocks k c committee x).early = none) := ⟨rfl⟩

variable [off : Fact (P.early = none)]

omit [OrderBot B] in
/-- **Without a rule for it nothing changes.** -/
theorem confirm_off (n : State P) (t : Nat) : n.confirm t = n := by
  unfold State.confirm
  rw [off.out]

omit [OrderBot B] in
open Classical in
/-- Then a node only looks for an early vote. -/
theorem tryEarly_off (n : State P) (t : Nat) : n.tryEarly t =
    if t % 4 = 1 ∧ n.Joined t ∧ n.voted ≠ t / 4 - 1 + 1 ∧
      ∃ Q ∈ n.open' (t / 4 - 1), ∃ H, (n.settle (t / 4 - 1)).IsVoteHead (t / 4 - 1) H ∧
        (Q.parent = H ∨ Q.block = H) then n.settle (t / 4 - 1) else n := by
  unfold State.tryEarly
  rw [confirm_off]

end Consensus.Layers.TodayCalls
end
