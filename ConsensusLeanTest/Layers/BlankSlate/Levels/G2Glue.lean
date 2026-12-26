module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G2Paper
public import ConsensusLeanTest.Layers.BlankSlate.Levels.S2Glue

public section

/-! # G2: linked to S2, and through it to the paper level

No obligation of its own. An execution of this level is one of `S2` by its first rule. The two
rules of the paper level about what nodes see follow from the rules about the network, so they hold
here without being assumed. The link to the paper level is the link of `S2` after this one. -/

namespace Consensus.Slate.G2

open Consensus.Slate.Voting

variable {V B : Type} [PartialOrder B] [OrderBot B] {c : Counting V B} {p : Proposing V B}
  {span life k : Nat} {e : Exec V B}

omit [PartialOrder B] [OrderBot B] in
/-- More delays, more votes. -/
theorem within_mono (l : List (Held V B)) {d d' : Nat} (h : d ≤ d') : within l d ⊆ within l d' :=
  fun _ ⟨x, hx, hd, he⟩ => ⟨x, hx, hd.trans h, he⟩

/-- **A node forgets no vote**: a theorem at this level, a rule at the paper level. -/
theorem seen_keeps (he : e.Valid c p span life) (v : V) (s : Nat) {d d' : Nat} (h : d ≤ d') :
    e.below.run.seen v s d ⊆ e.below.run.seen v s d' := by
  rw [he.sees, he.sees]
  exact within_mono _ h

/-- **Only members are seen to vote, and a voter is seen with its vote**: a theorem at this level,
a rule at the paper level. -/
theorem seen_genuine (he : e.Valid c p span life) (v : V) (s d : Nat) (x : V) (X : B)
    (h : (x, X) ∈ e.below.run.seen v s d) :
    (x ∈ e.below.run.voters s ∨ x ∈ e.below.run.others s) ∧
      (x ∈ e.below.run.voters s → X = e.below.run.vote s x) := by
  rw [he.sees] at h
  obtain ⟨y, hy, -, hxy⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
  exact he.genuine v s y.voter y.block y.delay ((he.holds s v y).1 hy).1

/-- **The link to the paper level is a theorem**, given the link of `S2`. -/
theorem follows_paper {K : LockKind V B} (hl : S2.Linked V B K span life) (hd : c.Downward)
    (he : e.Valid c p span life) : e.below.run.Follows c [K] p := hl c p hd e.below he.below

theorem safe (h : S2.Safe V B k) : Safe V B k := fun e he => h e.below he.below

theorem live (h : S2.Live V B k) : Live V B k := fun e he => h e.below he.below

theorem survives (h : S2.Survives V B k) : Survives V B k := fun e he => h e.below he.below

end Consensus.Slate.G2

end
