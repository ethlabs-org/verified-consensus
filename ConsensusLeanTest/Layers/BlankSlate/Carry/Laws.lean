module
public import ConsensusLeanTest.Layers.BlankSlate.Carry.System

@[expose] public section

/-! # The laws of the carrying family

What has to hold of a protocol for the claims of `System` to follow. Five small groups, one for
each argument, so that a change of a protocol touches the groups of the parts it changes:

* `StepLaws`: counting and voting in one good slot;
* `LockLaws`: every lock rests on a recent result of its holder;
* `RecoveryLaws`: a lock written in good slots is voted for ever after (not true of every lock);
* `OutageLaws`: locks are obeyed, written when due, and written only on what was voted for;
* `LeadLaws`: the block of an honest proposer is voted for.

`Glue` proves the claims from them, once for all members. -/

namespace Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B]

/-- **One good slot.** -/
structure StepLaws (S : Sys V B) : Prop where
  /-- Two blocks below one block are on one chain. -/
  tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b
  /-- Who votes in a slot was awake in the one before. -/
  joined : ∀ s, S.voters (s + 1) ⊆ S.awake s
  /-- Only awake nodes have a result. -/
  resultAwake : ∀ v s R, S.result v s = some R → v ∈ S.awake s
  /-- What all voters of a good slot vote for, every awake node finds. -/
  found : ∀ s C, S.good s → S.AllVoteFor s C → ∀ v ∈ S.awake s, ∃ R, S.result v s = some R ∧ C ≤ R
  /-- Two results of a good slot are on one chain. -/
  agree : ∀ s v w R R', S.good s → S.result v s = some R → S.result w s = some R' → OneChain R R'
  /-- A voter votes for what some node found in the good slot before, unless one of its locks is
  against it. -/
  carried : ∀ s v u R C, S.good s → v ∈ S.voters (s + 1) → S.result u s = some R → C ≤ R →
    (∀ X, S.bound v (s + 1) X → OneChain C X) → C ≤ S.vote (s + 1) v

/-- **Locks rest on results.** A lock held in slot `s` was written after a slot `j` at most `life`
slots ago, below the holder's result of slot `j`. It binds from slot `j + 2`. -/
structure LockLaws (life : Nat) (S : Sys V B) : Prop where
  held : ∀ v s X, S.bound v s X → ∃ j, j + 2 ≤ s ∧ s ≤ j + life ∧ S.wrote v j X ∧
    ∃ R, S.result v j = some R ∧ X ≤ R

/-- **Locks that last.** A lock written after `span` good slots is voted for by all, in every later
slot of a good stretch. Needed only to recover after a bad start. -/
structure RecoveryLaws (span : Nat) (S : Sys V B) : Prop where
  lasting : ∀ g j s u X, (∀ i, g ≤ i → i < s → S.good i) → g + span ≤ j + 1 → j < s →
    S.wrote u j X → S.AllVoteFor s X

/-- **Locks through an outage.** -/
structure OutageLaws (span hold : Nat) (S : Sys V B) : Prop where
  /-- A voter votes for an extension of each lock it holds. -/
  obeyed : ∀ s v X, v ∈ S.voters s → S.bound v s X → X ≤ S.vote s v
  /-- After `span` results in a row that extend `C`, the node is locked on `C` in each of the slots
  `m + 2` to `m + hold`, as long as all voters have voted for `C` since. -/
  kept : ∀ v m C, (∀ i, m < i + span → i ≤ m → ∃ R, S.result v i = some R ∧ C ≤ R) →
    span ≤ m + 1 → ∀ s, m + 2 ≤ s → s ≤ m + hold → (∀ t, m < t → t < s → S.AllVoteFor t C) →
      S.bound v s C
  /-- A lock written while all votes extend `C` is on one chain with `C`, also in the outage. -/
  written : ∀ m e s C, S.Outage span hold m e → s + 1 ≤ m → ∀ j,
    (∀ i, s < i → i ≤ max j (s + 1) → S.AllVoteFor i C) → ∀ u X, S.wrote u j X → OneChain C X

/-- **An honest proposer is followed**, if every lock held in its slot was voted for by all in the
slot before. -/
structure LeadLaws (S : Sys V B) : Prop where
  followed : ∀ s b, S.good s → S.led (s + 1) b →
    (∀ w X, S.bound w (s + 1) X → S.AllVoteFor s X) → S.AllVoteFor (s + 1) b

end Consensus.Slate.Carry

end
