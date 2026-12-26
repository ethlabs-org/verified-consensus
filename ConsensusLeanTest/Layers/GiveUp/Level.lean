module
public import ConsensusLeanTest.Layers.Chain.Combine
public import ConsensusLeanTest.Layers.Chain.Run
public import ConsensusLeanTest.Layers.FastLocks.Rule
public import ConsensusLeanTest.Layers.GiveUp.Rule
public import ConsensusLeanTest.Layers.Paper.OneProposal
public import ConsensusLeanTest.Layers.Paper.SlowLocks
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # The paper level with fast locks that a node can give up -/

namespace Consensus.Layers.GiveUp

open Chain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol**: as `FastLocks.goldilocks`, but a lock moves back when half of a committee
opposes it. -/
noncomputable def goldilocks (k c : Nat) (committee : Nat → Set V) : Parts V B :=
  let count := fun (_ : Nat) (A : Set V) => A.ncard
  let locks := (slowLocks k).and (fastLocks count committee fun j _ => j + c)
  simple count { writes := locks, moves := fun _ => givingUp count committee } oneProposal

/-- The same without giving up. This is `FastLocks.goldilocks`, in the core. -/
noncomputable def withoutGiving (k c : Nat) (committee : Nat → Set V) : Parts V B :=
  let count := fun (_ : Nat) (A : Set V) => A.ncard
  let locks := (slowLocks k).and (fastLocks count committee fun j _ => j + c)
  simple count { writes := locks } oneProposal

/-- **What is claimed**: the same as with fast locks that stay. -/
def Claims (k c : Nat) : Prop := ∀ (committee : Nat → Set V) (r : Run V B),
  let P := goldilocks V B k c committee
  r.Follows P → (r.outcome P).Guarantees k k (recovers := False)
    (outages := ∀ s, 2 * P.size s (r.others s) < P.size s (committee s))

/-! ## Recovery -/

/-- **Nodes need not recover faster than without the rule.** For every `k` there is one run of both
protocols in which all slots after slot `k` are good and the others are always fewer than half of
the committee, and still two voters of slot `2 * k` vote for conflicting blocks. That is the last
slot that a slow lock from before slot `k + 1` can bind in both protocols. -/
def NotFaster : Prop := ∀ k c, 2 ≤ k → ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B)
  (_ : OrderBot B) (committee : Nat → Set V) (r : Run V B),
    r.Follows (goldilocks V B k c committee) ∧ r.Follows (withoutGiving V B k c committee) ∧
      (∀ s > k, r.Good (goldilocks V B k c committee).toCount s) ∧
      (∀ s, 2 * (r.others s).ncard < (committee s).ncard) ∧
      ∃ v ∈ r.voters (2 * k), ∃ w ∈ r.voters (2 * k),
        ¬ OneChain (r.vote (2 * k) v) (r.vote (2 * k) w)

/-- **They do if everybody takes a side.** If all members of the committee are heard, and nobody
votes for a common ancestor of `C` and `D`, then `C` and `D` cannot both be tolerated unless they
are on one chain. All votes must be resolved. So of two camps with conflicting locks, one gives up
at the first good slot. A member that is silent or votes for a common ancestor can keep both alive,
as in `NotFaster`. -/
def FasterIfAllTakeSides : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] (committee : Set V)
  (S : Look V B) (C D : B), Tree B → S.resolved = S.all → committee ⊆ heard S.all →
    (∀ v X, (v, X) ∈ S.all → ¬ (X ≤ C ∧ X ≤ D)) →
      Tolerated (fun _ A => A.ncard) (fun _ => committee) 0 S C →
        Tolerated (fun _ A => A.ncard) (fun _ => committee) 0 S D → OneChain C D

end Consensus.Layers.GiveUp
end
