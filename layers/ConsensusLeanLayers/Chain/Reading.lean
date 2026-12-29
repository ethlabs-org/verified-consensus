module
public import ConsensusLeanLayers.Chain.Run

@[expose] public section

/-! # What the proofs of the chain need to know of results and heads

A reader of the claims does not need this file. A level may find results and heads in its own way.
The proofs use only what is here, so a new way is ready when it has a reading.

That two nodes find the same head is not part of a reading. It depends on how the parts of a level
work together (`Reading.HeadsAgree`), and only progress needs it. -/

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **Two looks count the same for the blocks `T`**: they have the same validators that voted twice,
the same votes of all others, and those of them for a block of `T` are resolved in both or in
neither. -/
def Alike (T : Set B) (S S' : Look V B) : Prop := votedTwice S.all = votedTwice S'.all ∧
  ∀ x ∉ votedTwice S.all, ∀ X, ((x, X) ∈ S.all ↔ (x, X) ∈ S'.all) ∧
    (X ∈ T → ((x, X) ∈ S.resolved ↔ (x, X) ∈ S'.resolved))

namespace Run

variable (r : Run V B) (P : Parts V B)

/-- Nobody held a lock against `C` in a slot before `s`. -/
def Uncontested (s : Nat) (C : B) : Prop := ∀ u, ∀ t < s, ∀ X ∈ P.holds r u t, OneChain C X

/-- **A voter is ready** to vote in slot `s + 1`: for every lock that somebody held up to slot `s`
and that its root allows, it had the block before the freeze, or a later one. -/
def Ready (v : V) (s : Nat) : Prop := ∀ u, ∀ t ≤ s, ∀ X ∈ P.holds r u t,
  P.root v (4 * s + 5) ≤ X → ∃ W ∈ r.has v (4 * s + 3), X ≤ W

/-- **A reading of the results and heads of a run.** Two things can set them apart from the highest
block with a majority. A node takes no head and outputs nothing below its root, which may have no
majority. And a block with a majority is sure to count only if it is `clear`. Both come from locks
of *earlier* slots, of any node. So the proofs can go slot by slot: the locks before slot `s` say
what is clear in slot `s`, and this decides the votes and locks of slot `s`.

For votes of slot `s`, what is clear is that of slot `s + 1`. -/
structure Reading where
  clear : Nat → B → Prop
  /-- `able v s C`: voter `v` of slot `s + 1` can go to `C`, although it looks only at blocks that
  it had before the freeze. -/
  able : V → Nat → B → Prop
  /-- Until a node has counted the slot before, 2 delays into slot `s`, its root is part of an
  earlier lock. -/
  fromLock : ∀ v s, P.root v (4 * s + 2) = ⊥ ∨
    ∃ u, ∃ t < s, ∃ X ∈ P.holds r u t, P.root v (4 * s + 2) ≤ X
  /-- What nobody held a lock against is clear. -/
  isClear : ∀ s C, r.Uncontested P s C → clear s C
  /-- A voter that is ready can go to a block that it had in time. -/
  isAble : ∀ s, ∀ v ∈ r.voters (s + 1), r.Ready P v s → ∀ C,
    (∃ W ∈ r.has v (4 * s + 3), C ≤ W) → able v s C
  /-- What a result extends has a majority. -/
  sound : ∀ v s R C, r.result v s = some R → C ≤ R →
    Majority P.size s (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C
  /-- There is a result for every clear block with a majority that extends the root, and it extends
  this block. -/
  complete : ∀ s, ∀ v ∈ r.awake s, ∀ C,
    Majority P.size s (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C → clear (s + 1) C →
      P.root v (4 * s + 6) ≤ C → ∃ R, r.result v s = some R ∧ C ≤ R
  /-- A result extends the root. -/
  aboveRoot : ∀ v s R, r.result v s = some R → P.root v (4 * s + 6) ≤ R
  /-- Without a result a node outputs its root. If this is genesis, it may output nothing. -/
  falls : ∀ v s, P.fallback v s = some (P.root v (4 * s + 6)) ∨
    P.fallback v s = none ∧ P.root v (4 * s + 6) = ⊥
  /-- A head extends the root, and the locks that the node has, whatever they are. -/
  aboveLocks : ∀ v s L S, ∀ H ∈ P.heads v s L S, P.root v S.time ≤ H ∧ ∀ X ∈ L, X ≤ H
  /-- The head of a proposer or a voter extends every clear block that has a majority and fits the
  locks, if the voter can go there. -/
  reaches : ∀ s v C S, v ∈ r.up s 4 ∧ S = r.look v s 4 (4 * s + 4) ∨
    v ∈ r.up s 5 ∧ S = r.view P.ballot v s ∧ able v s C →
    ∀ L, ∀ H ∈ P.heads v s L S, Majority P.size s S.resolved S.all C →
      (∀ X ∈ L, OneChain C X) → clear (s + 1) C → C ≤ H

/-- **Nothing sets results and heads apart.** Recovery needs this: there an old lock that has
expired must not matter any more. -/
structure Reading.Plain {r : Run V B} {P : Parts V B} (q : r.Reading P) : Prop where
  root : ∀ v t, P.root v t = ⊥
  clear : ∀ s C, q.clear s C
  able : ∀ v s C, q.able v s C

/-- **Heads agree** in slot `s + 1`: a proposer `p` and a voter `w` find the same head if their
votes count the same, for the blocks that neither of their roots is against, and the voter received
a proposal on the proposer's head. And the voter may vote for this proposal. This is owed only if
the votes of all voters are among them, a majority of them is behind all locks and both roots, and
every block with a majority is clear. The chain gives this in a good slot. The rest is for a level
to show: nodes may know different blocks, or have different limits. -/
def Reading.HeadsAgree {r : Run V B} {P : Parts V B} (q : r.Reading P) (s : Nat) : Prop :=
  ∀ p ∈ r.up s 4, ∀ w ∈ r.up s 5, let S := r.look p s 4 (4 * s + 4)
    let root := P.root p (4 * s + 4)
    let root' := P.root w (4 * s + 5)
    Alike {X | root ≤ X ∧ root' ≤ X} S (r.view P.ballot w s) →
      (∀ x ∈ r.voters s, (x, r.vote s x) ∈ S.resolved) →
    let Has := Majority P.size s S.resolved S.all
    Has root → Has root' → (∀ C, Has C → q.clear (s + 1) C) →
      ∀ L L' : Set B, (∀ X ∈ L, Has X) → (∀ X ∈ L', Has X) →
        ∀ H ∈ P.heads p s L S, ∀ Q ∈ r.received (s + 1) w, H ≤ Q.block →
          Q.block ∈ P.enters w s ∧ ∀ H' ∈ P.heads w s L' (r.view P.ballot w s), H = H'

/-- **All earlier locks are followed**: every lock that anybody held up to slot `s` is extended
by all votes of slot `s`. From a good start the chain gives this for every slot. Where finality
limits the chain, this is why heads agree. -/
def LocksFollowed (s : Nat) : Prop := ∀ u, ∀ t ≤ s, ∀ X ∈ P.holds r u t,
  (r.outcome P).AllVoteFor s X

end Run

end Consensus.Layers.Chain
end
