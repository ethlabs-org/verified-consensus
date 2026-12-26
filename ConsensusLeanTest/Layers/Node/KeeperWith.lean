module
public import ConsensusLeanTest.Layers.Chain.Combine
public import ConsensusLeanTest.Layers.Framed.Rule
public import ConsensusLeanTest.Layers.Node.Locks

@[expose] public section

/-! # A lock keeper that is given data

A node may know something that says where its locks can be. The keeper gets it as data `D` each time
that it acts, and does not know where it comes from. Here `D` are limits: a lowest block, and the
blocks where a head may stop. -/

namespace Consensus.Layers.Node

open Chain Framed

/-- **Votes as a node uses them.** A vote for a block that the node does not have shows who voted,
and who voted twice, but it supports nothing. -/
structure Ballots (V B : Type) where
  /-- All votes. -/
  all : Votes V B
  /-- Those whose block the node has. -/
  backed : Votes V B

/-- **A lock keeper that is given data.** It moves its locks when the node votes, and writes new
ones when the node counts. -/
structure KeeperWith (D V B : Type) where
  State : Type
  init : State
  /-- The blocks of the locks that bind the vote in slot `s + 1`, where they are now. -/
  binds : State → (s : Nat) → Set B
  /-- All locks that are not expired in slot `s`, also those that bind no vote yet. -/
  holds : State → (s : Nat) → Set (Lock B)
  /-- Before the vote in slot `s + 1`, with these votes of slot `s`. -/
  move : State → D → (s : Nat) → Ballots V B → State
  /-- After the count of slot `j`. -/
  write : State → D → (j : Nat) → Note V B → State
  /-- What a restart leaves. -/
  restart : State → State

variable {V B : Type} [PartialOrder B] [OrderBot B]

open Classical in
/-- **A lock inside limits**: `L'` is where lock `L` would be without them. It goes to the highest
block up to there that may be crossed, or to the root if there is none. A lock that the root has
passed gets another name. -/
noncomputable def inLimits (l : Limits B) (L L' : Lock B) : Lock B where
  kind := if l.root ≤ L.block then L'.kind else "passed"
  block := highestUpTo (fun C => C ∈ l.cross ∧ C ≤ L'.block ∨ C ≤ l.root) L.block
  last := L'.last

/-- Less than half of the committee opposes `C`: with a vote against it whose block the node has, or
by voting twice. -/
def ToleratedBy (size : Nat → Set V → Nat) (committee : Nat → Set V) (s : Nat) (S : Ballots V B)
    (C : B) : Prop :=
  2 * size s (({v | ∃ X, (v, X) ∈ S.backed ∧ ¬ OneChain X C} ∪ votedTwice S.all) ∩ committee s) <
    size s (committee s)

/-- **The keeper of locks that can be given up, inside limits.** The rule `writes` sees results of
the last `k` slots. -/
noncomputable def keeperIn (k : Nat) (writes : LockRule V B) (size : Nat → Set V → Nat)
    (committee : Nat → Set V) : KeeperWith (Limits B) V B where
  State := LockState B
  init := ⟨fun _ => none, ∅⟩
  binds st s := Lock.block '' st.before s
  holds st s := {L | ∃ i, (i, L) ∈ st.locks ∧ s ≤ L.last}
  move st l s S := { st with
    locks := {x | ∃ L, (x.1, L) ∈ st.locks ∧ s < L.last ∧
      x.2 = inLimits l L (L.backTo (ToleratedBy size committee s S))} }
  write st l j n :=
    let kept := {x : Nat × Lock B | ∃ L, (x.1, L) ∈ st.locks ∧ j < L.last ∧ x.2 = inLimits l L L}
    { results := fun i => if i = j then n.result else if j < i + k then st.results i else none
      locks := kept ∪ {x | x.1 = j ∧ x.2 ∈ writes j (st.past j n) {L | ∃ i < j, (i, L) ∈ kept}} }
  restart st := { st with results := fun _ => none }

end Consensus.Layers.Node
end
