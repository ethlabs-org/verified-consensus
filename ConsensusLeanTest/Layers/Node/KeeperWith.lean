module
public import ConsensusLeanTest.Layers.Chain.Combine
public import ConsensusLeanTest.Layers.Framed.Rule
public import ConsensusLeanTest.Layers.GiveUp.Rule
public import ConsensusLeanTest.Layers.Node.Locks

@[expose] public section

/-! # A lock keeper that is given data

A node may know something that says where its locks can be. The keeper gets it as data `D` each time
that it acts, and does not know where it comes from. Here `D` are limits: a lowest block, and the
blocks where a head may stop. -/

namespace Consensus.Layers.Node

open Chain Framed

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
  move : State → D → (s : Nat) → Look V B → State
  /-- After the count of slot `j`. Locks move only if there is a result. -/
  write : State → D → (j : Nat) → Note V B → State
  /-- What a restart leaves. -/
  restart : State → State

variable {V B : Type} [PartialOrder B] [OrderBot B]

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
      x.2 = l.pull L (givingUp size committee s S L)} }
  write st l j n :=
    let trim : Nat × Lock B → Nat × Lock B := fun x => (x.1, l.pull x.2 x.2)
    let old := {x ∈ st.locks | j < x.2.last}
    let all := old ∪ {x | x.1 = j ∧
      x.2 ∈ writes j (st.past j n) {L | ∃ i < j, (i, L) ∈ trim '' old}}
    { results := fun i => if i = j then n.result else if j < i + k then st.results i else none
      locks := if n.result = none then all else trim '' all }
  restart st := { st with results := fun _ => none }

end Consensus.Layers.Node
end
