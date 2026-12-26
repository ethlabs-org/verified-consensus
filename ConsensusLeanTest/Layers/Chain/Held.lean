module
public import ConsensusLeanTest.Layers.Chain.Votes
public import Mathlib.Data.Set.Image

@[expose] public section

/-! # Locks, and how a node holds them

A lock is a block that binds a node's vote. A rule says which locks a node writes after a slot.
`Locks.held` holds them, moves them and drops them, for all rules. -/

namespace Consensus.Layers.Chain

variable {V B : Type}

/-- A lock. -/
structure Lock (B : Type) where
  /-- The name of the rule that wrote it. -/
  kind : String
  block : B
  /-- The last slot in which it binds votes. -/
  last : Nat

/-- What a node wrote down about each slot up to `j`. -/
abbrev Past (V B : Type) (j : Nat) := (i : Nat) → i ≤ j → Note V B

/-- The node's results in the `k` slots up to `j` all extend `X`. -/
def Past.Rests [PartialOrder B] {j : Nat} (n : Past V B j) (k : Nat) (X : B) : Prop :=
  k ≤ j + 1 ∧ ∀ i, ∀ h : i ≤ j, j < i + k → ∃ R, (n i h).result = some R ∧ X ≤ R

/-- **A lock rule**: the locks that a node writes after slot `j`, given what it wrote down up to
then, and the locks that it holds. -/
abbrev LockRule (V B : Type) := (j : Nat) → Past V B j → (held : Set (Lock B)) → Set (Lock B)

/-- What a node did, slot by slot. -/
structure Diary (V B : Type) where
  /-- What it wrote down about the slot. -/
  notes : Nat → Note V B
  /-- The votes of slot `s` that it used when it voted in slot `s + 1`. -/
  used : Nat → Look V B
  /-- It was awake from the start of slot `s` until the vote of slot `s + 1`. -/
  settles : Nat → Prop

/-- The locks of a level. -/
structure Locks (V B : Type) where
  writes : LockRule V B
  /-- `moves v s S L`: what becomes of lock `L` when node `v` votes in slot `s + 1` with these votes
  `S` of slot `s`. By default locks stay as they are. -/
  moves : V → Nat → Look V B → Lock B → Lock B := fun _ _ _ L => L
  /-- `trims v s L`: what becomes of lock `L` when node `v` counts slot `s`. The node stores this
  only if it finds a result. -/
  trims : V → Nat → Lock B → Lock B := fun _ _ L => L

namespace Locks

variable (Λ : Locks V B)

/-- The locks `H` of node `v`, moved when it votes in slot `s + 1` with these votes of slot `s`. -/
def moved (v : V) (s : Nat) (S : Look V B) (H : Set (Lock B)) : Set (Lock B) :=
  Λ.moves v s S '' H

/-- These locks as they stop what the node outputs when it has counted slot `s`. -/
def left (v : V) (s : Nat) (S : Look V B) (H : Set (Lock B)) : Set (Lock B) :=
  Λ.trims v s '' Λ.moved v s S H

open Classical in
/-- What the vote in slot `s + 1` makes of the locks `H` of node `v`: a node that sleeps through it
leaves its locks where they are. -/
noncomputable def next (v : V) (D : Diary V B) (s : Nat) (H : Set (Lock B)) : Set (Lock B) :=
  if D.settles s then Λ.moved v s (D.used s) H else H

open Classical in
/-- What becomes of the locks `H` of node `v` when it counts slot `s`: if it has a result, they are
trimmed. A node that did not count has no result. -/
noncomputable def stored (v : V) (D : Diary V B) (s : Nat) (H : Set (Lock B)) : Set (Lock B) :=
  if (D.notes s).result = none then H else Λ.trims v s '' H

/-- **The locks that node `v` holds** just before it votes in slot `s + 1`. With this vote it moves
them, for good. When it counts slot `s` it writes new locks, which rules do only if there is a
result, and trims all of them. Then it drops those that bind no vote after slot `s + 1`. `D` is what
it did in each slot. -/
noncomputable def held (v : V) (D : Diary V B) : Nat → Set (Lock B)
  | 0 => ∅
  | s + 1 =>
    let H := Λ.next v D s (held v D s)
    {L ∈ Λ.stored v D s (H ∪ Λ.writes s (fun i _ => D.notes i) (Λ.trims v s '' H)) | s + 2 ≤ L.last}

end Locks

end Consensus.Layers.Chain
end
