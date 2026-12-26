module
public import ConsensusLeanTest.Layers.Combined.TodayCalls
public import ConsensusLeanTest.Layers.Optimistic.Rule

@[expose] public section

/-! # Optimistic confirmation, as nodes run it

What `Combined/TodayCalls` leaves open: the rule by which a node confirms a block early
(`Parts.early`), and how it then keeps its locks. All else about a node stays as it is there.

A node has one set of locks, each with the slot in which it was written. An optimistic lock differs
from others only in that its slot is not over. So from the vote on, a lock of slot `s` or `s + 1`
can bind the vote of slot `s + 1`. -/

namespace Consensus.Layers.Optimistic

open Chain Framed Node

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-! ## The check -/

/-- **The deepest block** of a set: it has the most blocks below it. Two rival blocks can both have
three quarters if many voted twice. If they are equally deep, the lower rank wins, which today is
the smaller root. -/
def Deepest (rank : B → Nat) (S : Set B) (C : B) : Prop :=
  C ∈ S ∧ ∀ D ∈ S, D ≠ C → {A | A ≤ D}.ncard < {A | A ≤ C}.ncard ∨
    {A | A ≤ D}.ncard = {A | A ≤ C}.ncard ∧ rank C < rank D

/-- The locks that are live in slot `s`, each with its own slot, where the limits move them now. -/
noncomputable def live (st : LockState B) (l : Limits B) (s : Nat) : Set (Nat × Lock B) :=
  {x | ∃ L, (x.1, L) ∈ st.locks ∧ s ≤ L.last ∧ x.2 = l.pull L L}

section
variable (last : Nat → Set (Lock B) → Nat) (size : Nat → Set V → Nat) (committee : Nat → Set V)
  (rank : B → Nat)

/-- **What a node may confirm early** in slot `s`, with the votes `S` of this slot: three quarters
of the committee back it, it extends the root, and no live lock is against it. Today only the
highest live lock is asked, but all live locks lie on one chain. The block may be genesis, and it
need not be one that the limits let a head cross. In a slot without a committee the test would pass
for blocks that nobody voted for. -/
def may (st : LockState B) (l : Limits B) (s : Nat) (S : Look V B) : Set B :=
  {C | l.root ≤ C ∧ ThreeQuarters size committee s S C ∧
    ∀ x ∈ live st l s, OneChain C x.2.block}

open Classical in
/-- The block that a node confirms early now, if any: the deepest one that it may. -/
noncomputable def pick (st : LockState B) (l : Limits B) (s : Nat) (S : Look V B) : Option B :=
  if h : ∃ C, Deepest rank (may size committee st l s S) C then some h.choose else none

open Classical in
/-- **The check**, after each message: the node writes a fast lock on the block that it confirms,
and stores all its live locks where the limits move them. If there is no such block, it does
nothing.

It makes no difference if the block is locked already. Then the node writes the same lock again,
unless a fast lock of an earlier slot has gone since, and the new one can expire earlier. It keeps
both. A lock on genesis stops nothing, but the next fast lock can bind longer because of it. -/
noncomputable def check (st : LockState B) (l : Limits B) (s : Nat) (S : Look V B) :
    LockState B :=
  match pick size committee rank st l s S with
  | none => st
  | some C =>
    let old := live st l s
    let new : Lock B := ⟨"fast", C, last s {L | ∃ i < s, (i, L) ∈ old}⟩
    { st with locks := old ∪ {(s, l.pull new new)} }

/-! ## The locks -/

/-- **The keeper that knows optimistic locks.** It differs from `keeperIn` in three ways.
* All live locks bind.
* With its vote in slot `s + 1` a node gives up only locks of slots before `s`.
* What it writes after a count goes back to where no lock is against it, and never onto genesis, as
today. Only the check can lock genesis. -/
noncomputable def keeper (k : Nat) (writes : LockRule V B) : KeeperWith (Limits B) V B where
  State := LockState B
  init := ⟨fun _ => none, ∅⟩
  binds st s := {X | ∃ i L, (i, L) ∈ st.locks ∧ s < L.last ∧ L.block = X}
  holds st s := {L | ∃ i, (i, L) ∈ st.locks ∧ s ≤ L.last}
  move st l s S := { st with
    locks := {x | ∃ L, (x.1, L) ∈ st.locks ∧ s < L.last ∧
      x.2 = l.pull L (if x.1 < s then givingUp size committee s S L else L)} }
  write st l j n :=
    let old := live st l (j + 1)
    let fits := fun X => ∀ x ∈ old, OneChain X x.2.block
    let new := {L ∈ Lock.backTo fits '' writes j (st.past j n) {L | ∃ i < j, (i, L) ∈ old} |
      L.block ≠ ⊥}
    { results := fun i => if i = j then n.result else if j < i + k then st.results i else none
      locks := if n.result = none then st.locks else
        old ∪ {x | x.1 = j ∧ ∃ L ∈ new, x.2 = l.pull L L} }
  restart st := { st with results := fun _ => none }

end

/-! ## The level -/

/-- **The protocol of a node**, as `TodayCalls.goldilocks`, with optimistic confirmation on. -/
noncomputable def nodes (k c : Nat) (committee : Nat → Set V) (x : TodayCalls.Text V B) :
    TodayCalls.Parts V B :=
  let size := fun (_ : Nat) (A : Set V) => A.ncard
  { text := x
    keeper := keeper size committee k (Today.locks size committee k c).writes
    early := some (check (addsUp k c) size committee x.rank) }

/-- **The protocol of a node with the switch.** For either value it is by definition one of the two,
`nodes` or `TodayCalls.goldilocks`. Both keep their locks in the same form (`Node.LockState`), so it
is written out part by part. -/
noncomputable abbrev nodesIf (on : Bool) (k c : Nat) (committee : Nat → Set V)
    (x : TodayCalls.Text V B) : TodayCalls.Parts V B :=
  let size := fun (_ : Nat) (A : Set V) => A.ncard
  let writes := (Today.locks size committee k c).writes
  { text := x
    keeper :=
      { State := LockState B
        init := ⟨fun _ => none, ∅⟩
        binds := match on with
          | true => (keeper size committee k writes).binds
          | false => (keeperIn k writes size committee).binds
        holds := fun st s => {L | ∃ i, (i, L) ∈ st.locks ∧ s ≤ L.last}
        move := match on with
          | true => (keeper size committee k writes).move
          | false => (keeperIn k writes size committee).move
        write := match on with
          | true => (keeper size committee k writes).write
          | false => (keeperIn k writes size committee).write
        restart := fun st => { st with results := fun _ => none } }
    early := match on with
      | true => some (check (addsUp k c) size committee x.rank)
      | false => none }

theorem nodesIf_on : @nodesIf V B _ _ true = nodes := rfl
theorem nodesIf_off : @nodesIf V B _ _ false = TodayCalls.goldilocks := rfl

end Consensus.Layers.Optimistic
end
