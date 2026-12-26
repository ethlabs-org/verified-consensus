module
public import ConsensusLeanTest.Layers.Chain.Run

@[expose] public section

/-! # What a node shows to its users

`Confirms` says what a node finds when it counts a slot. Users can ask at any time. A node then
shows the common part of two blocks: of its *record*, the block that it stored when it last
confirmed something new, and of its *head*, for which it would vote now. If the record is not in its
tree any more, its root takes the place of the record.

At time `t` the head comes from the votes of slot `slotAt t`. The last slot that the node has
counted then is the one before. So what is shown right after the count of slot `s` depends on the
votes of slot `s + 1`, which have just arrived. **If those votes are missing, a node can show less
than it confirmed**, and it can take a block back. This is why the claims below ask that slot
`slotAt t` is good, and not only the slots that were counted. -/

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B]

/-- The slot whose votes give the head at time `t`: from 2 delays after its start until its count,
which is 2 delays into the next slot. -/
def slotAt (t : Nat) : Nat := (t - 2) / 4

/-! ## The definition -/

/-- What the output of the nodes is made of. Times are in delays from the start of slot 0. -/
structure Display (V B : Type) where
  /-- `record v s`: the stored block of `v` when it has counted the slots before `s`. -/
  record : V → Nat → B
  head : V → (time : Nat) → B
  root : V → (time : Nat) → B
  /-- The blocks that the node has. Those that extend its root are its tree. -/
  has : V → (time : Nat) → Set B
  /-- Who is asked: nodes that are awake, and were so when they counted the slot before. -/
  reads : V → (time : Nat) → Prop

/-- A block is in the tree of a node with these blocks and this root. -/
def InTree (has : Set B) (root E : B) : Prop := E ∈ has ∧ root ≤ E

open Classical in
/-- The record `E`, or the root if the record is not in the tree. -/
noncomputable def orRoot (has : Set B) (root E : B) : B := if InTree has root E then E else root

namespace Display

variable (d : Display V B)

/-- The record that counts at time `t`. -/
noncomputable def kept (v : V) (t : Nat) : B :=
  orRoot (d.has v t) (d.root v t) (d.record v (slotAt t))

/-- **The output.** Node `v` shows `C` at time `t` if both its record and its head extend `C`. -/
def Shows (v : V) (t : Nat) (C : B) : Prop := C ≤ d.kept v t ∧ C ≤ d.head v t

end Display

open Classical in
/-- **The record of node `v`** before it counts slot `s`. A result replaces the record if no lock is
against it, unless it is part of the record already. A node that sleeps or restarts keeps its
record. -/
noncomputable def Run.record [OrderBot B] (r : Run V B) (P : Parts V B) (v : V) : Nat → B
  | 0 => ⊥
  | s + 1 =>
    let E := r.record P v s
    match r.result v s with
    | none => E
    | some R => if (∃ X ∈ P.vetoes r v s, ¬ OneChain R X) ∨
        R ≤ E ∧ InTree (r.has v (4 * s + 6)) (P.root v (4 * s + 6)) E then E else R

/-- The output in a run, for nodes with these heads. -/
noncomputable def Run.display [OrderBot B] (r : Run V B) (P : Parts V B) (head : V → Nat → B) :
    Display V B where
  record := r.record P
  head := head
  root := P.root
  has := r.has
  reads v t := v ∈ r.up (slotAt t) (t - 4 * slotAt t) ∧
    (0 < slotAt t → v ∈ r.awake (slotAt t - 1))

/-! ## What the claims need to know -/

namespace Display

variable (d : Display V B) (o : Outcome V B)

/-- **Facts about records**, in every run, whatever the network does. -/
structure Rules [OrderBot B] : Prop where
  tree : Tree B
  closed : ∀ v s C D, o.confirms v s C → D ≤ C → o.confirms v s D
  someone : ∀ s, o.good s → (o.voters s).Nonempty
  reader : ∀ v t, d.reads v t → 0 < slotAt t → v ∈ o.awake (slotAt t - 1)
  /-- A record is a block that the node confirmed. -/
  stored : ∀ v s, d.record v s = ⊥ ∨ ∃ j < s, o.confirms v j (d.record v s)
  /-- Right after a count, all that the node confirmed in it is part of the record that counts. -/
  gets : ∀ v s C, o.confirms v s C → C ≤ d.kept v (4 * s + 6)
  grows : ∀ v t t', t ≤ t' → d.has v t ⊆ d.has v t'
  climbs : ∀ v t t', t ≤ t' → d.root v t ≤ d.root v t'
  /-- The head is never below the root. -/
  above : ∀ v t, d.reads v t → d.root v t ≤ d.head v t

/-- **Facts about votes, heads and roots when the slots are good from `g` on.** This is all that the
claims need, also for times between two votes, or between a vote and a count. -/
structure Heads (life g : Nat) : Prop where
  /-- A head extends all that everybody voted for in the slot whose votes give it. -/
  voted : ∀ v t C, d.reads v t → o.Settled life g (slotAt t) → o.AllVoteFor (slotAt t) C →
    C ≤ d.head v t
  /-- Every awake node confirms what everybody voted for. -/
  counts : ∀ s C, o.Settled life g s → o.AllVoteFor s C → ∀ v ∈ o.awake s, o.confirms v s C
  /-- Everybody voted for every root. -/
  roots : ∀ v t, o.Settled life g (slotAt t) → o.AllVoteFor (slotAt t) (d.root v t)

/-- **Facts about heads through an outage**, for a block `C` that was confirmed early enough. -/
structure Through [OrderBot B] (k life : Nat) : Prop where
  /-- A root was confirmed by somebody in a slot that is counted. -/
  roots : ∀ v t,
    d.root v t = ⊥ ∨ ∃ u, ∃ j < slotAt t, o.confirms u j (d.root v t)
  /-- No root is ever against `C`. -/
  one : ∀ m e u s C, o.Outage k life m e → s + k + 1 ≤ m → o.confirms u s C →
    ∀ v t, (∀ i, e ≤ i → i < slotAt t → o.good i) → OneChain C (d.root v t)
  /-- Heads extend `C` after the first good slot. -/
  voted : ∀ m e u s C, o.Outage k life m e → s + k + 1 ≤ m → o.confirms u s C →
    ∀ v t, e < slotAt t → o.GoodFrom e (slotAt t) → d.reads v t → C ≤ d.head v t

/-! ## The claims -/

/-- **The output is safe** at times of slot `first` and later, as long as the slots stay good from
`g` on. What a reader sees is on one chain with what any other sees at any time. The same reader
sees it at all later times, and every reader sees it from the next slot on. -/
def Safe (life g first : Nat) : Prop :=
  ∀ u t C, first ≤ slotAt t → d.reads u t → o.Settled life g (slotAt t) → d.Shows u t C →
    (∀ v t' C', first ≤ slotAt t' → d.reads v t' → o.Settled life g (slotAt t') →
      d.Shows v t' C' → OneChain C C') ∧
      (∀ t' ≥ t, d.reads u t' → o.Settled life g (slotAt t') → d.Shows u t' C) ∧
        ∀ v t', slotAt t < slotAt t' → d.reads v t' → o.Settled life g (slotAt t') → d.Shows v t' C

/-- **The output has all that was confirmed.** A node shows what it confirmed right after the count,
and what others confirmed one slot later, if the slot that gives its head is good too. -/
def HasAll (life g : Nat) : Prop :=
  ∀ s u C, o.Settled life g s → o.confirms u s C → ∀ v t, s < slotAt t → d.reads v t →
    o.Settled life g (slotAt t) → (s + 1 < slotAt t ∨ o.confirms v s C) → d.Shows v t C

/-- **The output is live**: every reader sees the block of a sole honest proposer from the count of
its slot on. -/
def Live (life g : Nat) (progress : Nat → Prop := fun _ => True) : Prop :=
  ∀ s p Q, o.Settled life g s → o.onlyLeader s p Q → progress (s + 1) →
    ∀ v t, s + 1 < slotAt t → d.reads v t → o.Settled life g (slotAt t) → d.Shows v t Q.block

/-- **The output survives an outage.** What a reader saw early enough before it, every reader sees
from the count of the first good slot on. Meanwhile a node that was awake before the outage shows
nothing against it. -/
def Survives (k life : Nat) : Prop :=
  ∀ m e u t₀ C, o.Outage k life m e → slotAt t₀ + k ≤ m → d.Shows u t₀ C →
    (∀ v t, e < slotAt t → o.GoodFrom e (slotAt t) → d.reads v t → d.Shows v t C) ∧
      ∀ v, (∀ i, m ≤ i + k → i ≤ m → v ∈ o.awake i) → ∀ t, m < slotAt t → slotAt t ≤ e →
        ∀ D, d.Shows v t D → OneChain C D

end Display

/-- **All nodes have a new record**: from slot `p` on every awake node confirms `X`, and nobody
confirmed `X` before. The output needs this after a disturbance. An old record may lie on a branch
that the chain has left. As long as results are part of this record, the node keeps it, and it can
show a block of the old branch as soon as its head goes there, although no count confirmed it. -/
def Outcome.Fresh (o : Outcome V B) (life g p : Nat) (X : B) : Prop :=
  o.Settled life g p ∧ (∀ s ≥ p, o.GoodFrom p s → ∀ v ∈ o.awake s, o.confirms v s X) ∧
    ∀ v j, o.confirms v j X → p ≤ j

/-! ## What a run has to give for this -/

/-- **Results are in the tree** of the node that finds them. -/
def Run.ResultsHeld (r : Run V B) (P : Parts V B) : Prop := ∀ v s R, r.result v s = some R →
  InTree (r.has v (4 * s + 6)) (P.root v (4 * s + 6)) R

/-- **Every lock is part of the record that counts.** So if a lock stops a result, the record has
all that the node confirms of it: the part that is not against the lock. -/
def Run.LocksInRecord [OrderBot B] (r : Run V B) (P : Parts V B) : Prop :=
  ∀ v, ∀ s, v ∈ r.awake s → ∀ X ∈ P.vetoes r v s,
    X ≤ orRoot (r.has v (4 * s + 6)) (P.root v (4 * s + 6)) (r.record P v s)

end Consensus.Layers.Chain
end
