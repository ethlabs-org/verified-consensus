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

/-- What the output of the nodes is made of, at each time `T` at which somebody can ask. On paper
these are full delays from the start of slot 0. Nodes can be asked between two calls too
(`Optimistic/NodesOutput`). -/
structure Display (V B : Type) (T : Type := Nat) where
  /-- The stored block of a node. -/
  record : V → (time : T) → B
  head : V → (time : T) → B
  root : V → (time : T) → B
  /-- The blocks that the node has. Those that extend its root are its tree. -/
  has : V → (time : T) → Set B
  /-- Who is asked: nodes that are awake, and were so when they counted the slot before. -/
  reads : V → (time : T) → Prop
  /-- The slot whose votes give the head. -/
  slot : (time : T) → Nat
  /-- All that is shown at a time comes from votes of slots before this one. By default a node shows
  nothing before it counts the slot. -/
  next : (time : T) → Nat := slot

/-- A block is in the tree of a node with these blocks and this root. -/
def InTree (has : Set B) (root E : B) : Prop := E ∈ has ∧ root ≤ E

open Classical in
/-- The record `E`, or the root if the record is not in the tree. -/
noncomputable def orRoot (has : Set B) (root E : B) : B := if InTree has root E then E else root

namespace Display

variable {T : Type} (d : Display V B T)

/-- The record that counts at time `t`. -/
noncomputable def kept (v : V) (t : T) : B :=
  orRoot (d.has v t) (d.root v t) (d.record v t)

/-- **The output.** Node `v` shows `C` at time `t` if both its record and its head extend `C`. -/
def Shows (v : V) (t : T) (C : B) : Prop := C ≤ d.kept v t ∧ C ≤ d.head v t

end Display

open Classical in
/-- **The record of node `v`** before it counts slot `s`. A result replaces the record if no lock is
against it, unless it is part of the record already. A node that sleeps or restarts keeps its
record.

`early v s d` says what else the node has made of its record `d` delays into slot `s`, before it
counts the slot before. By default this is nothing. -/
noncomputable def Run.record [OrderBot B] (r : Run V B) (P : Parts V B) (v : V) : (s : Nat) →
    (early : V → (slot : Nat) → (delays : Nat) → B → B := fun _ _ _ E => E) → B
  | 0, _ => ⊥
  | s + 1, early =>
    let E := early v (s + 1) 2 (r.record P v s early)
    match r.result v s with
    | none => E
    | some R => if (∃ X ∈ P.vetoes r v s, ¬ OneChain R X) ∨
        R ≤ E ∧ InTree (r.has v (4 * s + 6)) (P.root v (4 * s + 6)) E then E else R

/-- The output in a run, for nodes with these heads. -/
noncomputable def Run.display [OrderBot B] (r : Run V B) (P : Parts V B) (head : V → Nat → B)
    (early : V → (slot : Nat) → (delays : Nat) → B → B := fun _ _ _ E => E) : Display V B where
  record v t :=
    let E := r.record P v (slotAt t) early
    if t = 4 * slotAt t + 5 then early v (slotAt t + 1) 1 E else E
  head := head
  root := P.root
  has := r.has
  reads v t := v ∈ r.up (slotAt t) (t - 4 * slotAt t) ∧
    (0 < slotAt t → v ∈ r.awake (slotAt t - 1))
  slot := slotAt

/-! ## What the claims need to know -/

namespace Display

variable (o : Outcome V B)

section
variable (d : Display V B)

/-- **Facts about records**, in every run, whatever the network does. -/
structure Rules [OrderBot B] : Prop where
  tree : Tree B
  closed : ∀ v s C D, o.confirms v s C → D ≤ C → o.confirms v s D
  someone : ∀ s, o.good s → (o.voters s).Nonempty
  reader : ∀ v t, d.reads v t → 0 < slotAt t → v ∈ o.awake (slotAt t - 1)
  /-- A record is a block that the node confirmed. -/
  stored : ∀ v t, d.record v t = ⊥ ∨ ∃ j < slotAt t, o.confirms v j (d.record v t)
  same : ∀ v t t', slotAt t = slotAt t' → d.record v t = d.record v t'
  slot : d.slot = slotAt
  next : d.next = slotAt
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

end

/-! ## The claims -/

variable {T : Type} [Preorder T] (d : Display V B T)

/-- **The output is safe** at times of slot `first` and later, as long as the slots stay good from
`g` on. What a reader sees is on one chain with what any other sees at any time. The same reader
sees it at all later times, and every reader sees it once it has counted the slot from which it can
come (`Display.next`) and the one after. -/
def Safe (life g first : Nat) : Prop :=
  ∀ u t C, first ≤ d.slot t → d.reads u t → o.Settled life g (d.slot t) → d.Shows u t C →
    (∀ v t' C', first ≤ d.slot t' → d.reads v t' → o.Settled life g (d.slot t') →
      d.Shows v t' C' → OneChain C C') ∧
      (∀ t' ≥ t, d.reads u t' → o.Settled life g (d.slot t') → d.Shows u t' C) ∧
        ∀ v t', d.next t < d.slot t' → d.reads v t' → o.Settled life g (d.slot t') → d.Shows v t' C

/-- **The output has all that was confirmed.** A node shows what it confirmed right after the count,
and what others confirmed one slot later, if the slot that gives its head is good too. -/
def HasAll (life g : Nat) : Prop :=
  ∀ s u C, o.Settled life g s → o.confirms u s C → ∀ v t, s < d.slot t → d.reads v t →
    o.Settled life g (d.slot t) → (s + 1 < d.slot t ∨ o.confirms v s C) → d.Shows v t C

/-- **The output is live**: every reader sees the block of a sole honest proposer from the count of
its slot on. -/
def Live (life g : Nat) (progress : Nat → Prop := fun _ => True) : Prop :=
  ∀ s p Q, o.Settled life g s → o.onlyLeader s p Q → progress (s + 1) →
    ∀ v t, s + 1 < d.slot t → d.reads v t → o.Settled life g (d.slot t) → d.Shows v t Q.block

/-- **The output survives an outage.** What a reader saw early enough before it, every reader sees
from the count of the first good slot on. Meanwhile a node that was awake before the outage shows
nothing against it. -/
def Survives (k life : Nat) : Prop :=
  ∀ m e u t₀ C, o.Outage k life m e → d.next t₀ + k ≤ m → d.Shows u t₀ C →
    (∀ v t, e < d.slot t → o.GoodFrom e (d.slot t) → d.reads v t → d.Shows v t C) ∧
      ∀ v, (∀ i, m ≤ i + k → i ≤ m → v ∈ o.awake i) → ∀ t, m < d.slot t → d.slot t ≤ e →
        d.next t ≤ e + 1 → ∀ D, d.Shows v t D → OneChain C D

end Display

/-- **What is claimed of the output from a good start.** Surviving an outage needs `outages`. -/
structure Display.Guarantees {T : Type} [Preorder T] (d : Display V B T) (o : Outcome V B)
    (k life : Nat) (outages : Prop) : Prop where
  safe : d.Safe o life 0 0
  hasAll : d.HasAll o life 0
  live : d.Live o life 0
  survives : outages → d.Survives o k life

/-- **All nodes have a new record**: from slot `p` on every awake node confirms `X`, and nobody
confirmed `X` before. The output needs this after a disturbance. An old record may lie on a branch
that the chain has left. As long as results are part of this record, the node keeps it, and it can
show a block of the old branch as soon as its head goes there, although no count confirmed it. -/
def Outcome.Fresh (o : Outcome V B) (life g p : Nat) (X : B) : Prop :=
  o.Settled life g p ∧ (∀ s ≥ p, o.GoodFrom p s → ∀ v ∈ o.awake s, o.confirms v s X) ∧
    ∀ v j, o.confirms v j X → p ≤ j

/-- **What is claimed of the output after a disturbance**, from slot `a` on. It has all that is
confirmed, and is live. It is safe from the first new block on. The 1 says that nobody waits for old
locks to expire. -/
structure Display.Recovered {T : Type} [Preorder T] (d : Display V B T) (o : Outcome V B)
    (a : Nat) : Prop where
  hasAll : d.HasAll o 1 a
  live : d.Live o 1 a
  safe : ∀ p X, o.Fresh 1 a p X → d.Safe o 1 a (p + 1)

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
