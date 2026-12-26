module
public import ConsensusLeanTest.Layers.Chain.Guide
public import ConsensusLeanTest.Layers.Chain.Move
public import ConsensusLeanTest.Layers.Finality.Gadget

@[expose] public section

/-! # What finality does to the chain

In every slot a node reads off the chains that it knows where its head may lie. Its finalized block
is the *root*: the node never goes below it. Its head may *stop* only at a block whose chain has got
as far as any other, or almost. What a node knows, and so its limits, can differ between nodes. -/

namespace Consensus.Layers.Framed

open Chain Finality

variable {V B : Type} [PartialOrder B]

/-- What finality tells a node. -/
structure Limits (B : Type) where
  root : B
  stop : Set B

/-- **The blocks that may be crossed**: from the root on, those on the way to a block where the head
may stop. -/
def Limits.cross (L : Limits B) : Set B := {C | L.root ≤ C ∧ ∃ W ∈ L.stop, C ≤ W}

/-- A lock can stay on a block that may be crossed, or lies at or below the root. -/
def Limits.Fits (L : Limits B) (C : B) : Prop := C ∈ L.cross ∨ C ≤ L.root

/-- **The limits among the blocks of `D`**: the head stops only at a block of `D`, unless none of
these will do. -/
def Limits.inside (L : Limits B) (D : Set B) : Limits B where
  root := L.root
  stop := {W ∈ L.stop | (∃ W' ∈ L.stop, W' ∈ D) → W ∈ D}

/-! ## The limits of a node -/

/-- What a node knows of finality in a slot. -/
structure Known (B : Type) where
  /-- The chains that it knows, each named by its last block. -/
  chains : Set B
  /-- The finalized block that it goes by. -/
  root : B
  /-- The justified pair that it goes by, a height and a block, if there is one. -/
  justified : Option (Nat × B)

/-- **Today's height rule.** The head may stop at a known block that has the greatest known height.
It may be one behind, unless another block was justified at its height: then it must extend this
block. -/
def Known.limits (K : Known B) (f : Record V B) : Limits B where
  root := K.root
  stop := {C | C ∈ K.chains ∧ K.root ≤ C ∧ ((∀ c ∈ K.chains, f.height c ≤ f.height C) ∨
    (∀ c ∈ K.chains, f.height c ≤ f.height C + 1) ∧
      ∀ J, K.justified = some (f.height C, J) → J ≤ C)}

/-! ## The parts of the chain that change -/

variable [OrderBot B] (size : Nat → Set V → Nat) (rank : B → Nat)
  (Φ : V → (time : Nat) → Limits B) (dom : V → Nat → Set B)

/-- The limits by which node `v` finds a head at a time, from votes of slot `s`. When it votes, 5
delays after the start of slot `s`, it looks only among the blocks of `dom v s`. -/
noncomputable def forHead (v : V) (s time : Nat) : Limits B :=
  if time = 4 * s + 5 then (Φ v time).inside (dom v s) else Φ v time

/-- **Counting inside limits.** A node reads its limits anew each time it acts: when it proposes,
when it votes, and when it counts slot `s`, 6 delays after its start.
* **The result** is the highest block at or above the root that has a majority. If there is none,
the node outputs its root, but it has no result.
* **The head** is found by today's walk, from the highest lock or the root, over blocks that may be
crossed. It goes on without a majority until it may stop. A voter looks only among the blocks of
`dom`.
* **A proposal** gets the vote of a node only if this walk may cross it. -/
noncomputable def byWalkIn : Count V B where
  size := size
  finds v s early all := {C | ∃ D, C ≤ D ∧ (Φ v (4 * s + 6)).root ≤ D ∧
    Majority size s early all D}
  fallback v s := some (Φ v (4 * s + 6)).root
  heads v s locks S := {H | let L := forHead Φ dom v s S.time
    (byScore size rank L.cross L.stop s S).IsEnd (insert L.root locks) H}
  root v t := (Φ v t).root
  enters v s := (forHead Φ dom v s (4 * s + 5)).cross

open Classical in
/-- **A lock inside limits**: `L'` is where lock `L` would be without them. It goes to the highest
block up to there that may be crossed, or to the root if there is none. A lock that the root has
passed binds nothing any more. It gets another name, so that no rule counts it. -/
noncomputable def Limits.pull (l : Limits B) (L L' : Lock B) : Lock B where
  kind := if l.root ≤ L.block then L'.kind else "passed"
  block := highestUpTo (fun C => C ∈ l.cross ∧ C ≤ L'.block ∨ C ≤ l.root) L.block
  last := L'.last

/-- **Locks inside limits**, for locks of any rules: when a node votes, its locks move back after
any other move that they make, and again when it counts. -/
noncomputable def _root_.Consensus.Layers.Chain.Locks.within (Λ : Locks V B) : Locks V B where
  writes := Λ.writes
  moves v s S L := (Φ v S.time).pull L (Λ.moves v s S L)
  trims v s L := (Φ v (4 * s + 6)).pull L (Λ.trims v s L)

end Consensus.Layers.Framed
end
