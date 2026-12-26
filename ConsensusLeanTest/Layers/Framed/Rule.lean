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

variable [OrderBot B] (size : Nat → Set V → Nat) (rank : B → Nat) (Φ : V → Nat → Limits B)

/-- **Counting inside limits.** The votes of slot `s` are counted and used in slot `s + 1`, so the
limits are those of that slot.
* **The result** is the highest block at or above the root that has a majority, or the root itself
if there is none.
* **The head** is found by today's walk, from the highest lock or the root, over blocks that may be
crossed. It goes on without a majority until it may stop. -/
def byWalkIn : Count V B where
  size := size
  finds v s early all := {C | C ≤ (Φ v (s + 1)).root ∨
    ∃ D, C ≤ D ∧ (Φ v (s + 1)).root ≤ D ∧ Majority size s early all D}
  heads v s locks votes := {H | (byScore size rank (Φ v (s + 1)).cross (Φ v (s + 1)).stop s
    votes).IsEnd (insert (Φ v (s + 1)).root locks) H}

open Classical in
/-- **Locks move back** to the highest block that may be crossed, after any other move that they
make, or to the root if there is none. A lock that the root has passed binds nothing any more. It
gets another name, so that no rule counts it. The locks may be of any rules. -/
noncomputable def _root_.Consensus.Layers.Chain.Locks.within (Λ : Locks V B) : Locks V B where
  writes := Λ.writes
  moves v s votes L :=
    let l := Φ v (s + 1)
    let L' := Λ.moves v s votes L
    { kind := if l.root ≤ L.block then L'.kind else "passed"
      block := highestUpTo (fun C => C ∈ l.cross ∧ C ≤ L'.block ∨ C ≤ l.root) L.block
      last := L'.last }

end Consensus.Layers.Framed
end
