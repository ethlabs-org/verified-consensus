module
public import ConsensusLeanTest.Layers.Modules.Feature.Finality

@[expose] public section

/-! # Finality limits the chain

In every slot each node has a finalized block and a set of allowed blocks. They may differ between
nodes. Results lie at or above the finalized block, and heads are allowed blocks. In the other
direction nothing is new: finality votes for blocks that the chain gives it. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B]

/-- What limits the chain. -/
structure Frames (V B : Type) where
  /-- The finalized block of node `v` when it votes in slot `s`. -/
  root : V → Nat → B
  /-- The blocks on which `v` may build in slot `s`. -/
  allowed : V → Nat → Set B

namespace Run

variable (r : Run V B) (F : Frames V B) (size : Nat → Set V → Nat)

/-- **The result**: the highest block with a majority that lies at or above the finalized block, or
the finalized block itself. -/
def FramedResult (v : V) (s : Nat) (result : Option B) : Prop :=
  ∃ R, result = some R ∧ F.root v (s + 1) ≤ R ∧
    (R = F.root v (s + 1) ∨ Majority (size s) (r.seen v s 2) (r.seen v s 6) R) ∧
    ∀ C, Majority (size s) (r.seen v s 2) (r.seen v s 6) C → F.root v (s + 1) ≤ C → C ≤ R

/-- **The head**: the highest allowed block that is the finalized block, a lock of `v`, or has a
majority and is on one chain with all locks of `v`. -/
structure FramedHead (v : V) (s : Nat) (votes : Votes V B) (H : B) : Prop where
  allowed : H ∈ F.allowed v (s + 1)
  aboveRoot : F.root v (s + 1) ≤ H
  aboveLocks : ∀ X, r.Locked v (s + 1) X → X ≤ H
  aboveMajorities : ∀ C ∈ F.allowed v (s + 1), F.root v (s + 1) ≤ C →
    Majority (size s) votes votes C → (∀ X, r.Locked v (s + 1) X → OneChain C X) → C ≤ H
  isOne : H = F.root v (s + 1) ∨ r.Locked v (s + 1) H ∨ Majority (size s) votes votes H

end Run

/-- **Locks move back** to the highest block below that is allowed, or at or below the finalized
block. A lock also holds the node on all blocks below the locked one, and of these it keeps the ones
that met the condition in every slot since. So a lock that has moved stays moved. -/
def LockRule.within (F : Frames V B) (ρ : LockRule V B) : LockRule V B := fun r v j s =>
  {X ∈ ρ r v j s | ∀ t, j < t → t ≤ s → X ∈ F.allowed v t ∨ X ≤ F.root v t}

/-- The design with these results, heads and locks. -/
def Design.framed (F : Frames V B) (size : Nat → Set V → Nat) (ρ : LockRule V B) : Design V B where
  size
  result r := r.FramedResult F size
  locks := ρ.within F
  head r := r.FramedHead F size

/-! ## How finality determines the limits -/

/-- What nodes know of finality. -/
structure Known (V B : Type) where
  /-- The chains that `v` knows when it votes in slot `s`. -/
  chains : V → Nat → Set B
  /-- The finalized block that `v` uses. -/
  root : V → Nat → B

/-- **Allowed** are the blocks at or above the finalized block that lie on a known chain whose
height is at most one behind the greatest known height. -/
def Known.frames (K : Known V B) (f : Finality V B) : Frames V B where
  root := K.root
  allowed v s := {b | K.root v s ≤ b ∧ ∃ c ∈ K.chains v s, b ≤ c ∧
    ∀ c' ∈ K.chains v s, f.height c' ≤ f.height c + 1}

/-- **The rules** that tie finality to the chain. -/
structure Known.Rules [OrderBot B] (K : Known V B) (f : Finality V B) (r : Run V B)
    (honest : Set V) : Prop where
  finite : ∀ v s, (K.chains v s).Finite
  genesis : ∀ v s, ⊥ ∈ K.chains v s
  /-- Who knows a chain knows its blocks. -/
  below : ∀ v s, ∀ c ∈ K.chains v s, ∀ b ≤ c, b ∈ K.chains v s
  /-- A node forgets no chain, also when it sleeps. -/
  grows : ∀ v s s', s ≤ s' → K.chains v s ⊆ K.chains v s'
  /-- It knows the chains that it saw a vote for. -/
  votes : ∀ v s x X, (x, X) ∈ r.seen v s 5 → X ∈ K.chains v (s + 1)
  /-- Its finalized block is finalized on a chain that it knows. Which one it takes is left open. -/
  root : ∀ v s, K.root v s = ⊥ ∨ ∃ b ∈ K.chains v s, ∃ h, f.final b = some (h, K.root v s)
  /-- Heights grow along a chain, and a chain leaves a height with a block of this height. -/
  heights : ∀ a b, a ≤ b → f.height a ≤ f.height b
  leave : ∀ b h, 1 ≤ h → h < f.height b →
    ∃ T ≤ b, f.height T = h ∧ Finality.TwoThirds (f.leaving b) (h, T)
  /-- **An honest validator votes to leave a height only with a block it is locked on.** A vote that
  is known in slot `s` was signed before. -/
  signed : ∀ v s, ∀ b ∈ K.chains v s, ∀ h T, ∀ x ∈ honest, (x, h, T) ∈ f.leaving b →
    ∃ t < s, r.Locked x t T
  /-- More than a third of all validators are honest. -/
  enough : 3 * honestᶜ.ncard < 2 * Nat.card V

end Consensus.Layers.Modules
end
