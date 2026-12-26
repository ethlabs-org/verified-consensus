module
public import ConsensusLeanTest.Layers.Modules.Chain.Terms

@[expose] public section

/-! # Finality

Added on top of a chain; the chain does not know of it. Finality uses no clock and no network
assumption. A chain of blocks, named by its last block, goes through heights 1, 2, 3, and so on. All
validators vote, not only a committee. How long finality takes is left out. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- What a chain records. A pair `(h, T)` is a height and a block. -/
structure Finality (V B : Type) where
  /-- The height that the chain has reached. -/
  height : B → Nat
  /-- The pair that the chain has finalized last, if any. -/
  final : B → Option (Nat × B)
  /-- The votes on the chain to leave height `h` with block `T`. -/
  leaving : B → Set (V × Nat × B)
  /-- The votes on the chain to finalize block `T` at height `h`. -/
  finalizing : B → Set (V × Nat × B)

namespace Finality

variable (f : Finality V B)

/-- Two thirds of all validators voted for the pair. -/
def TwoThirds (votes : Set (V × Nat × B)) (p : Nat × B) : Prop :=
  2 * Nat.card V ≤ 3 * {v | (v, p) ∈ votes}.ncard

/-- **The rules of finality.** -/
structure Rules : Prop where
  tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b
  /-- A chain leaves a height only with two thirds for one of its blocks. -/
  leave : ∀ b h, 1 ≤ h → h < f.height b → ∃ T ≤ b, TwoThirds (f.leaving b) (h, T)
  /-- A chain finalizes one of its blocks at a height that it has left, with two thirds to leave the
  height with that block, and two thirds to finalize it. -/
  finalize : ∀ b h T, f.final b = some (h, T) → 1 ≤ h ∧ h < f.height b ∧ T ≤ b ∧
    TwoThirds (f.leaving b) (h, T) ∧ TwoThirds (f.finalizing b) (h, T)

/-- **The offence**: a vote to finalize a block at a height, and one to leave that height with
another block. Honest validators never do this. -/
def Offends (v : V) : Prop :=
  ∃ b b' h T T', T ≠ T' ∧ (v, h, T) ∈ f.finalizing b ∧ (v, h, T') ∈ f.leaving b'

/-- **Honest validators vote to leave a height only with blocks they are locked on.** Slot `s` is
the one in which `v` signs the vote; a chain does not record it. -/
def FromLocks (r : Run V B) (honest : Set V) : Prop :=
  ∀ b h T, ∀ v ∈ honest, (v, h, T) ∈ f.leaving b → ∃ s, r.Locked v s T

/-- **Finality never leaves the confirmed chain**, also through an outage, if more than a third of
the validators are honest. -/
def Agrees (D : Design V B) (k l : Nat) (r : Run V B) : Prop := ∀ honest, f.FromLocks r honest →
  3 * honestᶜ.ncard < 2 * Nat.card V → ∀ m e v s C, r.Outage D k l m e → s + k + 1 ≤ m →
    r.Confirms v s C → ∀ b p, f.final b = some p → OneChain C p.2

end Finality

/-! ## The final output -/

variable {R : Type} (chain : R → Run V B) (fin : R → Finality V B)

/-- What users see of a chain with finality: also what a chain that they confirm has finalized. -/
def finalSystem : System V Nat B B where
  Run := R
  out
    | .final => some fun r v s C => ∃ b p, (chain r).Confirms v s b ∧ (fin r).final b = some p ∧
        C ≤ p.2
    | _ => some fun r => (chain r).Confirms
  has C X := X ≤ C

/-- **The terms**: those of the chain, and accountable safety. On any network and with any number of
faults, final reads agree unless a third of the validators has committed the offence. A final read
stays when the confirmed ones do. -/
def finalTerms (A : Terms (chainSystem chain)) : Terms (finalSystem chain fin) where
  honest _ _ _ := True
  agree
    | .final, r, _, _, _, _ => 3 * {v | (fin r).Offends v}.ncard < Nat.card V
    | c, r, v, s, w, s' => A.agree c r v s w s'
  keep
    | .final => A.keep .stable
    | c => A.keep c
  survive := A.survive
  due
    | .final => fun _ _ _ _ => False
    | c => A.due c

end Consensus.Layers.Modules
end
