module
public import ConsensusLeanTest.Layers.Chain.Held
public import ConsensusLeanTest.Layers.Finality.Level
public import ConsensusLeanTest.Layers.Framed.Rule

@[expose] public section

/-! # The paper level with finality, where the chain and finality limit each other

Finality votes for blocks that the chain gives it, as in `Finality.Level`. In turn the chain never
goes below the finalized block, its head stops only where finality allows it, and its locks move
back. The head is found by today's walk. -/

namespace Consensus.Layers.Framed

open Chain Finality Walk

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **The protocol of the chain**, given the limits `Φ v s` of each node in each slot. -/
noncomputable def goldilocks (k : Nat) (rank : B → Nat) (Φ : V → Nat → Limits B) : Parts V B :=
  ⟨byWalkIn (fun _ A => A.ncard) rank Φ,
    fun v => movingLocks {slowWriter k} fun _ => staysIn Φ v, oneProposal⟩

/-- **The rules of what nodes know**, for a run `r` of any chain with parts `P`. `justified b` is
the pair that chain `b` has justified last, if any. -/
structure Tied (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (P : Parts V B) (r : Run V B) (honest : Set V) : Prop where
  /-- Heights grow along a chain. -/
  grows : ∀ a b, a ≤ b → f.height a ≤ f.height b
  /-- A chain justifies one of its blocks at the height of this block, with two thirds to leave the
  height with it. -/
  justifies : ∀ b h J, justified b = some (h, J) → J ≤ b ∧ f.height J = h ∧
    Record.Passed (twoThirds V B) (f.leaving b) (h, J)
  /-- What a node knows of blocks. It forgets none, also when it sleeps. -/
  knows : Walk.Knows r fun v s => (K v s).chains
  genesis : ∀ v s, ⊥ ∈ (K v s).chains
  keeps : ∀ v s s', s ≤ s' → (K v s).chains ⊆ (K v s').chains
  /-- Its root is finalized on a chain that it knows. Which one it takes is left open. -/
  root : ∀ v s, (K v s).root = ⊥ ∨ ∃ b ∈ (K v s).chains, ∃ h, f.final b = some (h, (K v s).root)
  /-- Its justified pair comes from a chain that it knows. -/
  pair : ∀ v s p, (K v s).justified = some p → ∃ b ∈ (K v s).chains, justified b = some p
  /-- **Honest validators vote to leave a height only with a block below one of their locks**, or
  below their root. A vote that a node knows in slot `s` was cast in an earlier slot. -/
  signed : ∀ v s, ∀ b ∈ (K v s).chains, ∀ h T, ∀ u ∈ honest, (u, h, T) ∈ f.leaving b →
    ∃ t < s, (∃ X ∈ r.locks P u t, T ≤ X) ∨ T ≤ (K u t).root

/-- **What is claimed**, on every run of both parts with more than a third of the validators honest.
The chain is safe, live, and survives an outage, and finality never leaves the confirmed chain. A
node always has a head, and it is a block where it may stop, if fewer than a third of the validators
committed the offence. `Finality.Accountable` holds as before, since it does not speak of the
available chain.

Nothing is claimed about recovery. Votes that honest validators cast in a disturbance can be put on
a chain that turns up at any time later. Then a block that was confirmed in between may be ruled
out. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k : Nat) : Prop :=
  ∀ (rank : B → Nat) (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B))
    (K : V → Nat → Known B) (honest : Set V),
      let Φ := fun v s => (K v s).limits f
      let P := goldilocks k rank Φ
      rank.Injective → r.Follows P → f.Rules (twoThirds V B) → Tied f justified K P r honest →
        3 * honestᶜ.ncard < 2 * Nat.card V →
          (r.outcome P).Safe k 0 ∧ (r.outcome P).Live k 0 ∧ (r.outcome P).Survives k k ∧
            (3 * {v | f.Offends v}.ncard < Nat.card V → r.HasHeads P) ∧
              (∀ v s votes H, r.Head P v s votes H → H ∈ (Φ v (s + 1)).stop) ∧
                ∀ m e v s C, (r.outcome P).Outage k k m e → s + k + 1 ≤ m → r.Confirms P v s C →
                  ∀ u t, ∀ b ∈ (K u t).chains, ∀ p, f.final b = some p → OneChain C p.2

end Consensus.Layers.Framed
end
