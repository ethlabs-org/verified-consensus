module
public import ConsensusLeanTest.Layers.Steps.Chain.Established
public import ConsensusLeanTest.Layers.Steps.Finality.Level
public import ConsensusLeanTest.Layers.Steps.Framed.Rule

@[expose] public section

/-! # The paper level with finality, where the chain and finality limit each other

Finality votes for blocks that the chain gives it, as in `Finality.Level`. In turn the chain never
leaves the finalized block, its head is an allowed block, and its locks move back to such blocks. -/

namespace Consensus.Layers.Steps.Framed

open Chain Finality

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **The protocol of the chain**, given the frame `Φ v s` of each node in each slot. -/
noncomputable def goldilocks (k : Nat) (Φ : V → Nat → Frame B) : Parts V B :=
  framed (fun _ A => A.ncard) k Φ oneProposal

/-- **The rules of both parts together.** `has v s` are the chains that node `v` has in slot `s`. -/
structure Follows (k : Nat) (r : Run V B) (f : Record V B) (has : V → Nat → Set B)
    (Φ : V → Nat → Frame B) (honest : Set V) : Prop where
  chain : r.Follows (goldilocks k Φ)
  finality : f.Rules (twoThirds V B)
  frames : ∀ v s, (Φ v s).Reads f (has v s)
  /-- Honest validators vote to leave a height only with blocks that they are locked on themselves,
  on every chain. -/
  fromLocks : f.FromLocks (fun v => ownLocks k Φ v (r.notes oneProposal v)) honest
  /-- A node cannot have such a vote before it is cast. -/
  inTime : ∀ v s, ∀ b ∈ has v s, ∀ h T, ∀ u ∈ honest, (u, h, T) ∈ f.leaving b →
    ∃ t ≤ s, T ∈ ownLocks k Φ u (r.notes oneProposal u) t

/-- **The one assumption about heights.** Take a block that is established: a result of a good slot
extends it, and all voters have voted for it since. If it is on one chain with the finalized block
of a node that has been awake in this time, then it fits the frame of the node. In other words, no
other branch gets ahead of it in height. The rules of finality do not give this, since votes for
older blocks can be put on another branch first. -/
def KeepsUp (P : Parts V B) (r : Run V B) (Φ : V → Nat → Frame B) : Prop :=
  ∀ a s C v, a ≤ s → r.Established P a C → r.Established P s C → v ∈ r.awake a →
    OneChain C (Φ v (s + 1)).final → (Φ v (s + 1)).Fits C

/-- In slot `s + 1` the same blocks are allowed at all awake nodes. -/
def SameAllowed (r : Run V B) (Φ : V → Nat → Frame B) (s : Nat) : Prop :=
  ∀ v ∈ r.awake s, ∀ w ∈ r.awake s, (Φ v (s + 1)).allowed = (Φ w (s + 1)).allowed

/-- **What is claimed**, if more than a third of the validators are honest: there is always a head,
the chain is safe, it is live if nodes allow the same blocks, it survives an outage, and finality
never leaves the confirmed chain. `Finality.Accountable` holds as before, since it does not speak of
the available chain. Nothing is claimed about recovery: a block that was finalized in a disturbance
binds for ever, and nodes may learn of it at any time. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k : Nat) : Prop :=
  ∀ (r : Run V B) (f : Record V B) (has : V → Nat → Set B) (Φ : V → Nat → Frame B)
    (honest : Set V), Follows k r f has Φ honest → 3 * honestᶜ.ncard < 2 * Nat.card V →
      let P := goldilocks k Φ
      KeepsUp P r Φ → r.HasHeads P ∧ (r.outcome P).Safe k 0 ∧
        ((∀ s, SameAllowed r Φ s) → (r.outcome P).Live k 0) ∧ (r.outcome P).Survives k k ∧
          ∀ m e v s C, (r.outcome P).Outage k k m e → s + k + 1 ≤ m → r.Confirms P v s C →
            f.StaysWith C

end Consensus.Layers.Steps.Framed
end
