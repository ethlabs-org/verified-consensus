module
public import ConsensusLeanLayers.Finality.Level
public import ConsensusLeanLayers.Framed.Rule

@[expose] public section

/-! # The paper level with finality, where the chain and finality limit each other

Finality votes for blocks that the chain gives it, as in `Finality.Level`. In turn the chain never
goes below the finalized block, its head stops only where finality allows it, and its locks move
back. The head is found by today's walk. -/

namespace Consensus.Layers.Framed

open Chain Finality

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **The protocol of the chain**, given the limits `Φ v t` of each node at each time. A voter looks
among all blocks. -/
noncomputable def goldilocks (k : Nat) (rank : B → Nat) (Φ : V → Nat → Limits B) : Parts V B :=
  let Λ : Locks V B := { writes := slowLocks k }
  (byWalkIn (fun _ A => A.ncard) rank Φ fun _ _ => Set.univ).with (Λ.within Φ) oneProposal

/-- At a time node `w` holds a lock on `T` or on a block above it. It holds the locks of slot `s`
from 2 delays into slot `s` until 1 delay into the next. -/
def _root_.Consensus.Layers.Chain.Parts.locked (P : Parts V B) (r : Run V B) (w : V) (time : Nat)
    (T : B) : Prop :=
  2 ≤ time ∧ ∃ X ∈ P.holds r w ((time - 2) / 4), T ≤ X

/-- **The rules of what nodes know**, for a run `r` of any chain. `justified b` is the pair that
chain `b` has justified last, if any, and `locked w t T` says that at time `t` node `w` holds a
lock on `T` or on a block above it. `enough` says when votes are enough for a block. -/
structure Tied (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (locked : V → (time : Nat) → B → Prop) (r : Run V B) (honest : Set V)
    (enough : B → Set V → Prop := twoThirds V B) : Prop where
  /-- Heights grow along a chain. -/
  grows : ∀ a b, a ≤ b → f.height a ≤ f.height b
  /-- A chain justifies one of its blocks at the height of this block, with enough votes to leave
  the height with it. -/
  justifies : ∀ b h J, justified b = some (h, J) → J ≤ b ∧ f.height J = h ∧
    Record.Passed enough (f.leaving b) (h, J)
  /-- The chains that a node knows are those of its blocks. -/
  same : ∀ v t, (K v t).chains = r.has v t
  knows : Knows r.has
  genesis : ∀ v t, ⊥ ∈ r.has v t
  /-- Its root is finalized on a chain that it knows. Which one it takes is left open. -/
  root : ∀ v t, (K v t).root = ⊥ ∨ ∃ b ∈ r.has v t, ∃ h, f.final b = some (h, (K v t).root)
  /-- Its justified pair comes from a chain that it knows. -/
  pair : ∀ v t p, (K v t).justified = some p → ∃ b ∈ r.has v t, justified b = some p
  /-- **Honest validators vote to leave a height only with a block on which they hold a lock**, or
  one below it or below their root, and they do so before the vote is on a chain. All that is used
  is that some node `w` held this lock or had this root. -/
  signed : ∀ v t, ∀ b ∈ r.has v t, ∀ h T, ∀ u ∈ honest, (u, h, T) ∈ f.leaving b →
    ∃ t' < t, ∃ w, locked w t' T ∨ T ≤ (K w t').root

/-- **Finality never leaves the confirmed chain**, on any chain that somebody knows, also through an
outage of fewer than `k` slots, and after it as long as the slots are good. -/
def FinalStays (f : Record V B) (P : Parts V B) (r : Run V B) (k : Nat)
    (o : Outcome V B := r.outcome P) : Prop :=
  ∀ m e v s C, o.Outage k k m e → s + k + 1 ≤ m → o.confirms v s C →
    ∀ n, o.GoodFrom e n → ∀ u, ∀ t ≤ 4 * n + 10, ∀ b ∈ r.has u t, ∀ p,
      f.final b = some p → OneChain C p.2

/-- **A head is a block where it may stop.** If voters do not look among all blocks (`frozen`), it
can also be a lock, above which the voter finds no such block in time. A proposer looks among
all. -/
def HeadsStop (Φ : V → Nat → Limits B) (P : Parts V B) (r : Run V B) (frozen : Prop) : Prop :=
  ∀ v s S H, r.Head P v s S H → H ∈ (Φ v S.time).stop ∨
    (frozen ∧ S.time = 4 * s + 5) ∧ H ∈ P.binds r v s S

/-- **The guarantees of a chain in limits**, if the locks survive outages under the condition
`outages`. All but the heads holds with any number of offenders. That there is a head, and where it
may be, needs `few` of them, as said here fewer than a third: else two finalized blocks can rule
each other out. `o` is the outcome of the run, for levels that ask more of a good slot.

Nothing is claimed about recovery. Votes that honest validators cast in a disturbance can be put on
a chain that turns up at any time later. Then a block that was confirmed in between may be ruled
out. -/
structure Guarantees (f : Record V B) (K : V → Nat → Known B) (P : Parts V B) (r : Run V B)
    (k : Nat) (outages : Prop := True) (frozen : Prop := False)
    (few : Prop := 3 * {v | f.Offends v}.ncard < Nat.card V)
    (o : Outcome V B := r.outcome P) : Prop where
  safe : o.Safe k 0
  live : o.Live k 0
  survives : outages → o.Survives k k
  final : outages → FinalStays f P r k o
  /-- If every block has finitely many ancestors, there is always a head. -/
  heads : few → (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → ∀ v s, o.hasHead v s
  stops : few → HeadsStop (fun v t => (K v t).limits f) P r frozen

/-- **What is claimed**, on every run of both parts with more than a third of the validators honest.
`Finality.Accountable` holds as before, since it does not speak of the available chain. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k : Nat) : Prop :=
  ∀ (rank : B → Nat) (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B))
    (K : V → Nat → Known B) (honest : Set V),
      let P := goldilocks k rank fun v s => (K v s).limits f
      rank.Injective → r.Follows P → f.Rules (twoThirds V B) →
        Tied f justified K (P.locked r) r honest →
        3 * honestᶜ.ncard < 2 * Nat.card V → Guarantees f K P r k

end Consensus.Layers.Framed
end
