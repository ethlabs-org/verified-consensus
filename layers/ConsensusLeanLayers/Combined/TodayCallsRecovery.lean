module
public import ConsensusLeanLayers.Combined.TodayCalls

@[expose] public section

/-! # Recovery of today's Goldilocks, as nodes run it: the statement

`Combined/TodayRecovery` says on paper when the chain is safe and live again after a disturbance.
Here is the same in the words of nodes: what they have in their states at a time, and who is up. -/

namespace Consensus.Layers.TodayCalls

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

namespace Run

variable {P : Parts V B} (r : Run P)

/-- **The chain is renewed in slot `a`**, after a disturbance that ended before slot `g`. -/
structure Renewed (g H a : Nat) : Prop where
  good : r.outcome.GoodFrom g a
  /-- As long as the slots stay good, a node that is up when it may propose, 4 delays after a slot
  began, was up for the vote after each earlier good slot up to slot `a`, or had voted early. It may
  have slept through the count that comes after the vote. After slot `a` it may sleep. -/
  stayed : ∀ s, (∀ i, g ≤ i → i < s → r.outcome.good i) → ∀ v ∈ r.upTo s 4, ∀ i, g ≤ i → i < s →
    i ≤ a → v ∈ r.upTo i 5 ∨ v ∈ r.early (i + 1)
  /-- When the votes of slot `g` have arrived, no node has a block above height `H`. -/
  old : ∀ v, ∀ b ∈ (r.state v (4 * g + 2)).known.chains, P.text.record.height b ≤ H
  /-- **Before the count of slot `a` a node holds a lock on a block above height `H`**, that is not
  expired. It may hold it in the middle of a step, between two calls, and it may be asleep. -/
  raised : ∃ v, ∃ t ≤ 4 * a + 5, ∃ i, ∃ L ∈ P.keeper.holds (r.within v t i).locks (t / 4),
    H < P.text.record.height L.block

/-- **Finality never leaves what is confirmed from slot `a` on**, on any chain that a node has, as
long as the slots stay good. -/
def FinalFrom (a : Nat) : Prop := ∀ v s C, r.outcome.Settled 1 a s → r.outcome.confirms v s C →
  ∀ n, r.outcome.GoodFrom a n → ∀ u, ∀ t ≤ 4 * n + 10, ∀ b ∈ (r.state u t).known.chains, ∀ p,
    P.text.record.final b = some p → OneChain C p.2

/-- **The chain has recovered in slot `a`**: from there on it is safe and live as long as the slots
stay good, and finality stays with it. `Settled 1 a s` says only that the slots from `a` to `s` are
good: nobody waits for old locks to expire. -/
structure Recovered (a : Nat) : Prop where
  safe : r.outcome.Safe 1 a
  live : r.outcome.Live 1 a
  final : r.FinalFrom a

end Run

/-- **Recovery.** From the slot on in which the chain is renewed, it has recovered. Only committee
members vote, and fewer than a third of the validators may have offended. As in `Claims`, more than
a third of them are honest. -/
def Recovers (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (x : Text V B) (r : Run (goldilocks k c committee x)) (g H a : Nat),
    2 ≤ k → 2 ≤ c → x.Valid → r.Follows → 3 * r.honestᶜ.ncard < 2 * Nat.card V →
      (∀ s, r.voters s ∪ r.others s ⊆ committee s) →
        3 * {v | x.record.Offends v}.ncard < Nat.card V → r.Renewed g H a → r.Recovered a

end Consensus.Layers.TodayCalls
end
