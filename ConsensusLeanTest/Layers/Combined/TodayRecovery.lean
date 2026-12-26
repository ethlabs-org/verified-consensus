module
public import ConsensusLeanTest.Layers.Combined.Today

@[expose] public section

/-! # Recovery of today's Goldilocks on paper: the statement

Good slots alone do not bring the chain back. Votes that honest validators cast in a disturbance can
be put on a chain that turns up later, and that chain can rule out a block confirmed in between.

What ends this is height. Old votes speak of the heights that were reached when they were cast. Once
a chain has left a height above all of these, honest validators have voted there again. They vote
only for blocks below a fast lock, and by then all fast locks are from good slots. The block that
they left the height with is therefore on the way of all later votes, and no old vote can take a
chain past it. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **How honest validators vote for finality**: only with a block below a fast lock that they hold.
`cast u p` is the slot in which `u` first voted to leave height `p.1` with block `p.2`.
`Tied.signed` allows any lock. -/
def Signs (f : Record V B) (K : V → Nat → Known B) (Λ : Locks V B) (b : Ballot V B) (r : Run V B)
    (honest : Set V) (cast : V → Nat × B → Nat) : Prop :=
  ∀ v s, ∀ c ∈ (K v s).chains, ∀ p, ∀ u ∈ honest, (u, p) ∈ f.leaving c →
    cast u p < s ∧ ∃ L ∈ Λ.held u (r.notes u) (r.used b u) (cast u p), L.kind = "fast" ∧
      p.2 ≤ L.block

/-- **The chain is renewed in slot `a`**, after a disturbance that ended before slot `g`.
* The slots from `g` to `a` are good, and as long as they stay good, whoever votes was awake in all
  of them.
* `H` is at least the height of every honest vote for finality from the time before, and until the
  locks from that time have expired.
* Somebody knows a chain that has left height `H + 1`. -/
structure Renewed (f : Record V B) (K : V → Nat → Known B) (P : Parts V B) (r : Run V B)
    (honest : Set V) (cast : V → Nat × B → Nat) (k g H a : Nat) : Prop where
  good : (r.outcome P).GoodFrom g a
  stayed : ∀ s, (∀ i, g ≤ i → i < s → r.Good P.size i) →
    ∀ v ∈ r.voters s, ∀ i, g ≤ i → i < s → v ∈ r.awake i
  old : ∀ v s, ∀ b ∈ (K v s).chains, ∀ p, ∀ u ∈ honest, (u, p) ∈ f.leaving b →
    cast u p < g + k → p.1 ≤ H
  passed : ∃ v, ∃ b ∈ (K v a).chains, H + 2 ≤ f.height b

/-- **Recovery.** Once the chain is renewed, it is safe and live again after the usual delay, and
finality stays with what it confirms. Fewer than a third of the validators may have offended, and
`k` is at least 2, as today. -/
def Recovers (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V)
    (cast : V → Nat × B → Nat) (g H a : Nat),
      let Φ := fun v s => (K v s).limits f
      let P := goldilocks k c committee rank Φ
      2 ≤ k → Runs k c committee rank r f justified K honest →
        Signs f K ((locks (fun _ A => A.ncard) committee k c).within Φ) P.ballot r honest cast →
          3 * {v | f.Offends v}.ncard < Nat.card V →
        Renewed f K P r honest cast k g H a →
          (r.outcome P).Safe k a ∧ (r.outcome P).Live k a ∧
            ∀ v s C, (r.outcome P).Settled k a s → r.Confirms P v s C →
              ∀ n, (r.outcome P).GoodFrom a n → ∀ u, ∀ t ≤ n + 2, ∀ b ∈ (K u t).chains, ∀ p,
                f.final b = some p → OneChain C p.2

end Consensus.Layers.Today
end
