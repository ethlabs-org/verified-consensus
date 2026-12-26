module
public import ConsensusLeanTest.Layers.Combined.Today

@[expose] public section

/-! # Recovery of today's Goldilocks on paper: the statement

Good slots alone do not bring the chain back. Votes that honest validators cast in a disturbance can
be put on a chain that turns up later, and that chain can rule out a block confirmed in between.

What ends this is height. Old votes speak of the heights that were reached when they were cast. Once
an honest node is locked on a block above all of these heights, no old vote can take a chain past
that block, and all later votes extend it. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **The chain is renewed in slot `a`**, after a disturbance that ended before slot `g`. -/
structure Renewed (f : Record V B) (K : V → Nat → Known B) (P : Parts V B) (r : Run V B)
    (honest : Set V) (k g H a : Nat) : Prop where
  later : g + 2 * k ≤ a + 2
  good : (r.outcome P).GoodFrom g a
  /-- As long as the slots stay good, whoever votes was awake in all of them. -/
  stayed : ∀ s, (∀ i, g ≤ i → i < s → r.Good P.toCount i) →
    ∀ v ∈ r.voters s, ∀ i, g ≤ i → i < s → v ∈ r.awake i
  /-- **Above height `H` there are only new votes of honest validators.** They were cast as
  `Tied.signed` says, but not before the locks of slot `g + 2 * k - 2` are held. Then all locks from
  before slot `g` have expired, and so have those that rest on a slot before `g`. -/
  fresh : ∀ v t, ∀ b ∈ r.has v t, ∀ h T, H < h → ∀ u ∈ honest, (u, h, T) ∈ f.leaving b →
    ∃ t' < t, 4 * (g + 2 * k) ≤ t' + 6 ∧
      ((2 ≤ t' ∧ ∃ X ∈ P.holds r u ((t' - 2) / 4), T ≤ X) ∨ T ≤ (K u t').root)
  /-- **A node holds a lock on a block above height `H`.** This is so once an honest validator votes
  to leave height `H + 1`. -/
  raised : ∃ v, ∃ X ∈ P.holds r v a, H < f.height X

/-- **Recovery.** Once the chain is renewed, it is safe and live again after the usual delay, and
finality stays with what it confirms, also on chains that turn up later. Only committee members
vote, and fewer than a third of the validators may have offended. -/
def Recovers (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (g H a : Nat),
      let P := goldilocks k c committee rank fun v t => (K v t).limits f
      Runs k c committee rank r f justified K honest →
        (∀ s, r.voters s ∪ r.others s ⊆ committee s) →
          3 * {v | f.Offends v}.ncard < Nat.card V → Renewed f K P r honest k g H a →
            (r.outcome P).Safe k a ∧ (r.outcome P).Live k a ∧
              ∀ v s C, (r.outcome P).Settled k a s → r.Confirms P v s C →
                ∀ n, (r.outcome P).GoodFrom a n → ∀ u, ∀ t ≤ 4 * n + 10, ∀ b ∈ r.has u t, ∀ p,
                  f.final b = some p → OneChain C p.2

/-- **This happens after real trouble.** There is a run in which all slots from `g` on are good, and
a block is confirmed late enough for all old locks to have expired. In the next slot every node
confirms a block against it. Later the chain is renewed, so from there on this cannot happen. -/
def RenewalHappens : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (g H a : Nat),
    let P := goldilocks k c committee rank fun v t => (K v t).limits f
    2 ≤ k ∧ Runs k c committee rank r f justified K honest ∧
      (∀ s, r.voters s ∪ r.others s ⊆ committee s) ∧ 3 * {v | f.Offends v}.ncard < Nat.card V ∧
        Renewed f K P r honest k g H a ∧ (∀ i ≥ g, r.Good P.toCount i) ∧
          ∃ s C D, g + 2 * k ≤ s + 2 ∧ s + 1 < a ∧ ¬ OneChain C D ∧
            (∃ v ∈ r.awake s, r.Confirms P v s C) ∧ (r.awake (s + 1)).Nonempty ∧
              ∀ v ∈ r.awake (s + 1), r.Confirms P v (s + 1) D

end Consensus.Layers.Today
end
