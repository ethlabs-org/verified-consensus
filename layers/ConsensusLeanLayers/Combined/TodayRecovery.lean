module
public import ConsensusLeanLayers.Combined.Today

@[expose] public section

/-! # Recovery of today's Goldilocks on paper: the statement

Good slots alone do not bring the chain back. Votes that honest validators cast in a disturbance can
be put on a chain that turns up later, and that chain can rule out a block confirmed in between.

What ends this is height. An honest validator votes for finality only with a block below a lock or
its root, and a node locks only a block that it has. So if no node had a block above some height
when the good slots began, all honest votes above this height are from good slots. Once a node is
locked on a block above it, no old vote can take a chain past that block, and all later votes extend
it. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **A disturbance is over by slot `g`**, and no node had a block above height `H` then. `free`
says in which slots a node may sleep. If nothing is said, in none. -/
structure Before (r : Run V B) (f : Record V B) (o : Outcome V B) (g H : Nat)
    (free : Nat → Prop := fun _ => False) : Prop where
  /-- As long as the slots stay good, whoever is awake now was awake for every vote since `g`. This
  is asked of all awake nodes, and not only of voters: a node that slept while the block of
  `Renewed.raised` got its lock may still hold a lock against it, and that would stop its output. A
  node may miss the count that comes after its vote. The slots of `free` are left out. -/
  stayed : ∀ s, (∀ i, g ≤ i → i < s → o.good i) →
    ∀ v ∈ r.up s 4, ∀ i, g ≤ i → i < s → v ∈ r.up i 5 ∨ free i
  /-- When the votes of slot `g` have arrived, no node has a block above height `H`. -/
  old : ∀ v, ∀ b ∈ r.has v (4 * g + 2), f.height b ≤ H

/-- **The chain is renewed in slot `a`**, after a disturbance that ended before slot `g`. Later a
node may sleep and come back: all locks written since the renewal are on one chain, and those from
before it gave up while it was awake. -/
structure Renewed (f : Record V B) (P : Parts V B) (r : Run V B) (g H a : Nat)
    (o : Outcome V B := r.outcome P) : Prop extends Before r f o g H (fun i => a < i) where
  good : o.GoodFrom g a
  /-- **In slot `a` a node holds a lock on a block above height `H`.** This is so once an honest
  validator votes to leave height `H + 1`. -/
  raised : ∃ v, ∃ X ∈ P.holds r v a, H < f.height X

omit [PartialOrder B] [OrderBot B] in
/-- More slots may be free. -/
theorem Before.mono {r : Run V B} {f : Record V B} {o : Outcome V B} {g H : Nat}
    {free free' : Nat → Prop} (h : Before r f o g H free) (hf : ∀ i, free i → free' i) :
    Before r f o g H free' :=
  ⟨fun s hs v hv i h1 h2 => (h.stayed s hs v hv i h1 h2).imp_right (hf i), h.old⟩

/-- **From slot `a` on the chain is safe and live again**, and finality stays with what it confirms,
also on chains that turn up later.

The 1 stands where other claims have the time for which a lock binds. It means that nobody waits
for old locks to expire: `Settled 1 a s` says only that the slots from `a` to `s` are good. -/
structure Recovered (f : Record V B) (P : Parts V B) (r : Run V B) (a : Nat)
    (o : Outcome V B := r.outcome P) : Prop where
  safe : o.Safe 1 a
  live : o.Live 1 a
  final : ∀ v s C, o.Settled 1 a s → o.confirms v s C → ∀ n, o.GoodFrom a n → ∀ u,
    ∀ t ≤ 4 * n + 10, ∀ b ∈ r.has u t, ∀ p, f.final b = some p → OneChain C p.2

/-- **Recovery**: once the chain is renewed, all this holds. Only committee members vote, and fewer
than a third of the validators may have offended. -/
def Recovers (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (g H a : Nat),
      let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
      Runs k c committee rank r f justified K honest →
        (∀ s, r.voters s ∪ r.others s ⊆ committee s) →
          3 * {v | f.Offends v}.ncard < Nat.card V → Renewed f P r g H a → Recovered f P r a

/-- **This happens after real trouble.** There is a run in which all slots from `g` on are good, and
a block is confirmed late enough for all old locks to have expired. In the next slot every node
confirms a block against it. Later the chain is renewed, so from there on this cannot happen. -/
def RenewalHappens : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (g H a : Nat),
    let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
    2 ≤ k ∧ Runs k c committee rank r f justified K honest ∧
      (∀ s, r.voters s ∪ r.others s ⊆ committee s) ∧ 3 * {v | f.Offends v}.ncard < Nat.card V ∧
        Renewed f P r g H a ∧ (∀ i ≥ g, r.Good P.toCount i) ∧
          ∃ s C D, g + 2 * k ≤ s + 2 ∧ s + 1 < a ∧ ¬ OneChain C D ∧
            (∃ v ∈ r.awake s, r.Confirms P v s C) ∧ (r.awake (s + 1)).Nonempty ∧
              ∀ v ∈ r.awake (s + 1), r.Confirms P v (s + 1) D

end Consensus.Layers.Today
end
