module
public import ConsensusLeanLayers.Optimistic.NodesLevel

@[expose] public section

/-! # Recovery of nodes that confirm early: the statement

`Combined/TodayCallsRecovery` with optimistic confirmation. The lock that renews the chain can be an
optimistic one of the same slot (`Optimistic/Recovery`). -/

namespace Consensus.Layers.Optimistic

open Chain TodayCalls

variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V}
  {x : Text V B} (r : TodayCalls.Run (nodes k c committee x))

/-- **The chain is renewed in slot `a`**, after a disturbance that ended before slot `g`. All but
`raised` is as in `TodayCalls.Run.Renewed`, with the good slots of this level. -/
structure NodesRenewed (g H a : Nat) : Prop where
  good : (outcome r).GoodFrom g a
  stayed : ∀ s, (∀ i, g ≤ i → i < s → (outcome r).good i) → ∀ v ∈ r.upTo s 4, ∀ i, g ≤ i → i < s →
    i ≤ a → v ∈ r.upTo i 5 ∨ v ∈ r.early (i + 1)
  old : ∀ v, ∀ b ∈ (r.state v (4 * g + 2)).known.chains, x.record.height b ≤ H
  /-- **By 3 delays into slot `a` a node holds a lock on a block above height `H`**, that is not
  expired. It may hold it in the middle of a step, between two calls, and it may be asleep. So an
  optimistic lock counts from the moment on in which it is written, whatever becomes of it. Later a
  lock could be one of slot `a + 1`, in which some have voted already. Or it has confirmed such a
  block early in slot `a`, as in `Renewed`. -/
  raised : (∃ v, ∃ t ≤ 4 * a + 3, ∃ i,
    ∃ L ∈ (nodes k c committee x).keeper.holds (r.within v t i).locks (t / 4),
      H < x.record.height L.block) ∨
    ∃ v, ∃ w ∈ (writes r).all v a, H < x.record.height w.block

/-- **The chain has recovered in slot `a`**, as `TodayCalls.Run.Recovered`: from there on it is safe
and live as long as the slots stay good, and finality stays with it. What is shown early is safe
too, and fast from the next slot on. -/
structure NodesRecovered (a : Nat) : Prop where
  safe : (outcome r).Safe 1 a
  live : (outcome r).Live 1 a
  quickSafe : (writes r).Safe (outcome r) 1 a
  quickLive : (writes r).Live (fun _ A => A.ncard) committee (outcome r) 1 (a + 1)
  final : ∀ v s C, (outcome r).Settled 1 a s → (outcome r).confirms v s C →
    ∀ n, (outcome r).GoodFrom a n → ∀ u, ∀ t ≤ 4 * n + 10, ∀ b ∈ (r.state u t).known.chains, ∀ p,
      x.record.final b = some p → OneChain C p.2

/-- **Recovery.** From the slot on in which the chain is renewed, it has recovered. The others are
few from slot `g` on, and nothing is asked of the votes before. -/
def NodesRecover (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (x : Text V B) (r : TodayCalls.Run (nodes k c committee x))
    (finals : V → Nat → Set (Nat × B)) (g H a : Nat),
    2 ≤ k → 2 ≤ c → x.Valid → r.Follows → Assumed r committee finals →
      3 * r.honestᶜ.ncard < 2 * Nat.card V →
        Chain.FewOthers (fun _ A => A.ncard) committee r.others g →
          3 * {v | x.record.Offends v}.ncard < Nat.card V → NodesRenewed r g H a →
            NodesRecovered r a

end Consensus.Layers.Optimistic
end
