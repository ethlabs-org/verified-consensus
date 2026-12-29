module
public import ConsensusLeanLayers.Combined.TodayBacked
public import ConsensusLeanLayers.Finality.ByChain
public import ConsensusLeanLayers.ValidatorSet.Level

@[expose] public section

/-! # The conditions of a changing set are met by a run

`Combined/TodayBacked` asks for more than one thing at once, so it needs a run that has it all. In
this one the set changes, and that matters: the claims about a fixed set do not apply to it. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

/-- **Validator `u` leaves, turns faulty, and what it voted for becomes final.** Block `T` is
justified on chain `b₁`, right after `a₁`, and no votes were enough for this without `u`. From `b₁`
on `u` has no weight. It is still honest at time `t`, when a node has `b₁`, and faulty one delay
later. On chain `b₂`, above `b₁`, block `T` is final. -/
structure LeavesAndFails {V B : Type} [PartialOrder B] (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (honest : (time : Nat) → Set V) (sets : B → Set (V → Nat))
    (u : V) (t h : Nat) (T a₁ b₁ b₂ : B) : Prop where
  next : a₁ ⋖ b₁
  first : justified b₁ = some (h, T)
  needed : ∀ S, ValidatorSet.twoThirdsOfEach sets a₁ S → u ∈ S
  gone : ∀ a ≥ b₁, ∀ w ∈ sets a, w u = 0
  known : ∃ v, b₁ ∈ r.has v t
  before : u ∈ honest t
  after : u ∉ honest (t + 1)
  above : b₁ ≤ b₂
  final : f.final b₂ = some (h, T)

/-- **This happens**: a run meets the conditions of `BackedRecovers` and `BackedFinalityGrows`, with
one leader after the other, for the rule that its chains give. Each block has the validator sets
that test the next one, and two thirds of the weight in each of them are enough. A validator leaves
and turns faulty. It then votes against what it voted to finalize, and so a third of all validators
has offended. That is too many for the claims about a fixed set. Both claims ask for `f.Binds`,
which follows from `Sole` (`Rules.binds_of`).

This is a run on paper. For the engine see the certified `Dynamic.ChangesOccur`: there validators
exit on runs of today's protocol. -/
def ChangeHappens : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : (time : Nat) → Set V)
  (e : FinalityRun V B) (sets : B → Set (V → Nat)) (g H a m : Nat),
    let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
    let o := r.outcome P
    let tested := ValidatorSet.twoThirdsOfEach sets
    2 ≤ k ∧ 2 ≤ c ∧ 2 ≤ m ∧ 2 * m ≤ e.timeout ∧ 6 + e.wait + e.way ≤ 4 * m ∧ 7 + e.wait ≤ 4 * m ∧
      1 ≤ e.way ∧ 1 ≤ H ∧ BackedRuns k c committee rank r f justified K (f.byChain tested) ∧
        (∀ z, BackedGrowing committee (signerLocks k c committee rank f K r) r f justified K honest
          e (f.byChain tested) tested g z) ∧
        Renewed f P r g H a ∧ (∀ s ≥ g, o.good s ∧ ∃ p Q, o.onlyLeader s p Q) ∧
          f.Sole justified (f.byChain tested) ∧ Nat.card V ≤ 3 * {v | f.Offends v}.ncard ∧
            ∃ u t h T a₁ b₁ b₂, LeavesAndFails r f justified honest sets u t h T a₁ b₁ b₂

end Consensus.Layers.Today
end
