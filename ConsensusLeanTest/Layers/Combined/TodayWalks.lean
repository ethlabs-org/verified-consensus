module
public import ConsensusLeanTest.Layers.Combined.TodaySteps

@[expose] public section

/-! # Today's Goldilocks on paper, when a voter can walk twice

As `Combined/TodaySteps`, with the rule of the draft specification for a voter that misses the
proposal (`get_ac_vote_head`). The step of a slot can grow between the count of a proposer and that
of a voter. So a voter knows two steps for its vote: the one that it has when it votes, and the one
that it had before the freeze, 3 delays after the start of the slot before.

* **First walk**: with the step that it has now. If a proposal sits on the head, this is its vote.
* **Second walk**: if none does, it gives up locks and walks again with the step from before the
  freeze. If a proposal sits on this head, it votes for that one, and keeps the locks of this walk.
* Else it stays with the first walk.

**A run with this rule is a run of `TodaySteps`**, in which the step of a vote is the one of the
walk that the voter took. So safety, outages and finality need nothing new. What changes is
progress: it no longer asks that all voters count as the proposer did, only that the step of the
proposer is one of the two of each voter. -/

namespace Consensus.Layers.TodayWalks

open Chain Finality Framed ValidatorSet TodaySteps

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-! ## The rule -/

open Classical in
/-- The same steps, but node `v` votes in slot `s + 1` by step `e`. -/
noncomputable def voting (τ : Steps V) (v : V) (s e : Nat) : Steps V :=
  { τ with step := fun u i t => if u = v ∧ i = s ∧ t = 4 * s + 5 then e else τ.step u i t }

/-- **The walk by step `e` reaches a proposal**: one sits on the head that node `v` finds. -/
def Reaches (τ : Steps V) (k c : Nat) (committee : Nat → Set V) (rank : B → Nat)
    (Φ : V → Nat → Limits B) (r : Run V B) (v : V) (s e : Nat) : Prop :=
  let P := goldilocks (voting τ v s e) k c committee rank Φ r.domain 0
  ∃ H, r.Head P v s (r.view P.ballot v s) H ∧ ∃ Q ∈ r.open P v s, Q.parent = H

/-- **Walking twice.** `σ` is what the nodes know, and `τ` what they use. They differ only in the
step of a vote. -/
structure Twice (σ τ : Steps V) (k c : Nat) (committee : Nat → Set V) (rank : B → Nat)
    (Φ : V → Nat → Limits B) (r : Run V B) : Prop where
  weigh : τ.weigh = σ.weigh
  settled : τ.settled = σ.settled
  same : ∀ v s t, t ≠ 4 * s + 5 → τ.step v s t = σ.step v s t
  /-- The second walk counts only if it reaches a proposal and the first one does not. -/
  second : ∀ s, ∀ v ∈ r.up s 5,
    let now := σ.step v s (4 * s + 5)
    let before := σ.step v s (4 * s + 3)
    let Reach := Reaches τ k c committee rank Φ r v s
    (¬ Reach now ∧ Reach before → τ.step v s (4 * s + 5) = before) ∧
      (¬ (¬ Reach now ∧ Reach before) → τ.step v s (4 * s + 5) = now)

/-! ## The claims -/

/-- **The outcome**: that of `TodaySteps`, with the weaker condition for progress. -/
noncomputable def outcome (σ τ : Steps V) (k c : Nat) (committee : Nat → Set V) (rank : B → Nat)
    (Φ : V → Nat → Limits B) (r : Run V B) : Outcome V B :=
  { TodaySteps.outcome τ k c committee rank Φ r.domain r with
    onlyLeader := fun s p Q => r.OnlyLeader s p Q ∧ ∀ v ∈ r.up s 5,
      σ.step p s (4 * s + 4) = σ.step v s (4 * s + 3) ∨
        σ.step p s (4 * s + 4) = σ.step v s (4 * s + 5) }

/-- **What is claimed**: the same as in `TodaySteps.Claims`, about this outcome. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (σ τ : Steps V) (sets : B → Set (V → Nat)) (committee : Nat → Set V) (rank : B → Nat)
    (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (honest : Set V), let Φ := fun v t => (K v t).limits f
      Runs τ k c committee rank sets r f justified K honest → Twice σ τ k c committee rank Φ r →
        Guarantees f K (goldilocks τ k c committee rank Φ r.domain 0) r k
          (outages := FewOthers τ committee r) (frozen := True)
          (few := TodayWeights.Overlap f sets ∧ TodayWeights.FewOffend f sets)
          (o := outcome σ τ k c committee rank Φ r)

/-! ## What messages give

`ByBlocks` says how the draft specification sets the steps. If what a node knows of dynasties also
reaches the others in time, two conditions about steps follow. Then nothing is left to assume about
how far nodes are apart. -/

/-- **Dynasties spread within one delay**, from 2 delays after the start of slot `s` until it is
counted: what one node knows, all awake nodes know a delay later. They know a dynasty by a block
that is in it, and a slot is in a dynasty by the earliest start that they know. In a good slot this
is true if nodes pass on such blocks also when their root is against them. A proposer that signs two
blocks for a slot must not keep one of them from some nodes. -/
def Spread (σ : Steps V) (high : V → (time : Nat) → Nat) (r : Run V B) (s : Nat) : Prop :=
  ∀ d, 2 ≤ d → d ≤ 5 → ∀ v ∈ r.up s d, ∀ w ∈ r.up s (d + 1),
    high v (4 * s + d) ≤ high w (4 * s + (d + 1)) ∧
      σ.step v s (4 * s + d) ≤ σ.step w s (4 * s + (d + 1))

/-- **Nodes are then at most one step apart**, for both walks of a voter. The reason is that a node
that did not know its dynasty at the start of the slot skips the slot. -/
def CloseByMessages : Prop := ∀ (V B : Type) (σ : Steps V) (high : V → Nat → Nat) (r : Run V B)
  (s : Nat), (∀ d d', d ≤ d' → r.up s d' ⊆ r.up s d) → ByBlocks σ high → Spread σ high r s →
    ∀ v ∈ σ.counters r s, ∀ w ∈ r.up s 5, ∀ t, 4 * s + 3 ≤ t → t ≤ 4 * s + 5 →
      σ.step w s t ∈ σ.checks v s

/-- **The step of the proposer is then one of the two of the voter**, unless the voter moved by more
than one step since the freeze. -/
def OneOfTwo : Prop := ∀ (V B : Type) (σ : Steps V) (high : V → Nat → Nat) (r : Run V B) (s : Nat),
  (∀ d d', d ≤ d' → r.up s d' ⊆ r.up s d) → Spread σ high r s → ∀ p ∈ r.up s 4, ∀ v ∈ r.up s 5,
    σ.step v s (4 * s + 5) ≤ σ.step v s (4 * s + 3) + 1 →
      σ.step p s (4 * s + 4) = σ.step v s (4 * s + 3) ∨
        σ.step p s (4 * s + 4) = σ.step v s (4 * s + 5)

end Consensus.Layers.TodayWalks
end
