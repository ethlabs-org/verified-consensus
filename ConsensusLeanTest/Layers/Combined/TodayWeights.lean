module
public import ConsensusLeanTest.Layers.Combined.Today
public import ConsensusLeanTest.Layers.ValidatorSet.Level

@[expose] public section

/-! # Today's Goldilocks on paper, with weights

The rules are those of `Combined/Today`. What changes is how votes are counted.

* **In the chain** validator `v` weighs `w s v` in slot `s`, the same at all nodes. Every count is
  by weight: results, the head, fast locks, and the locks that a node gives up.
* **For finality** the chain that is voted on gives the weights. `sets T` are the weightings that
  decide the votes for block `T`. Votes are enough if they have two thirds of the weight in each
  (`ValidatorSet.twoThirdsOfEach`). With one fixed weighting for all chains, `sets T` has just this
  one.

The two parts need not use the same weights.

Two branches can have different weights. Only two claims ask anything of that (`Overlap`): that
offenders weigh a third if finality conflicts, and that there is always a head and progress. Safety,
survival of an outage, and agreement of finality with the output need only that no votes are enough
without an honest one (`Runs.enough`). This is asked of each block alone.

Left out: optimistic locks, recovery, what users see, and weights that differ between nodes. -/

namespace Consensus.Layers.TodayWeights

open Chain Finality Framed ValidatorSet

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **The protocol of the chain**: that of `Today.goldilocks`, counted by weight. -/
noncomputable def goldilocks (k c : Nat) (w : Nat → V → Nat) (committee : Nat → Set V)
    (rank : B → Nat) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) : Parts V B :=
  let size := fun s => weight (w s)
  (byWalkIn size rank Φ dom).with ((Today.locks size committee k c).within Φ) twoProposals

/-- The others weigh less than half of the committee in every slot. -/
def FewOthers (w : Nat → V → Nat) (committee : Nat → Set V) (r : Run V B) : Prop :=
  ∀ s, 2 * weight (w s) (r.others s) < weight (w s) (committee s)

/-! ## Finality -/

omit [OrderBot B] in
/-- **No dispute below height `h`**: whatever is finalized at a lower height, no chain has left that
height with another block. -/
def Undisputed (f : Record V B) (enough : B → Set V → Prop) (h : Nat) : Prop :=
  ∀ i < h, ∀ b b' T T', f.final b = some (i, T) →
    Record.Passed enough (f.leaving b') (i, T') → T = T'

omit [OrderBot B] in
/-- **What has to hold between branches**: two blocks with which chains leave one height have a
weighting in common, as long as nothing was disputed at a lower height. This is
`ValidatorSet.Overlap`, but it asks nothing after a dispute. By then the offence is there, and
weights that follow finality may differ. -/
def Overlap (f : Record V B) (sets : B → Set (V → Nat)) : Prop := ∀ b b' h T T',
  Undisputed f (twoThirdsOfEach sets) h →
    Record.Passed (twoThirdsOfEach sets) (f.leaving b) (h, T) →
      Record.Passed (twoThirdsOfEach sets) (f.leaving b') (h, T') → (sets T ∩ sets T').Nonempty

omit [OrderBot B] in
/-- **Few offenders**: less than a third in each weighting that decides any block. -/
def FewOffend (f : Record V B) (sets : B → Set (V → Nat)) : Prop :=
  ∀ T, ∀ u ∈ sets T, 3 * weight u {v | f.Offends v} < weight u Set.univ

/-- **Accountable safety**: if two finalized blocks are not on one chain, a third of the weight has
committed the offence, in a weighting that decided. -/
def Accountable (V B : Type) [PartialOrder B] : Prop :=
  ∀ (f : Record V B) (sets : B → Set (V → Nat)), f.Rules (twoThirdsOfEach sets) →
    Overlap f sets → f.Conflict → ¬ FewOffend f sets

/-! ## Both together -/

/-- **A run of the level**: the rules of the chain, of finality, and of what nodes know. For each
block, the honest validators weigh more than a third in one of its weightings. So no votes are
enough without an honest one. -/
structure Runs (k c : Nat) (w : Nat → V → Nat) (sets : B → Set (V → Nat)) (committee : Nat → Set V)
    (rank : B → Nat) (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B))
    (K : V → Nat → Known B) (honest : Set V) : Prop where
  ranks : rank.Injective
  chain : r.Follows (goldilocks k c w committee rank (fun v t => (K v t).limits f) r.domain)
  finality : f.Rules (twoThirdsOfEach sets)
  tied : Tied f justified K
    ((goldilocks k c w committee rank (fun v t => (K v t).limits f) r.domain).locked r) r honest
    (enough := twoThirdsOfEach sets)
  enough : ∀ T, (sets T).Nonempty → ∃ u ∈ sets T, 3 * weight u honestᶜ < 2 * weight u Set.univ

/-- **What is claimed**: the same as in `Today.Claims`. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (w : Nat → V → Nat) (sets : B → Set (V → Nat)) (committee : Nat → Set V) (rank : B → Nat)
    (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (honest : Set V), Runs k c w sets committee rank r f justified K honest →
      Guarantees f K (goldilocks k c w committee rank (fun v t => (K v t).limits f) r.domain) r k
        (outages := FewOthers w committee r) (frozen := True)
        (few := Overlap f sets ∧ FewOffend f sets)

end Consensus.Layers.TodayWeights
end
