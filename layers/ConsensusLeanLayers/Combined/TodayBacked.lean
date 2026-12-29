module
public import ConsensusLeanLayers.Combined.TodayFinality
public import ConsensusLeanLayers.Framed.Glue

@[expose] public section

/-! # Today's Goldilocks on paper for any quorum rule

`Combined/Today` and `Combined/TodayRecovery` count finality votes by number, among a fixed set of
validators. Here is the same level for any quorum rule (`Framed/Backed`), such as one that a chain
gives and changes. The available chain keeps its committees, and nothing in it changes.

All claims are proved, and those for a fixed set follow (`Runs.toBacked`, `Growing.toBacked`).

**The certified theorems about changing sets rest on this level** (`Slots/ChangingGoldilocksProof`,
`Slots/ChangingEpbsProof`). There a chain gives the rule (`Record.byChain`), and the links prove
that it has what is asked here: `Backed.backed`, `Record.Binds`, and `first` and `most` of
`BackedGrowing`. In an engine the rule to count with (`tested`) is `Slots.quorumOn` at the parent of
the block that counts. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **A run of the level for any quorum rule.** -/
structure BackedRuns (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B)
    (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (enough : B → Set V → Prop) : Prop where
  ranks : rank.Injective
  chain : r.Follows (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain)
  finality : f.Rules enough
  tied : Backed f justified K
    ((goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain).locked r) r enough

/-- **A run with a fixed set is one of these**, if more than a third of it is honest. -/
theorem Runs.toBacked [Finite V] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat}
    {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B}
    {honest : Set V} (h : Runs k c committee rank r f justified K honest) :
    BackedRuns k c committee rank r f justified K (twoThirds V B) :=
  ⟨h.ranks, h.chain, h.finality, h.tied.toBacked (honest_votes h.enough)⟩

/-- **`Claims` for any quorum rule.** -/
def BackedClaims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (enough : B → Set V → Prop),
      BackedRuns k c committee rank r f justified K enough →
        Guarantees f K (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain) r k
          (outages := FewOthers committee r) (frozen := True) (few := f.Binds)

/-- **`Recovers` for any quorum rule.** -/
def BackedRecovers (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (enough : B → Set V → Prop)
    (g H a : Nat),
      let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
      BackedRuns k c committee rank r f justified K enough →
        (∀ s, r.voters s ∪ r.others s ⊆ committee s) → f.Binds → Renewed f P r g H a →
          Recovered f P r a

/-! ## Finality keeps growing -/

/-- **`Growing` for any quorum rule.** Who is honest can change with time: in one window of finality
validators may leave the set, and turn faulty before the window ends. -/
structure BackedGrowing (committee : Nat → Set V) (locks : SignerLocks V B) (r : Run V B)
    (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (honest : (time : Nat) → Set V) (e : FinalityRun V B) (enough tested : B → Set V → Prop)
    (g z : Nat) : Prop where
  members : ∀ s, r.voters s ∪ r.others s ⊆ committee s
  half : ∀ s ≥ g, 4 * s + 2 ≤ z → (committee s).ncard < 2 * (r.voters s).ncard
  /-- Somebody counts each slot. -/
  counted : ∀ s ≥ g, 4 * s + 6 ≤ z → (r.awake s).Nonempty
  less : ∀ t t', t ≤ t' → honest t' ⊆ honest t
  /-- **When enough votes decide, one is honest**, and it was signed before. -/
  first : ∀ v t, ∀ b ∈ r.has v t, ∀ p, f.Decided justified enough b p →
    ∃ t' < t, ∃ u ∈ honest t', ∃ x ∈ e.sends u t', x.height = p.1 ∧ x.block = p.2
  /-- **When a leader proposes, those then honest are enough** for the chain that it extends. -/
  most : ∀ s, 4 * (s + 1) ≤ z → ∀ p Q, (p, Q) ∈ r.leaders (s + 1) →
    ∀ S, honest (4 * (s + 1)) ⊆ S → tested Q.parent S
  slots : ∀ s p Q, (p, Q) ∈ r.leaders (s + 1) → e.slot Q.block = s + 1
  moves : Moves f justified e tested
  signing : Signing committee locks r f justified K honest e (4 * g) z
  newest : ∀ v t, ∀ b ∈ r.has v t, ∀ p, f.final b = some p → p.2 ≤ (K v t).root

/-- **`FinalityGrows` for any quorum rule.** -/
def BackedFinalityGrows (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : (time : Nat) → Set V)
    (e : FinalityRun V B) (enough tested : B → Set V → Prop) (g H a z : Nat),
      let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
      BackedRuns k c committee rank r f justified K enough → f.Binds →
        BackedGrowing committee (signerLocks k c committee rank f K r) r f justified K honest e
          enough tested g z →
            Renewed f P r g H a → Finalizes (r.outcome P) r f K e g a z

end Consensus.Layers.Today
end
