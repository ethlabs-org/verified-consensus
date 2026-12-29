module
public import ConsensusLeanLayers.Framed.Level

@[expose] public section

/-! # The chain and finality for any quorum rule

`Framed.Tied` speaks of a fixed set of honest validators, more than a third by number. If validators
come and go this does not work: those who signed for an old block may all be faulty by the end. This
file has the same rules for any quorum rule, and also if the chain that is voted on gives it. A
reader who has a fixed set of validators in mind does not need it.

**What the proofs use of the honest validators is one vote.** Whenever enough votes decided on a
block, one of them was honest, and it was for a block below a lock or a root (`Backed`). Of the
offenders they use only that finality does not rule itself out (`Record.Binds`). Neither is a
premise of a claim about a fixed set: there both are proved from the numbers (`Tied.toBacked`,
`Record.Rules.binds`). -/

namespace Consensus.Layers

open Chain Finality

variable {V B : Type} [PartialOrder B]

/-- **Enough votes on chain `b` decided on the pair `p`**, a height and a block of the chain: with
them the chain left the height, or it justified or finalized the pair. -/
def Finality.Record.Decided (f : Record V B) (justified : B → Option (Nat × B))
    (enough : B → Set V → Prop) (b : B) (p : Nat × B) : Prop :=
  p.2 ≤ b ∧ Record.Passed enough (f.leaving b) p ∧
    (f.height p.2 = p.1 ∧ p.1 < f.height b ∨ justified b = some p ∨ f.final b = some p)

/-- **Finality does not rule itself out**: a chain that has passed the height at which a block is
finalized has this block, which is of this height. This is a conclusion about finality, from a bound
on the offenders. -/
def Finality.Record.Binds (f : Record V B) : Prop :=
  ∀ b b' h T, f.final b = some (h, T) → h < f.height b' → T ≤ b' ∧ f.height T = h

/-- **Where a block is finalized, no chain decided on another block of its height.** This says more
than `Binds` (`Rules.binds_of`), since a chain that justified a height need not have left it. -/
def Finality.Record.Sole (f : Record V B) (justified : B → Option (Nat × B))
    (enough : B → Set V → Prop) : Prop :=
  ∀ b b' h T T', f.final b = some (h, T) → f.Decided justified enough b' (h, T') → T = T'

/-- What a chain finalized, enough votes decided on. -/
theorem Finality.Record.Rules.decided {f : Record V B} {justified : B → Option (Nat × B)}
    {enough : B → Set V → Prop} (hf : f.Rules enough) {b : B} {p : Nat × B}
    (hp : f.final b = some p) : f.Decided justified enough b p :=
  let ⟨_, _, h3, h4, _⟩ := hf.finalize b p.1 p.2 hp
  ⟨h3, h4, .inr (.inr hp)⟩

/-- Enough votes decided on a block of each height that a chain left. -/
theorem Finality.Record.Rules.left {f : Record V B} {justified : B → Option (Nat × B)}
    {enough : B → Set V → Prop} (hf : f.Rules enough) {b : B} {h : Nat} (h1 : 1 ≤ h)
    (h2 : h < f.height b) : ∃ T, f.height T = h ∧ f.Decided justified enough b (h, T) :=
  let ⟨T, h3, h4, h5⟩ := hf.leave b h h1 h2
  ⟨T, h4, h3, h5, .inl ⟨h4, h2⟩⟩

/-- If no chain decided on another block than the one that is finalized, finality does not rule
itself out. -/
theorem Finality.Record.Rules.binds_of {f : Record V B} {justified : B → Option (Nat × B)}
    {enough : B → Set V → Prop} (hf : f.Rules enough) (hd : f.Sole justified enough) :
    f.Binds := by
  intro b b' h T hT hh
  obtain ⟨T', h1, h2⟩ := hf.left (justified := justified) (hf.finalize b h T hT).1 hh
  exact hd b b' h T T' hT h2 ▸ ⟨h2.1, h1⟩

namespace Framed

variable [OrderBot B]

/-- **The rules of what nodes know, for any quorum rule.** They are those of `Tied`, where nobody is
taken for honest, and one more: before a node has a chain on which enough votes decided on a block,
somebody held a lock on this block or above it, or had a root there. -/
structure Backed (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (locked : V → (time : Nat) → B → Prop) (r : Run V B) (enough : B → Set V → Prop) : Prop
    extends Tied f justified K locked r ∅ enough where
  backed : ∀ v t, ∀ b ∈ r.has v t, ∀ p, f.Decided justified enough b p →
    ∃ t' < t, ∃ w, locked w t' p.2 ∨ p.2 ≤ (K w t').root

/-- Enough votes decided on what a chain justified. -/
theorem Tied.decided {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B}
    {locked : V → Nat → B → Prop} {r : Run V B} {honest : Set V} {enough : B → Set V → Prop}
    (h : Tied f justified K locked r honest enough) {b : B} {p : Nat × B}
    (hp : justified b = some p) : f.Decided justified enough b p :=
  let ⟨h1, _, h2⟩ := h.justifies b p.1 p.2 hp
  ⟨h1, h2, .inr (.inl hp)⟩

/-- If no votes are enough without an honest one, the rules for honest validators give this. -/
theorem Tied.toBacked {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B}
    {locked : V → Nat → B → Prop} {r : Run V B} {honest : Set V} {enough : B → Set V → Prop}
    (h : Tied f justified K locked r honest enough)
    (hq : ∀ T S, enough T S → (S ∩ honest).Nonempty) : Backed f justified K locked r enough :=
  { h with
    signed := fun _ _ _ _ _ _ _ hu => hu.elim
    backed := fun v t b hb p hp =>
      let ⟨u, hu, hh⟩ := hq _ _ hp.2.1
      h.signed v t b hb p.1 p.2 u hh hu }

end Framed

end Consensus.Layers
end
