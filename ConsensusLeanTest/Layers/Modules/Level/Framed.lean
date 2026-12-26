module
public import ConsensusLeanTest.Layers.Modules.Level.Final
public import ConsensusLeanTest.Layers.Modules.Feature.Frames

@[expose] public noncomputable section

/-! # Goldilocks on paper, where finality and the chain limit each other -/

namespace Consensus.Layers.Modules.Framed

variable {V B : Type} [PartialOrder B] [OrderBot B] (k : Nat)

/-- The design: slow locks, every validator counts once, and the limits `F`. -/
def design (F : Frames V B) : Design V B := .framed F (fun _ => Set.ncard) (slow k)

/-- A run of the chain with the limits that finality `f` gives to nodes that know `K` of it. -/
structure Run (f : Finality V B) (K : Known V B) where
  led : Led (design k (K.frames f))
  honest : Set V
  tied : K.Rules f led.chain honest

/-- **The claims**: those of `Level/Final`, but without recovery. After a period in which not all
slots were good, honest votes to leave a height may exist for two blocks that are not on one chain,
and a chain with the votes for one of them can turn up later and rule out what nodes confirm.
`layers/limits.py` checks such a run. -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k : Nat), 2 ≤ k →
  ∀ (f : Finality V B) (K : Known V B), f.Rules →
    let D : Design V B := design k (K.frames f)
    Meets (finalSystem (fun r : Run k f K => r.led.chain) fun _ => f)
        (finalTerms (fun r : Run k f K => r.led.chain) (fun _ => f)
          (((calmTerms _ (fromStart D)).and (dueTerms _ fun r => r.led.Due (fromStart D))).and
            (outageTerms D _ k k))) ∧
      ∀ r : Run k f K, f.Agrees D k k r.led.chain ∧
        /- A node has a head to vote for, if blocks have finitely many ancestors and fewer than a
        third of the validators committed the offence. -/
        ((∀ X : B, {Y | Y ≤ X}.Finite) → 3 * {v | f.Offends v}.ncard < Nat.card V →
          ∀ v s votes, ∃ H, D.head r.led.chain v s votes H)

end Consensus.Layers.Modules.Framed
end
