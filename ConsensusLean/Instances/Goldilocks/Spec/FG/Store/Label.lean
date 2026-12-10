module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Sigma

@[expose] public section

/-! # Goldilocks FG store: the labels of FG calls

An FG call of a node with what it observes (the component calls are the cuts of a run;
claims C0.4, C0.5). `Spec/Node` records every FG call of a handler by its label;
the FG traces of `Spec/FG/Store` (FGStore part 2) use the same labels, so neither depends on
the other. -/

namespace Consensus.Goldilocks

/-- An FG call of the node, with what it observes: `fg_on_block(Σ, B)` and whether the FG
accepted `B` into `Σ.T`; `fg_on_attestation(Σ, a)`; `fg_attest(Σ, Λ, src)` and the attestation
it signed, `none` when the record refused. An `fg_on_block` that does not accept `B` into `Σ.T`
admits it to the dependency store `K` only, or refuses it with no write; either is a label
(`accepted := false`), and the store tells which. -/
inductive FGLabel (P : Params) (ACP : Type) where
  /-- `fg_on_block(Σ, B)`: accepted into `Σ.T`, or not (admitted to `K` only, or refused). -/
  | block (B : NodeBlock P ACP) (accepted : Bool)
  /-- `fg_on_attestation(Σ, a)`. -/
  | attestation (a : FG.Att P.n)
  /-- `fg_attest(Σ, Λ, src)` with the attestation it signed, if any. -/
  | attest (src : NodeBlock P ACP) (signed : Option (FG.Att P.n))

end Consensus.Goldilocks

end
