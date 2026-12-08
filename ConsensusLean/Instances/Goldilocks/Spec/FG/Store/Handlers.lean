module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View

@[expose] public section

/-! # Goldilocks FG store: the handlers

fg.tex Figure "FG: handlers, finality caches and frame": `fg_on_attestation`,
`update_finality` and `fg_on_block`, with the dependency store `K` of the witnessed timeout.

`fg_on_block` has three outcomes. A block enters `K` (`keep`) when its root is new to `K`, its
parent and the witness of every gated row (`gated`: the timeouts at the parent state's height)
are in `K`, and its state transition succeeds, whatever `Σ.F` is; `keptσ` records its state. A
block entering `K` also enters `Σ.T` (`onBlock`) exactly when it extends `Σ.F`: then
`update_finality` runs and its attestations enter the pool. A block `onBlock` refuses (it does
not extend `Σ.F`, or another test fails) can still be written to `K` by `keep`, off `Σ.F`; only
when `keep` refuses too is there no write. `onBlock` returns the state after a `Σ.T` acceptance
and `none` otherwise; `keep` the state after a `K` admission (applied when `onBlock` is `none`).
`onBlock` also tests that the root is new to `Σ.T` and the parent is in `Σ.T`: on reachable
states these follow from the `K` tests (`Σ.T ⊆ K`, and a block of `K` that extends `Σ.F` is in
`Σ.T`).

Under today's chain rules a gated row names the parent chain's entry, a block of the parent's
chain and so in `K`: on reachable states the gate passes for every block whose state transition
from its kept parent succeeds (`Reachable.gate_kept`); it can name a missing root only for a
block whose transition fails, which both handlers refuse anyway.

This module holds only what the Challenge statements reach; `Store.Step` and `Reachable` are in
`Milestones/Spec/FG/Store/Handlers` (`docs/decisions.md`
§"Trusted surface and Challenge scope"). -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type}

/-- `fg_on_attestation(Σ, a)`: add `a` to the pool, one copy of each, in the order of first
acceptance. -/
def onAttestation (st : Store P ACP) (a : FG.Att P.n) : Store P ACP :=
  if a ∈ st.atts then st else { st with atts := st.atts ++ [a] }

/-- The attestations of a list, in order, through `fg_on_attestation`. -/
def addAtts (st : Store P ACP) (l : List (FG.Att P.n)) : Store P ACP := l.foldl onAttestation st

/-- The lexicographic order on `(height, root)` pairs. -/
def LexLt (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

open Classical in
/-- `update_finality(Σ, σ)`: raise `h_max` to `σ.h`; take `(σ.J, σ.h_j)` as `(Σ.J, Σ.h_j)` when
`Σ.F ⪯ σ.J` and it is lex-greater than `(Σ.h_j, Σ.J.root)`; then move `Σ.F` to `σ.F` when
`Σ.F ≺ σ.F ⪯ Σ.J` and `σ.F` has a viable descendant (each test reads the state after the
earlier writes). A root of `σ` that is not held names no block, so its test fails. -/
noncomputable def updateFinality (st : Store P ACP) (σ : FG.ChainState P.n) : Store P ACP :=
  let st₁ : Store P ACP := { st with hmax := max st.hmax σ.h }
  let st₂ : Store P ACP :=
    match st₁.blocks σ.J with
    | some X =>
        if st₁.Anc st₁.F X ∧ LexLt (st₁.hj, st₁.J.root) (σ.hj, σ.J) then
          { st₁ with J := X, hj := σ.hj }
        else st₁
    | none => st₁
  match st₂.blocks σ.F with
  | some X =>
      if st₂.Anc st₂.F X ∧ st₂.F ≠ X ∧ st₂.Anc X st₂.J ∧ st₂.HasViableDescendant X then
        { st₂ with F := X }
      else st₂
  | none => st₂

/-- The gate of the witnessed timeout for a block read against its parent's state `σ`: the roots
named by its timeouts at `σ`'s height (the witnesses of the progress-counting timeouts). -/
def gated {n : Nat} (σ : FG.ChainState n) (B : FG.FGBlock n) : List Nat :=
  (B.atts.filter fun a => a.timeout && decide (a.h = σ.h)).map FG.Att.T

open Classical in
/-- Admission to `K`: refuse (`none`) a block without a parent, whose root is kept, whose parent
is not kept, for which a root that the gate names is not kept, or whose state transition from its
parent's state (`keptσ`) fails; otherwise add `B` to `K` and its state to `keptσ`. Nothing else
is written. -/
noncomputable def keep (st : Store P ACP) (B : NodeBlock P ACP) : Option (Store P ACP) :=
  match B.parent with
  | none => none
  | some pr =>
      if (st.kept B.root).isSome ∨ (st.kept pr).isNone ∨
          ∃ w ∈ gated (st.keptσ pr) B.fgView, (st.kept w).isNone then
        none
      else
        match P.fg.stateTransition (st.keptσ pr) B.fgView with
        | none => none
        | some σ' =>
            some { st with kept := Function.update st.kept B.root (some B),
                           keptσ := Function.update st.keptσ B.root σ' }

open Classical in
/-- `fg_on_block(Σ, B)` when it accepts `B` into `Σ.T`: refuse (`none`) a block whose root is
held or kept, whose parent is not held or not kept, for which a root that the gate names is not
kept, that does not extend `Σ.F`, or whose state transition from the parent's state fails;
otherwise add `B` to `Σ.T` and `K` and `σ[B]` (to `Σ.σ` and `keptσ`), run `update_finality`,
then `fg_on_attestation` for each attestation of `B` in order. -/
noncomputable def onBlock (st : Store P ACP) (B : NodeBlock P ACP) : Option (Store P ACP) :=
  match B.parent with
  | none => none
  | some pr =>
      if (st.blocks B.root).isSome ∨ (st.blocks pr).isNone ∨
          ¬ Goldilocks.Anc (insert B st.tree) st.F B ∨ (st.kept B.root).isSome ∨
          (st.kept pr).isNone ∨ ∃ w ∈ gated (st.σ pr) B.fgView, (st.kept w).isNone then
        none
      else
        match P.fg.stateTransition (st.σ pr) B.fgView with
        | none => none
        | some σ' =>
            let st₁ : Store P ACP :=
              { st with blocks := Function.update st.blocks B.root (some B),
                        σ := Function.update st.σ B.root σ',
                        kept := Function.update st.kept B.root (some B),
                        keptσ := Function.update st.keptσ B.root σ' }
            some ((updateFinality st₁ σ').addAtts B.fgPayload)

end Consensus.Goldilocks.Store

end
