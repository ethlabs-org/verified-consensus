module
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Attestation

@[expose] public section

/-! # Goldilocks FG: attestations, chain state and the state transition

The finality gadget of the Goldilocks spec as pure functions of a chain
(`specs/goldilocks/tex/shared/fg.tex` §"Attestations and chain state",
Figure "FG: state transition"). Blocks are seen through
`FGBlock`: their root, slot, proposer, attestations and input; the instance computes the
root as the digest of the block, and a chain lists the blocks from genesis, so the
parent links are implicit. Validators are `Fin n`. Which signers are a quorum is a parameter, the
quorum rule (`FGParams.quorum`); the stock rule asks for `q = ⌈2n/3⌉` signers.

A chain is a list of blocks, oldest first, genesis implicit before the first.

This module holds only what the Challenge statements reach; the chain state of a whole chain
(`FGParams.chainState`) and its roots and attestations are in `Milestones/Spec/FG/State`
(`docs/decisions.md` §"Trusted surface and Challenge scope"). -/

namespace Consensus.Goldilocks.FG

/-- The FG parameters: `n ≥ 1` validators, the timeout delay `δt` in slots, the
genesis root and the quorum rule. The proposer schedule is not runtime data. -/
structure FGParams where
  /-- The number of validators. -/
  n : Nat
  hn : 1 ≤ n
  /-- The timeout delay in slots. -/
  δt : Nat
  /-- The root of genesis. -/
  genesis : Nat
  /-- The quorum rule, read by every quorum test of the transition. -/
  quorum : QuorumRule n := .stock n hn

/-- The chain state `σ = (L, s, h, T_h, target, progress, fin, J, h_j, F, h_F)` of fg.tex, with
blocks named by root; `ThSlot` is the slot of `T_h` (the timeout arm reads it). -/
structure ChainState (n : Nat) where
  /-- The latest block. -/
  L : Nat
  /-- The slot of `L`. -/
  s : Nat
  /-- The current height. -/
  h : Nat
  /-- The block that brought the chain into height `h`. -/
  Th : Nat
  /-- The slot of `Th`. -/
  ThSlot : Nat
  /-- `Q_target`. -/
  target : Finset (Fin n)
  /-- `Q_prog`. -/
  prog : Finset (Fin n)
  /-- `Q_fin`: the counted votes to finalize the latest justification. -/
  fin : Finset (Fin n)
  /-- The latest justification. -/
  J : Nat
  /-- Its height. -/
  hj : Nat
  /-- The latest finalization. -/
  F : Nat
  /-- Its height. -/
  hF : Nat
  /-- The chain itself, oldest block first, genesis excluded, up to `L`. Only the quorum rule reads
  it, for the tests of the next block. -/
  chain : List (FGBlock n)

namespace ChainState

variable {n : Nat}

/-- The initial chain state (genesis): height `1`, everything at genesis, no bits. -/
def init (gp : FGParams) : ChainState gp.n where
  L := gp.genesis
  s := 0
  h := 1
  Th := gp.genesis
  ThSlot := 0
  target := ∅
  prog := ∅
  fin := ∅
  J := gp.genesis
  hj := 0
  F := gp.genesis
  hF := 0
  chain := []

/-- The height has its *previous height justified* (`previous_height_justified`): the chain
entered it by justifying its predecessor. -/
def previousHeightJustified (σ : ChainState n) : Prop := 0 < σ.hj ∧ σ.hj + 1 = σ.h

instance (σ : ChainState n) : Decidable σ.previousHeightJustified :=
  inferInstanceAs (Decidable (0 < σ.hj ∧ σ.hj + 1 = σ.h))

/-- `pending_finality`: the latest justification `(h_j, J)` while it is not finalized. -/
def pending (σ : ChainState n) : Option (Nat × Nat) :=
  if σ.hF < σ.hj then some (σ.hj, σ.J) else none

/-- `valid_attestation`: the attestation names the chain's own entry, or it is an
older vote whose finality pair is the pending one. -/
def validAtt (σ : ChainState n) (a : Att n) : Prop :=
  (a.h = σ.h ∧ a.T = σ.Th) ∨ ∃ p ∈ a.fin.toList, p ∈ σ.pending ∧ p.1 < a.h ∧ a.h < σ.h

instance (σ : ChainState n) (a : Att n) : Decidable (σ.validAtt a) :=
  inferInstanceAs (Decidable ((a.h = σ.h ∧ a.T = σ.Th) ∨
    ∃ p ∈ a.fin.toList, p ∈ σ.pending ∧ p.1 < a.h ∧ a.h < σ.h))

/-- `process_attestation`: set the finality bit for the pending finality pair, and the
progress and target bits for the chain's own entry. -/
def processAtt (σ : ChainState n) (a : Att n) : ChainState n :=
  let σ₁ : ChainState n :=
    match a.fin with
    | some p =>
        if p ∈ σ.pending then { σ with fin := insert a.val σ.fin } else σ
    | none => σ
  if a.h = σ.h ∧ a.T = σ.Th then
    { σ₁ with prog := insert a.val σ₁.prog,
              target := if a.timeout then σ₁.target else insert a.val σ₁.target }
  else σ₁

/-- `advance_height`: the next height, entered by the latest block. -/
def advance (σ : ChainState n) : ChainState n :=
  { σ with h := σ.h + 1, Th := σ.L, ThSlot := σ.s, target := ∅, prog := ∅ }

end ChainState

/-! The height events of a block, for the quorum test `Q` that the block uses. -/
namespace QuorumStep

variable {n : Nat} (Q : Finset (Fin n) → Prop) [DecidablePred Q]

/-- The finality step of `process_height_events`: a finality quorum finalizes the pending
justification. -/
def finalize (σ : ChainState n) : ChainState n :=
  if σ.hF < σ.hj ∧ Q σ.fin then { σ with F := σ.J, hF := σ.hj } else σ

/-- The justification test, read after the finality step: a target quorum,
and at a height whose previous height is justified a finalized predecessor. -/
def justifies (σ : ChainState n) : Prop :=
  Q σ.target ∧ (¬ σ.previousHeightJustified ∨ σ.hF = σ.hj)

instance (σ : ChainState n) : Decidable (justifies Q σ) :=
  inferInstanceAs (Decidable (Q σ.target ∧ (¬ σ.previousHeightJustified ∨ σ.hF = σ.hj)))

/-- The timeout test: a progress quorum and an entry at least `δt` slots old. -/
def timesOut (δt : Nat) (σ : ChainState n) : Prop :=
  Q σ.prog ∧ σ.ThSlot + δt ≤ σ.s

instance (δt : Nat) (σ : ChainState n) : Decidable (timesOut Q δt σ) :=
  inferInstanceAs (Decidable (Q σ.prog ∧ σ.ThSlot + δt ≤ σ.s))

/-- `process_height_events`: finalize, then justify (the votes to finalize start again) or time
out. -/
def heightEvents (δt : Nat) (σ : ChainState n) : ChainState n :=
  let σ₁ := finalize Q σ
  if justifies Q σ₁ then
    ChainState.advance { σ₁ with J := σ₁.Th, hj := σ₁.h, fin := ∅ }
  else if timesOut Q δt σ₁ then ChainState.advance σ₁
  else σ₁

end QuorumStep

namespace FGParams

variable (gp : FGParams)

/-- `state_transition`: the assertions (increasing slot, every
attestation well formed and valid against the parent's state), then count the
attestations in order, set the latest block, append it to the chain, and run the height events with
the quorum rule at the parent's chain. `none`: refused.
Proposer-role syntax is checked when decoding the wire block; membership
in the run's selected proposer role is checked before the block arrives
(`Run.accepts`). -/
def stateTransition (σ : ChainState gp.n) (B : FGBlock gp.n) : Option (ChainState gp.n) :=
  if σ.s < B.slot ∧
      ∀ a ∈ B.atts, a.WellFormed ∧ σ.validAtt a then
    some (QuorumStep.heightEvents (gp.quorum.On σ.chain) gp.δt
      { B.atts.foldl ChainState.processAtt { σ with s := B.slot } with
        L := B.root, chain := σ.chain ++ [B] })
  else none

end FGParams

end Consensus.Goldilocks.FG

end
