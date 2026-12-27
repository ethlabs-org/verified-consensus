module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.EngineTransport
public import ConsensusLean.Milestones.TimelyLeaders

@[expose] public section

/-! # Progress budgets and actual final-production interfaces

These are statements, not proofs; Goldilocks proves `FinalWindowSupply`
(`goldilocks_finalWindowSupply`). Every advertised progress form is retained.
The narrow single-pattern healing transport is unchanged. No constant FrameWindow is produced:
the concrete final-window source instead uses reset and shared healing premises.
-/

set_option autoImplicit false

namespace Consensus.Goldilocks.Generic

open Shape Blocks
open AC (gbar)
open Healing (cutZ)

variable {P : Params} {A : NodeAC P} {O : OutputSchema} {Info : Type}
  [DecidableEq Info] [Countable Info]
  {F : ChainShapeFamily O Info} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {rho : Model.Run (compiled F) E} {payload : A.Blk → Set Nat}

/-- The committee reduction uses a fault fraction at most a half. This is an
instance fit, not a restriction on admissible correctness contracts. -/
def CommitteeHalfFit (K : Contract ProgressReq) : Prop := K.params.βK ≤ 1 / 2

/-- Honest anchors at slots that come in time (`TimelyLeaders`), and final publication slack.
`leaders` holds the slots, counted from the first anchor, and `last` is the greatest one; the values
of `block` and `cut` at other slots mean nothing. No constant-frame premise is hidden in this data.
Acceptance, height and processing are supplied separately. -/
structure FinalProductionWindow (M : RunMap rho payload) (catchUp hold : Time)
    (query deadline : Time) where
  start : Nat
  leaders : Set Nat
  gap : Nat
  gap_two : 2 ≤ gap
  timely : ProtocolBlocks.TimelyLeaders leaders gap P.δt
  last : Nat
  last_mem : last ∈ leaders
  le_last : ∀ a ∈ leaders, a ≤ last
  block : Nat → A.Blk
  cut : Nat → Nat
  slots : ∀ a ∈ leaders, (block a).slot = start + a
  proposals : ∀ a ∈ leaders, M.trace.ProposesAt (block a).proposer (cut a) (block a)
  ready : ∀ a ∈ leaders, ReadyCut M.trace M.honest catchUp (block a).proposer (cut a)
  honest_hold : ∀ a ∈ leaders, (block a).proposer ∈ M.honest (M.trace.time (cut a) + hold)
  fresh : query < M.trace.time (cut 0)
  bounded : ∀ a ∈ leaders, M.trace.time (cut a) ≤ deadline
  publication : M.trace.time (cut last) + P.Δ ≤ deadline

/-- Actual acceptance, chaining and the height increases of one selected window, between any two
anchors at least `gap` slots apart. This predicate is evidence to be supplied jointly with that
window, not a law for arbitrary windows. FrameWindow is not manufactured. -/
def FinalHeightSupply (M : RunMap rho payload) (catchUp hold query deadline : Time)
    (W : FinalProductionWindow M catchUp hold query deadline) : Prop :=
  (∀ a ∈ W.leaders, M.trace.AcceptAt (W.block a).proposer (W.cut a) (W.block a)) ∧
  (∀ a ∈ W.leaders, ∀ b ∈ W.leaders, a ≤ b →
    Anc (M.trace.HonestBlocksAt M.honest) (W.block a) (W.block b)) ∧
  ∀ a ∈ W.leaders, ∀ b ∈ W.leaders, a + W.gap ≤ b →
    ∃ z i j, z ∈ M.honest (M.trace.time i) ∧ z ∈ M.honest (M.trace.time j) ∧
      W.block a ∈ (M.trace.state z i).fg.tree ∧ W.block b ∈ (M.trace.state z j).fg.tree ∧
      ((M.trace.state z i).fg.σ (W.block a).root).h + 1 ≤
        ((M.trace.state z j).fg.σ (W.block b).root).h

/-- Joint final production at the advertised query/deadline and actual FG delay, on runs with the
final premise `Led`: the leaders come often enough and in time. The same selected window has a
non-genesis first anchor whose proposer is ready at its cut, and actual acceptance, chaining and
height evidence. No gap or latency is enlarged here. -/
def FinalWindowSupply (M : RunMap rho payload) (K : Contract ProgressReq)
    (Led : K.Idx → Time → Prop) (catchUp hold : Time) : Prop :=
  rho.ExecutionValid → ¬ rho.HashCollision → ∀ idx g t,
    HealthyFacts M K g → Led idx g →
    (Sys F V).heal K .final idx g ⟨E, rho⟩ ≤ t →
    t + (K.params.latency .final idx : Time) * E.ΔAC ≤ rho.horizon →
    (∃ v, rho.point.Ready ((Sys F V).cDur K ⟨E, rho⟩) v
      (t + (K.params.latency .final idx : Time) * E.ΔAC)) →
    ∃ W : FinalProductionWindow M catchUp hold t
        (t + (K.params.latency .final idx : Time) * E.ΔAC),
      (W.block 0).root ≠ P.genesisRoot ∧
      rho.point.Ready ((Sys F V).cDur K ⟨E, rho⟩)
        (M.validator (W.block 0).proposer) (M.trace.time (W.cut 0)) ∧
      FinalHeightSupply M catchUp hold t
        (t + (K.params.latency .final idx : Time) * E.ΔAC) W

end Consensus.Goldilocks.Generic

end
