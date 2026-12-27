module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunCommittee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation

public section

/-! # Final window witnesses under growing faults

The witnesses retain the actual proposal and observation cuts. Honesty is checked independently
at each observation, rather than requiring an origin to remain honest at the window endpoint.
-/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation Blocks Shape

variable {sp : AC.ACParams}

/-- One height step, observed at two cuts of a node honest at each observation. -/
def AnchorStepAt (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (A X : AC.Blk sp.n (List (FG.Att sp.n))) : Prop :=
  ∃ z j j', z ∈ H (tr.time j) ∧ z ∈ H (tr.time j') ∧
    A ∈ (tr.state z j).fg.tree ∧ X ∈ (tr.state z j').fg.tree ∧
    ((tr.state z j).fg.σ A.root).h + 1 ≤ ((tr.state z j').fg.σ X.root).h

/-- The observations witnessing an anchor step, without exposing the definition's body. -/
theorem anchorStepAt_iff {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {A X : AC.Blk sp.n (List (FG.Att sp.n))} :
    AnchorStepAt tr H A X ↔
      ∃ z j j', z ∈ H (tr.time j) ∧ z ∈ H (tr.time j') ∧
        A ∈ (tr.state z j).fg.tree ∧ X ∈ (tr.state z j').fg.tree ∧
        ((tr.state z j).fg.σ A.root).h + 1 ≤ ((tr.state z j').fg.σ X.root).h := Iff.rfl

variable (S : Setup) (A : HealthyAssumptions S) (V : Type) [Fintype V] [DecidableEq V]

/-- The first seed slot after the reset's drain. -/
noncomputable abbrev finalSeedMinAt (Q : FinalQueryAt S A V) (a : Time) : Nat :=
  Q.params.slot a + 2 * Q.params.k + 5

/-- The slot grid of the query's protocol instance. -/
noncomputable abbrev finalGridAt (Q : FinalQueryAt S A V) : TimeGrid :=
  (goldilocks S (Model.pubOf Q.run.1)).skel.grid

/-- Honest anchors at slots that come in time (`TimelyLeaders`), counted from the first one, and
processing of the last one by the original deadline. Every slot is one of the window of `A.span`
slots, and not its last but one. The values of `block` and `cut` at other slots mean nothing. -/
structure FinalWindowDataAt (Q : FinalQueryAt S A V) where
  start : Nat
  leaders : Set Nat
  timely : ProtocolBlocks.TimelyLeaders leaders A.finalSlots S.δt
  inside : ∀ a ∈ leaders, a ≤ A.span ∧ a + 1 ≠ A.span
  last : Nat
  last_mem : last ∈ leaders
  le_last : ∀ a ∈ leaders, a ≤ last
  block : Nat → AC.Blk Q.params.n (List (FG.Att Q.params.n))
  cut : Nat → Nat
  slots : ∀ a ∈ leaders, (block a).slot = start + a
  proposals : ∀ a ∈ leaders, Q.trace.ProposesAt (block a).proposer (cut a) (block a)
  accepted : ∀ a ∈ leaders, Q.trace.AcceptAt (block a).proposer (cut a) (block a)
  ready : ∀ a ∈ leaders, Regimes.Growing.ReadyAt Q.trace Q.keys
    ((Sys (goldilocks S) V).cDur (K S A) Q.run) (block a).proposer
        (Q.trace.time (cut a))
  fresh : Q.query < Q.trace.time (cut 0)
  bounded : ∀ a ∈ leaders, Q.trace.time (cut a) ≤ Q.deadline
  chain : ∀ a ∈ leaders, ∀ b ∈ leaders, a ≤ b →
    Anc (Q.trace.HonestBlocksAt Q.keys) (block a) (block b)
  carrierProcessed : ∀ y, Regimes.Growing.ReadyAt Q.trace Q.keys
    ((Sys (goldilocks S) V).cDur (K S A) Q.run) y Q.deadline →
    ∃ j, Q.trace.BlockCallAt y j (block last) ∧ Q.trace.time j ≤ Q.deadline

namespace FinalWindowDataAt

variable {S A V} {Q : FinalQueryAt S A V} (W : FinalWindowDataAt S A V Q)

/-- Per-cut reset premises, catch-up, and honest anchors of the same window. -/
def AnchorRun : Prop :=
  ∃ (proposer : Nat → Fin Q.params.n)
    (dg : Digest (List (FG.Att Q.params.n)) (AC.Payload Q.params.n)) (g a b : Time),
    Healing.Growing.ResetPremisesUpTo Q.trace Q.keys proposer dg g a b ∧
    Healing.Growing.CatchRun Q.trace Q.keys g (2 * Q.params.Δ) ∧
    (∀ i ∈ W.leaders, Healing.Growing.HonestProposalRun Q.trace Q.keys proposer
      (W.start + i) (W.block i)) ∧
    Healing.drainTime Q.params a ≤ Q.params.ts W.start ∧
    Q.params.ts (W.start + A.span) ≤ b

/-- A height step between any two anchors that are at least `finalSlots` slots apart, without
freezing the honest set. -/
def AnchorSteps : Prop :=
  ∀ a ∈ W.leaders, ∀ b ∈ W.leaders, a + A.finalSlots ≤ b →
    AnchorStepAt Q.trace Q.keys (W.block a) (W.block b)

theorem anchorRun_iff : W.AnchorRun ↔
    ∃ (proposer : Nat → Fin Q.params.n)
      (dg : Digest (List (FG.Att Q.params.n)) (AC.Payload Q.params.n)) (g a b : Time),
      Healing.Growing.ResetPremisesUpTo Q.trace Q.keys proposer dg g a b ∧
      Healing.Growing.CatchRun Q.trace Q.keys g (2 * Q.params.Δ) ∧
      (∀ i ∈ W.leaders, Healing.Growing.HonestProposalRun Q.trace Q.keys proposer
        (W.start + i) (W.block i)) ∧
      Healing.drainTime Q.params a ≤ Q.params.ts W.start ∧
      Q.params.ts (W.start + A.span) ≤ b := Iff.rfl

theorem anchorSteps_iff : W.AnchorSteps ↔
    ∀ a ∈ W.leaders, ∀ b ∈ W.leaders, a + A.finalSlots ≤ b →
    AnchorStepAt Q.trace Q.keys (W.block a) (W.block b) := Iff.rfl

end FinalWindowDataAt

end Consensus.Goldilocks.Obligations.Growing

end
