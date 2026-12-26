module
public import ConsensusLean.Spec.Problem.Properties
public import ConsensusLean.Spec.Problem.Regimes

@[expose] public section

/-! # One run, as the world and its users see it

The generic layer says what a correct protocol is. This file fixes what its claims can talk about: a
*behaviour*, which is everything about one run that does not depend on how a protocol works.

It is built from today's vocabulary of the problem (`Spec/Problem`), which stays as it is: the
environment point of a run (faults that grow, sleep, the horizon, submissions), the communication
log with opaque messages, and the properties of a trace of reads. Added here: the luck of the run,
and evidence in the form in which a reader can check it. No blocks, votes, slots or proposers.

A protocol does not write behaviours. A model of executions (`Model`, in `Correct`) reports one for
each of its runs, and a reviewer of the model checks that it reports truthfully. -/

namespace Consensus.Slate

open Consensus

/-- **The world of one run.** `V` are the validators, and `X` is the luck of the run in the words
of its family of protocols (for example who may propose when). -/
structure World (V X : Type) : Type 1 where
  /-- Faults, sleep, the horizon and the submissions (`EnvPoint`). -/
  point : EnvPoint V
  /-- What is sent, of whatever kind. -/
  Msg : Type
  /-- Who sent and received what and when, and which messages may be slow (`CommLog`). -/
  log : CommLog V Msg
  /-- The luck of the run. -/
  luck : X

/-- **A behaviour**: a world and what its users see. A read is a list over `α`: for users,
transactions. -/
structure Behaviour (V α X : Type) : Type 1 extends World V X where
  /-- The number of event cuts, at each of which a user can look. -/
  cuts : Nat
  /-- The time of each cut. -/
  cutTime : Nat → Time
  /-- What each validator shows at each cut, for the available, the stable and the final output.
  `none`: the output is not offered. -/
  read : Capability → Option (V → Nat → List α)
  /-- The signed things that a validator can have seen. -/
  Item : Type
  /-- What a validator has seen by a cut. -/
  view : V → Nat → Set Item
  /-- The validators that a set of items proves faulty. -/
  convicts : Set Item → V → Prop
  /-- Who signed an item. -/
  signer : Item → Option V
  /-- The transactions that an item lists. -/
  lists : Item → List Tx
  /-- A signature of the validator was forged by the time. -/
  forged : V → Time → Prop
  /-- Two items had one hash in the run. -/
  collision : Prop

namespace World

variable {V X : Type} (w : World V X)

/-- `n` message delays. -/
def delays (n : Nat) : Time := (n : Time) * w.point.env.ΔAC

end World

namespace Behaviour

variable {V α X : Type} (b : Behaviour V α X)

/-- The reads of one output, as a trace. -/
def trace (rd : V → Nat → List α) : Trace V α Unit := ⟨b.point, b.cuts, b.cutTime, fun _ => rd⟩

/-- The reads of two outputs, as a trace: the first is `true`. -/
def trace2 (rd₁ rd₂ : V → Nat → List α) : Trace V α Bool :=
  ⟨b.point, b.cuts, b.cutTime, fun x => cond x rd₁ rd₂⟩

/-- Everything that validators saw while honest, up to time `d`. -/
def evidenceBy (d : Time) : Set b.Item :=
  {o | ∃ v i, i ≤ b.cuts ∧ b.cutTime i ≤ d ∧ b.point.HonestAt v (b.cutTime i) ∧ o ∈ b.view v i}

/-- A signature was forged in the run. -/
def forgery : Prop := ∃ u, b.forged u b.point.horizon

end Behaviour

end Consensus.Slate

end
