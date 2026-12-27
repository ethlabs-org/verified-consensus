module
public import ConsensusLeanTest.Layers.Combined.TodayEpbsFinality
public import ConsensusLeanTest.Layers.Slots.ChainMoves
public import ConsensusLeanTest.Layers.Slots.EpbsRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService

@[expose] public section

/-! # The votes for finality of a run of today's ePBS engine

`votes` reads the `Today.FinalityRun` of the paper level off a run of the engine.

* An honest node looks for a block to sign for in its tick, at every full delay (`LooksAt`). Nobody
  waits for a turn.
* It signs for the highest place under a fast lock that still counts (`foundIn`). The vote names
  only a block: the one with which the chain came to its height.
* A vote has `fgDelay` delays to arrive: all but 6 of those from a leader to the next one, `fgSlots`
  slots later.

**A proposer gets its own payload in the tick in which it signs**, right before it looks. On paper
it has this payload from the next delay on. So the payload is left out of what it knows when it
signs (`knowing`) and of its source (`sourceAt`). No vote depends on it. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (r : (epbsSystem ep V).Run)

/-- A block as a target of finality: its payload is open. -/
def named (i : Nat) : Spot r := ⟨⟨i⟩, .open⟩

/-- **Node `u` looks for a block to sign for** at time `t`: in call `j` of event `k`, its tick. -/
structure LooksAt (u : V) (t k j : Nat) (e : LogEntry (params r))
    (ℓ : Goldilocks.ACLabel (epbsAC (params r))) : Prop where
  event : r.2.events[k]? = some (.tick u (time r t))
  entry : (eventLog r u k)[j]? = some e
  call : e.cut = .ac ℓ
  kind : ℓ.call = .toFG

/-- **What today's node looks for** when it signs: the highest place under a fast lock that still
counts. It signs for the block of this place. -/
noncomputable def foundIn {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) : Option Node :=
  open Classical in
  let A := eraseState A
  let Φ := eraseFrame Φ
  if AC.joined sp A t then
    Confirmation.deepest Φ fun x => AC.domain sp A Φ Φ.tree x ∧
      ∃ l ∈ AC.live sp A Φ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Φ x l.target
  else none

/-- It finds `x`. -/
def Finds (u : V) (t : Nat) (x : Node) : Prop := ∃ k j e ℓ, LooksAt r u t k j e ℓ ∧
  foundIn (sp := params r) e.acPre ℓ.frame (evtTime r k) = some x

open Classical in
/-- **What a node knows when it signs**, without a payload that it got only in this tick. -/
noncomputable def knowing (u : V) (t : Nat) : Known (Spot r) :=
  if h : ∃ m : Moment r, ∃ k j e ℓ, LooksAt r u t k j e ℓ ∧ m = before r u k j then
    { h.choose.known with chains := h.choose.has ∩ (EpbsRun.at r u (t + 1)).has }
  else (EpbsRun.at r u t).known

open Classical in
/-- The place for which a validator signs, if there is one. -/
noncomputable def sourceAt (u : V) (t : Nat) : Option (Spot r) :=
  if h : ∃ x, Finds r u t x then
    let X := spot r h.choose
    some (if X ∈ (EpbsRun.at r u (t + 1)).has then X else ⟨X.block, .open⟩)
  else none

/-- **The votes for finality of a run of today's ePBS engine**, as the paper level reads them. -/
noncomputable def votes : Today.FinalityRun V (Spot r) where
  slot X := slot X.block
  votes X := {x | ∃ y ∈ Reading.onChain X.block,
    x = (r.2.key y.val, readVote (gp := (params r).toParams.fg) (named r) y)}
  knows := knowing r
  turn u t := ∃ k j e ℓ, LooksAt r u t k j e ℓ
  source := sourceAt r
  sends u t := {x | ∃ k a, r.2.events[k]? = some (.tick u (time r t)) ∧ SignAt r u k a ∧
    x = readVote (gp := (params r).toParams.fg) (named r) a}
  timeout := ep.timeout
  wait := 0
  way := ep.fgDelay

end Consensus.Layers.Slots.EpbsRun
end
