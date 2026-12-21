import Lean
import Rows
import ConsensusLean.Instances.Goldilocks.Family
import ConsensusLean.Instances.Goldilocks.Statements.Obligations
/-! # Goldilocks on the new core -/
open Consensus.Model (VoteIO)
open Lean Elab Tactic Meta in
/-- Close `a = b` by reflexivity, checked by the kernel alone. The elaborator does not unfold a stuck
`match` whose type mentions the parameters. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)
  replaceMainGoal []
namespace Slim.Gold
open Consensus.Goldilocks Consensus.Goldilocks.AsChainShape Slim.Bridge

/-- A setup whose public functions see only the number of validators and the delay. -/
abbrev one (p : Consensus.Model.Public) : Consensus.Model.Public := ⟨p.n, p.ΔAC, p.ΔAC_pos, 1, one_pos⟩
abbrev plain (S : Setup) : Setup := { S with
  sign := fun p => S.sign (one p)
  release := fun p => S.release (one p)
  vote := { S.vote with
    kindSel := fun p => S.vote.kindSel (one p)
    committeeSize_pos := fun p k h => by
      have := S.vote.committeeSize_pos (one p) k h
      revert this; cases S.vote.kindSel (one p) k <;> exact id } }

/-- A node checks a vote's proof against its claimed signer and role. -/
noncomputable abbrev io (S : Setup) : IO (goldilocksFamily (plain S)) := fun X hX pub _ m =>
  ⟨fun k r d z => decide ((goldilocksFamily (plain S) (pub.at X hX)).claim d = some (k, r)) &&
    m.check k r z, fun r _ => m.own r⟩

/-- **Goldilocks**, on the new core. -/
noncomputable abbrev gold (S : Setup) : Slim.ProtocolFamily (schema AsChainShape.schema) :=
  family (goldilocksFamily (plain S)) 1 one_pos (io S 1 one_pos)
noncomputable abbrev goldLeaders (S : Setup) : Slim.Leaders (gold S) := lead (goldilocksLeaders (plain S))

/-- **No node function of Goldilocks reads the second delay.** -/
theorem reads (S : Setup) :
    Reads (gold S) (goldLeaders S) (io S) (goldilocksLeaders (plain S)) := by
  intro X hX; kernel_rfl

theorem redundant (S : Setup) (X hX) (pub : Slim.Public) :
    Redundant (goldilocksFamily (plain S) (pub.at X hX)) :=
  fun seen c h => Slim.Checks.dependencies_of_releasable (plain S) _ seen c h
end Slim.Gold
#print axioms Slim.Gold.reads
