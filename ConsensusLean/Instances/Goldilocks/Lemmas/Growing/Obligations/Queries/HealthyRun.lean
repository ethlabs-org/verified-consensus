module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Defs
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts

public section

/-! # What the healthy proofs use of a run

`HealthyRun` is the healthy regime without its bound on the number of faulty validators, and with
the four facts about the FG quorum rule in its place. A fixed validator set gets the facts from the
count (`HealthyRun.of_healthy`, in `Queries/HealthyRunStock`); a changing one gets them from the
weight in its tables. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation Blocks Shape

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V]

/-- Healthy from GST `g` up to `b`: synchrony, every honest validator awake, slow messages
within their bound, healthy committees, and the facts about the quorum rule. -/
structure HealthyRun (K : Contract ProgressReq) (run : (Sys (goldilocks S) V).Run)
    (hn : 1 ≤ Fintype.card V) (g b : Time) : Prop where
  sync : ((Sys (goldilocks S) V).log run).PSync ((Sys (goldilocks S) V).pt run) g
  awake : ∀ v t, max g 0 ≤ t → t ≤ b → run.2.point.HonestAt v t → run.1.awake v t = true
  slow : ((Sys (goldilocks S) V).log run).Arrives ((Sys (goldilocks S) V).pt run)
    ((Sys (goldilocks S) V).log run).slow
    (fun a => max a g + (K.params.slowDelay : Time) * run.1.ΔAC - 1) b
  committee : ((Sys (goldilocks S) V).pt run).CommitteeHealthyOn
    ((shapeProgress (goldilocks S) V).toExternal.selected ((Sys (goldilocks S) V).pt run).env
      ((shapeProgress (goldilocks S) V).toExternal.ext run)) K.params.βK (max g 0) b
  faulty : FaultyFail (simTraceAt S run.2 hn) (honestKeysAt S run.2) b
  pass : HonestPass (simTraceAt S run.2 hn) (honestKeysAt S run.2) b
  agree : CertsAgree (simTraceAt S run.2 hn) (honestKeysAt S run.2) b
  entry : SameEntry (simTraceAt S run.2 hn) (honestKeysAt S run.2) b

end Consensus.Goldilocks.Obligations.Growing

end
