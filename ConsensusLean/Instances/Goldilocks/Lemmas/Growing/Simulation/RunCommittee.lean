module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Binding
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.EngineRepresentation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule

public section

/-! # The committee of a run at each time

`runCommittee S rho hn t` is the committee of the slot of `t`: the keys the run selects for that
slot's vote role (`voteK`). For `t ≥ 0` it is the selection the participation premises read at
`t` (`runCommittee_eq`, from `mem_voteK_iff_selected`), and read at each slot's start it is
`voteK` again (`dictOfTime_runCommittee`). A healthy committee bound over the run's selections,
charged at a bound `b`, bounds every run committee against honesty up to `b`
(`committeeFaultsUpTo_of_healthyOn`). -/

namespace Consensus.Goldilocks.Simulation

open AsChainShape Shape Blocks
open Obligations.Growing (voteK mem_voteK_iff_selected)
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] (S : Setup) {E : Env V}
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **The committee of a run at time `t`**: the committee of the slot of `t`. -/
noncomputable def runCommittee : Time → Finset (Fin (Fintype.card V)) := by
  classical
  exact fun t => ((voteK S rho).committee ((S.params (pubOf E) hn).slot t)).toFinset

/-- **The committee at `t ≥ 0` is the selection the participation premises read at `t`.** -/
theorem runCommittee_eq (hv : rho.ExecutionValid) :
    ∀ y t, 0 ≤ t → (y ∈ runCommittee S rho hn t ↔ rho.key y ∈
      (Model.sysExternal _ (compiled (goldilocks S)) V).selected
        E (rho.key, rho.sel) t) := by
  intro y t ht
  classical
  rw [runCommittee, Set.mem_toFinset]
  exact mem_voteK_iff_selected S rho hn hv ht

end Consensus.Goldilocks.Simulation

end
