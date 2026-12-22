module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Beacon
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements

/-! # The Sleepy six-delay beacon read (G4(b), conjunct 1, Sleepy)

`Batch.SleepyBeacon` from the inputs of the Sleepy rows, by `beaconAtSix_of_hold`. Mirrors stock
`include_sleepy` (`Goldilocks/Proofs/Growing/SleepyGrowth/Main.lean`). For the lane that
assembles G4(b). -/

public section

namespace Consensus.EpbsGoldilocks.Batch

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Sleepy beacon inclusion** (`Batch.SleepyBeacon`), from the Sleepy row inputs. -/
theorem sleepyBeacon_of [ep.Stock] (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V) :
    SleepyBeacon (V := V) ep := by
  intro r hv hexc i b hb hready hsl hhold
  exact beaconAtSix_of_hold h hr (runSleepy_of_sleepy ⟨hv, hexc⟩ hsl) hb hready hhold

end Consensus.EpbsGoldilocks.Batch

end
