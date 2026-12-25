module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Layer1
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Genesis
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt

/-! # Sleepy ready-reader safety

Ready readers' confirmed tips are comparable and a reader's tips only extend
(`SleepyFrom.readySafe`, for the start at genesis); run ancestry of confirmed tips is a ledger
prefix. The stock `sleepy_safety_reduction` needs a stored read context and a chain-shape map; the
direct ePBS reads need neither. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Ready readers of a sleepy run agree and never roll back**, for any quorum rule. -/
theorem readySafe_of_runSleepy (h : SleepyRowInputs ep V) {r : (epbsSystem ep V).Run}
    (hrun : RunSleepy r) : ((epbsSystem ep V).trace r).ReadySafe
      ((epbsSystem ep V).cDur (epbsContract ep) r) .confirmed 0 := by
  exact hrun.fromGenesis.readySafe (h.service r hrun.clean.1 hrun.clean.2 hrun.sleepy)
    fun _ _ hi _ => .genesis hrun.clean.1 hi

/-- **Sleepy safety** (`sleepySafe`), from the inputs of the other lanes. -/
theorem sleepySafe_of [ep.Stock] (h : SleepyRowInputs ep V) : SleepySafe ep V := by
  intro cap g hcap hg r hv hsl
  have hgc : g = .confirmed := by
    rcases hcap with rfl | rfl <;> exact (Option.some.inj hg).symm
  subst hgc
  by_cases hexc : (epbsSystem ep V).Excuse r
  · exact Or.inr hexc
  · exact Or.inl (readySafe_of_runSleepy h (runSleepy_of_sleepy ⟨hv, hexc⟩ hsl))

end Consensus.EpbsGoldilocks.Correct

end
