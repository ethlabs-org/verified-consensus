module
public import ConsensusLeanTest.Layers.Slots.EpbsRunObligations
import ConsensusLeanTest.Layers.Slots.EpbsLockSign
import ConsensusLeanTest.Layers.Slots.EpbsMust
import ConsensusLeanTest.Layers.Slots.EpbsRuns
import ConsensusLeanTest.Layers.Slots.EpbsSigns
import ConsensusLeanTest.Layers.Slots.EpbsTimed

public section

/-! # A run of today's ePBS engine is a run of the paper level: the proof

`engineRuns` proves the statement of `EpbsRunObligations`, from the facts about locks. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (r : (epbsSystem ep V).Run)

/-- **A run of today's ePBS engine is a run of `Combined/TodayEpbsQuick`**, and its payload
committees follow the rules of `Combined/TodayEpbsMembers`. -/
theorem engineRuns : EngineRuns r := by
  refine engineRuns_of (fun c W η hc v s t A x y k hu C => start_voter hc c W η hu C)
    (fun c W η hc v s hu => start_proposer hc c W η hu)
    (fun c W η hc v s hv => start_member hc c W η (member_up c W η hc s hv).1)
    (fun c W η hc v s hu _ C hr h3 hS hw => quick_must hc c W η hu hr h3 hS hw)
    (fun c W η hc ho => signed ?_ hc ho)
    fun c W η hc ho => ⟨fun v s d _ => quick_moments hc c W η v s d, finalizes ?_ hc ho⟩
  all_goals
    exact fun v k j e ℓ n he hl hcall hn L hL hx X _ hX hr =>
      .inr (locks_sign hc c W η he hl hcall hn hL hx hX hr)

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms engineRuns

end Consensus.Layers.Slots.EpbsRun
end
