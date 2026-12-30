module
public import ConsensusLeanTest.EpbsGoldilocks.Singleton.Run
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Solo.Frames

@[expose] public section

/-! # The silent singleton run as a solo run

`solo`: the run is one node's ticks. The names below are those of `RunKit/Solo/Frames`, at this
run. -/

namespace Consensus.EpbsGoldilocks.Singleton

open Goldilocks Model SoloRun

/-- The run is made only of validator `0`'s ticks. -/
noncomputable abbrev solo : SoloRun where
  V := V1
  awake := env1.awake
  run := run1
  valid := run1_valid
  me := 0
  awake_me _ := rfl
  last := 5
  last_ge := by decide
  length := evs_length
  tick i hi := evs_get i (Nat.lt_succ_of_le hi)
  key_me := rfl
  sel_me := fun _ _ => Finset.mem_univ _
  late t h5 hl d hd _ := by
    obtain rfl : t = 5 := le_antisymm hl h5
    exact basic_of_mem [.tick 5, .receive 5, .release, .attest, .retry] rfl hd (by simp [Basic])

noncomputable abbrev pub1 : Model.Public := solo.pub1
noncomputable abbrev sp1 : Goldilocks.AC.ACParams := solo.sp1
noncomputable abbrev ac1 : NodeAC sp1.toParams := solo.ac1
noncomputable abbrev Blk := solo.Blk

/-- Genesis. -/
noncomputable abbrev G1 : Blk := solo.G1

end Consensus.EpbsGoldilocks.Singleton
