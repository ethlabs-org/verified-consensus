module
public import ConsensusLeanTest.EpbsGoldilocks.Singleton.Run
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Solo.Released

@[expose] public section

/-! # The silent singleton run as a solo run

`solo`: the run is one node's ticks, so `RunKit/Solo` applies. The names below are the kit's, at
this run. -/

namespace Consensus.EpbsGoldilocks.Singleton

open Goldilocks Kit Model SoloRun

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

/-- The node's key. -/
noncomputable abbrev k0 : Fin pub1.n := solo.k0

/-- The proposed item, its beacon, and the envelope and payload the node releases for it. -/
noncomputable abbrev it1 : Wire.Item pub1.n := solo.it1
noncomputable abbrev B1 : Blk := solo.B1
noncomputable abbrev P4 : Envelope pub1.n := solo.P4
noncomputable abbrev obs1 : SampleObs := solo.obs1
noncomputable abbrev oEnv (P : Envelope pub1.n) : Wire.Object pub1.n := solo.oEnv P

/-- What the proposed item satisfies. -/
abbrev ItemOK (it : Wire.Item pub1.n) : Prop := solo.ItemOK it

/-- The node holds its own envelope `P4`, first received at time `4`, at the cut after the tick
of time `4` and at the final cut; every envelope it holds at the final cut is `P4`, stamped from
time `4`. -/
theorem run1_envelopeReceipts :
    (P4, (4 : Time)) ∈ (Reads.atCut R1 0 5).node.ac.envelopes ∧
    (P4, (4 : Time)) ∈ (Reads.atCut R1 0 R1.2.events.length).node.ac.envelopes ∧
    ∀ P τ, (P, τ) ∈ (Reads.atCut R1 0 R1.2.events.length).node.ac.envelopes → P = P4 ∧ 4 ≤ τ :=
  solo.envelopeReceipts

/-- Every honestly released envelope is the proposed block's, released from time `4`. -/
theorem released_envelope {b : PayloadId} {t : Time} (h : releasedAvail R1 b t) :
    ∃ P : Envelope pub1.n, b = ⟨P.slot, P.root, P.payload⟩ ∧ P.root = B1.root ∧ 4 ≤ t :=
  SoloRun.released_envelope (S := solo) h

theorem v1_eq (v : V1) : v = 0 := Subsingleton.elim v 0

theorem fin1_eq (k : Fin pub1.n) : k = k0 :=
  Fin.ext (Nat.lt_one_iff.1 (k.isLt.trans_eq (by decide : pub1.n = 1)))

end Consensus.EpbsGoldilocks.Singleton
