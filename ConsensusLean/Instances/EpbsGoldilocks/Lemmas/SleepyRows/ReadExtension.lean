module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PreBaseTip

/-! # Directional read extension from event safety and head cover
 A reader's confirmed read from the start on lies below its confirmed read at any later ready cut.
The earlier read is at or below a node confirmed from the start on (`ReadFrom.below`), which agrees
with every later confirmation of the reader (`SleepyFrom.compatible_of_le`), and
`confirmed_forward_of_comparable_writes` moves the read forward once the later cut's head covers it.
-/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Directional read extension**, from the later cut's head cover: the earlier read is at or below
a node confirmed from the start on, so it is comparable with every later one of the reader. -/
theorem read_extension_of_headCover {r : (epbsSystem ep V).Run} {s₀ : Start}
    (hrun : SleepyFrom r s₀) (hsvc : ACService r s₀.gst r.2.horizon) {y : V} {i k : Nat}
    (hik : i ≤ k) (hi : ReadFrom r s₀ y i) (hk : ReadyCut r y k)
    (hcover : HealedHeadCovers r y k (confirmedReadAtCut r y i)) :
    RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y k) := by
  have hv := hrun.clean.1
  have hck : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  obtain ⟨c, hc, hxc⟩ := hi.below hrun
  refine confirmed_forward_of_comparable_writes hrun.clean hik hck (fun l hil hlk p x hx => ?_)
    hcover
  exact nodesComparable_iff.mpr (hrun.compatible_of_le hsvc hck hc hxc (EventFrom.of_past hv hlk
    (honestCut_of_le hv hlk hck).2 hx (hi.event_past hv hil (hlk.trans_le hk.1)))).symm

end Consensus.EpbsGoldilocks

end
