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

A reader's confirmed read from the start on lies below its confirmed read at any later ready cut. The
earlier read is at or below a node confirmed from the start on (`ReadFrom.below`), which agrees with
every later confirmation of the reader (`SleepyFrom.compatible_of_le`), and
`confirmed_forward_of_comparable_writes` moves the read forward once the later cut's head covers it.
That head cover is the remaining named input (`ReadHeadCover`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Named input: the later ready cut's head covers the earlier confirmed read.** For a reader
ready at cuts `i ≤ k`, the read at `i` is below the finalized root at `k`, or below the output
head at `k` in the frame at `k`. -/
def ReadHeadCover (r : (epbsSystem ep V).Run) (s₀ : Start) : Prop :=
  ∀ y i k, i ≤ k → ReadFrom r s₀ y i → ReadyCut r y k →
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let x := confirmedReadAtCut r y i
    RunExtends r x ⟨Φ.F.root, .pending⟩ ∨ Extends Φ x (headReadAtCut r y k)

theorem readHeadCover_iff {r : (epbsSystem ep V).Run} {s₀ : Start} : ReadHeadCover r s₀ ↔
    ∀ y i k, i ≤ k → ReadFrom r s₀ y i → ReadyCut r y k →
      let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let x := confirmedReadAtCut r y i
      RunExtends r x ⟨Φ.F.root, .pending⟩ ∨ Extends Φ x (headReadAtCut r y k) := Iff.rfl

/-- **Directional read extension**, from the later cut's head cover: the earlier read is at or below a
node confirmed from the start on, so it is comparable with every later confirmation of the reader. -/
theorem read_extension_of_headCover {r : (epbsSystem ep V).Run} {s₀ : Start}
    (hrun : SleepyFrom r s₀) (hsvc : ACService r s₀.gst r.2.horizon)
    (hcover : ReadHeadCover r s₀) :
    ∀ y i j, i ≤ j → ReadFrom r s₀ y i → ReadyCut r y j →
      RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j) := by
  intro y i k hik hi hk
  have hv := hrun.clean.1
  have hck : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  obtain ⟨c, hc, hxc⟩ := hi.below hrun
  refine confirmed_forward_of_comparable_writes hrun.clean hik hck (fun l hil hlk p x hx => ?_)
    (healedHeadCovers_iff.mpr (hcover y i k hik hi hk))
  exact nodesComparable_iff.mpr (hrun.compatible_of_le hsvc hck hc hxc (EventFrom.of_past hv hlk
    (honestCut_of_le hv hlk hck).2 hx (hi.event_past hv hil (hlk.trans_le hk.1)))).symm

end Consensus.EpbsGoldilocks

end
