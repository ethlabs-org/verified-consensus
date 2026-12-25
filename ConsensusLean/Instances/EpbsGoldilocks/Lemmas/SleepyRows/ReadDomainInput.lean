module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start

/-! # A later read of a reader, whose finalized block does not settle it

Directional read extension compares the confirmed reads of one reader at two ready cuts `i ≤ k`. If
the finalized block at `k` is at or above the earlier read, nothing is left to show. Otherwise the
earlier read is at or below the reader's record at `i`, which one of its own calls selected
(`later_covered_or_read`). `LaterRead` bundles this setting for the modules that show that the
output head at `k` covers the earlier read. `SameSlotRead` is the case that `k` is still in the
window of the slot of that selection. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **A ready read at the cut `k` after a read at `i` from the start on**, in a served sleepy run:
the finalized block at `k` does not cover the earlier confirmed read, and the entry `(j₀, q)` of the
reader selected its record at `i` as a confirmation of slot `s`. -/
structure LaterRead (r : (epbsSystem ep V).Run) (s₀ : Start) (y : V) (i k j₀ q s : Nat) : Prop where
  run : SleepyFrom r s₀
  service : ACService r s₀.gst r.2.horizon
  le : i ≤ k
  earlier : ReadFrom r s₀ y i
  later : ReadyCut r y k
  not_covered : ¬ RunExtends r (confirmedReadAtCut r y i)
    ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩
  lt : j₀ < i
  selected : SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed

/-- **A read at the cut `k` in the window of a selection of its own slot `s`**: before the cutoff of
slot `s + 1`, by the reader's clock and by the cut's time. -/
structure SameSlotRead (r : (epbsSystem ep V).Run) (y : V) (k j₀ s : Nat) : Prop where
  slot : s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀)
  cut_le : r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
  clock_lt : (Reads.atCut r y k).time < 4 * r.1.ΔAC * s + 6 * r.1.ΔAC

namespace LaterRead

variable {r : (epbsSystem ep V).Run} {s₀ : Start} {y : V} {i k j₀ q s : Nat}
  (h : LaterRead r s₀ y i k j₀ q s)
include h

/-- The reader is honest at the later cut. -/
theorem cut : HonestCut r y k := ⟨h.later.1, h.later.2.1⟩

/-- The selection is before the later cut. -/
theorem lt_later : j₀ < k := h.lt.trans_le h.le

end LaterRead

end Consensus.EpbsGoldilocks

end
