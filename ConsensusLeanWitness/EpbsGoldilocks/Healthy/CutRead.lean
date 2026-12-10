module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Cuts

@[expose] public section

/-! # Healthy kit: reads at end cuts

The node state the run reads at the end cut of each time is the kit's world at that time
(`atCut_cutH`), and the AC state of a kit location is its symbolic AC state (`loc_ac`). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- The sample key of an envelope. -/
def envKey (P : Envelope N) : PayloadId := ⟨P.slot, P.root, P.payload⟩

variable {hz : Nat}

theorem events_RH : (RHof hz).2.events = esOf hz := rfl

theorem atCut_cutH (h : HKOkOf hz) {z : Nat} (hzz : z < hz + 1) (v : VH) :
    Reads.atCut (RHof hz) v (cutH z) = (worldH z v).S.loc (worldH z v).rc := by
  change ((runH (esOf hz) hz).stateBefore (cutH z) v).st = _
  rw [stateBefore_cutH h hzz]; rfl

theorem loc_ac (S : Sym) (rc : List (Family.ReleaseCheck N)) : (S.loc rc).node.ac = S.ac := rfl

end Consensus.EpbsGoldilocks.Healthy

end
