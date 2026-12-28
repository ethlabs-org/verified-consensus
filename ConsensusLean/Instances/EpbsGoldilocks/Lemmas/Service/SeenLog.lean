module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.CallLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd

public section

/-! # Which objects ingestion marks as seen -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- A message object is not a forwarding wrapper. -/
theorem not_forwarding_of_ac {o : Object p.n} {m : Message p.n} (hm : o.msg = .data (.ac m)) :
    ¬ Wire.Forwarding o := by
  rintro ⟨t, h | ⟨m', h⟩⟩ <;> rw [hm] at h <;> cases h

/-- An object that passes the seen, future-slot and dependency checks joins `seen`. -/
theorem ingest_seen_of_pass (L : Local ep p) {o : Object p.n} (ds : List (Item p.n × Nat))
    (hw : ¬ Wire.Forwarding o) (hs : o ∉ L.seen) (hf : ¬ futureSlot L o)
    (hd : ¬ missingDependency L o) : (ingest L o ds).seen = o :: L.seen :=
  ingest_seen_of_passed ⟨hw, hs, hf, hd⟩ ds

end Consensus.EpbsGoldilocks.CallLog

end
