module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog

public section

/-! # Which objects ingestion marks as seen -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

theorem noteProposals_seen (L : Local ep p) (os) (ds : List (Item p.n × Nat)) :
    (noteProposals L os ds).seen = L.seen := rfl

/-- A message object is not a forwarding wrapper. -/
theorem not_forwarding_of_ac {o : Object p.n} {m : Message p.n} (hm : o.msg = .data (.ac m)) :
    ¬ Wire.Forwarding o := by
  rintro ⟨t, h | ⟨m', h⟩⟩ <;> rw [hm] at h <;> cases h

/-- An object that passes the seen, future-slot and dependency checks joins `seen`. -/
theorem ingest_seen_of_pass (L : Local ep p) {o : Object p.n} (ds : List (Item p.n × Nat))
    (hw : ¬ Wire.Forwarding o) (hs : o ∉ L.seen) (hf : ¬ futureSlot L o)
    (hd : ¬ missingDependency L o) : (ingest L o ds).seen = o :: L.seen := by
  classical
  unfold ingest
  simp only [hw, hs, hf, hd, ite_false]
  repeat' split
  all_goals rfl

/-- Ingestion adds at most the ingested object to `seen`. -/
theorem ingest_seen (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (ingest L o ds).seen = L.seen ∨ (ingest L o ds).seen = o :: L.seen := by
  classical
  by_cases hw : Wire.Forwarding o
  · left; unfold ingest; simp only [hw, ite_true]
  by_cases hs : o ∈ L.seen
  · left; unfold ingest; simp only [hw, hs, ite_true, ite_false]
  by_cases hf : futureSlot L o
  · left; unfold ingest; simp only [hw, hs, hf, ite_true, ite_false]
  by_cases hd : missingDependency L o
  · left; unfold ingest; simp only [hw, hs, hf, hd, ite_true, ite_false]
  exact Or.inr (ingest_seen_of_pass L ds hw hs hf hd)

end Consensus.EpbsGoldilocks.CallLog

end
