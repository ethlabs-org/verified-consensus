module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog

public section

/-! # An FG attestation passes ingestion's future-slot and dependency checks -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

theorem not_forwarding_of_fg {o : Object p.n} {a : Goldilocks.FG.Att p.n}
    (hm : o.msg = .data (.fg a)) : ¬ Wire.Forwarding o := by
  rintro ⟨t, h | ⟨m', h⟩⟩ <;> rw [hm] at h <;> cases h

theorem not_futureSlot_of_fg {L : Local ep p} {o : Object p.n} {a : Goldilocks.FG.Att p.n}
    (hm : o.msg = .data (.fg a)) : ¬ futureSlot L o := by
  rintro (⟨v, h, -⟩ | ⟨v, h, -⟩ | ⟨i, h, -⟩) <;> rw [hm] at h <;> cases h

theorem not_missingDependency_of_fg {L : Local ep p} {o : Object p.n}
    {a : Goldilocks.FG.Att p.n} (hm : o.msg = .data (.fg a)) : ¬ missingDependency L o := by
  rintro ⟨i, _, _, _, h, -⟩; rw [hm] at h; cases h

end Consensus.EpbsGoldilocks.CallLog

end
