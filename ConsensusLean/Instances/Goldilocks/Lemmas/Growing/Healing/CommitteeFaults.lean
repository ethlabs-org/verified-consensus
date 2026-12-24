module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CommitteeFaults

public section

/-! # The committee half bound from the committee fault bound

`CommitteeHalfUpTo.of_faults`: with `βK ≤ 1/2`, the committee fault bound leaves fewer than half of
each slot committee from `ḡ` by `b` faulty at every `d ∈ [0, b]`. The finite reset record
(`ResetPremisesUpTo`) and the reset-free bound (`committeeHalf_of_committeeFaults`) both take it.
-/

namespace Consensus.Goldilocks.Healing.Growing

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}

/-- **The committee half bound from the committee fault bound** at a fraction of at most `1/2`, at
the slot committees of the run. -/
theorem CommitteeHalfUpTo.of_faults {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {g b : Time}
    (hfacts : Compose.Growing.CommitteeFacts tr H (Generic.dictOfTime sp cm))
    (hpos : 0 < sp.committeeSize) (hβ : βK ≤ 1 / 2)
    (hcf : Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g b) :
    CommitteeHalfUpTo tr H (Generic.dictOfTime sp cm) g b :=
  ⟨hfacts, fun s hgs hsb _ hd0 hdb =>
    ProtocolBlocks.committee_cs2_at hcf hβ hpos (hfacts.hsize s) hgs hsb hd0 hdb⟩

end Consensus.Goldilocks.Healing.Growing

end
