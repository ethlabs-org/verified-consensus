module
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ReleaseGap

public section

/-! # The signing and release gaps from the contract assumptions

`HealthyAssumptions.sign_liveness` gives every validator a signing time divisible by `ΔAC` in
`[t, t + (G + 1)·ΔAC)` from every `t ≥ 0`. At the node parameters `S.params pub hn` the delay is
`ΔAC` and the public times are its multiples, so this is the calendar's signing gap
(`signGapAt_of_assumptions`); likewise `HealthyAssumptions.release_liveness` is the release
schedule's release gap (`releaseGapAt_of_assumptions`).

The final gap `finalSlots` is `releaseFinalSlots fgSlots releaseGap signGap`
(`HealthyAssumptions.finalSlots_eq`), so the arithmetic of `ReleaseGap` applies to the
assumption set: the timeout pays `4·fgSlots + R + G ≤ 4·δ_t`
(`HealthyAssumptions.fgSlots_releaseGap_signGap_le`). -/

namespace Consensus.Goldilocks.Obligations
open AsChainShape
open Consensus.Model (Public)

/-- The setup's signing calendar has signing gap `A.signGap` from time `0` on. -/
theorem signGapAt_of_assumptions {S : Setup} (A : HealthyAssumptions S) (pub : Public)
    (hn : 1 ≤ pub.n) :
    SignGapAt (S.params pub hn).toParams (S.sign pub) A.signGap 0 :=
  fun y t ht => A.sign_liveness pub y t ht

/-- The setup's release schedule has release gap `A.releaseGap` from time `0` on. -/
theorem releaseGapAt_of_assumptions {S : Setup} (A : HealthyAssumptions S) (pub : Public)
    (hn : 1 ≤ pub.n) :
    ReleaseGapAt (S.params pub hn).toParams (S.release pub) A.releaseGap 0 :=
  fun y t ht => A.release_liveness pub y t ht

end Consensus.Goldilocks.Obligations
