module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FastLockRenewal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Fast candidate retention for selected executions

The AC run supplies lock transitions and honest vote provenance. Held-store
geometry transports their frame witnesses without stock FG reachability.
-/

namespace Consensus.Goldilocks.Healing.Growing
open AC (ACParams Payload)
open Compose (VoteCompat voteCompat_iff)

variable {sp : ACParams} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {ini : Fin sp.n → (goldilocksNode sp).State} {horizon : Time}
  {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}

end Consensus.Goldilocks.Healing.Growing
end
