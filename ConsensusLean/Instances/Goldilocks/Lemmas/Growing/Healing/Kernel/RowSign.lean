module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.PrefixSteps
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo

public section

/-! # Uniqueness of a signing within one honest client prefix -/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- Signing uniqueness read on the signer's own honest observation prefix. -/
theorem sign_unique_at
    {ini} {H : Time → Set (Fin sp.n)}
    (rc : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {v : Fin sp.n} {d d' : Nat} {att : FG.Att sp.n}
    (hv : v ∈ H (tr.time d)) (hdd : d' ≤ d)
    (hs : tr.SignAt v d' att) (hs' : tr.SignAt v d att) : d' = d := by
  exact Healing.sign_unique (rc.upTo (rc.time_nonneg d)) hv
    ((RunTrace.upTo_signAt tr).mpr ⟨rc.time_mono hdd, hs⟩)
    ((RunTrace.upTo_signAt tr).mpr ⟨le_rfl, hs'⟩)

end Consensus.Goldilocks.Healing.Growing.KernelProof

end
