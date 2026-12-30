module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Ticks

@[expose] public section

/-! # Healthy kit: released envelopes

`availOf hz b τ`: some envelope of payload `b` was released in the run to the horizon `hz` by `τ`
(`availH` for HK). The G5 bundles read it as a fact about the run: the payload of a FULL edge was
actually released by the read. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- The envelopes of a list of releases: payload key and release time. -/
def envOfRel (R : Rel) : List (PayloadId × Time) :=
  R.filterMap fun x =>
    match x.2.2.msg with
    | .data (.ac (.envelope P)) => some (envKey P, x.2.1)
    | _ => none

/-- The envelopes the run to the horizon `hz` releases. -/
noncomputable def envRel (hz : Nat) : List (PayloadId × Time) := envOfRel (relOf w0 (esOf hz))

/-- Availability from a list of envelope releases: one of the payload was released by the time. -/
def availL (L : List (PayloadId × Time)) (b : PayloadId) (τ : Time) : Prop :=
  ∃ x ∈ L, x.1 = b ∧ x.2 ≤ τ

instance (L : List (PayloadId × Time)) (b : PayloadId) (τ : Time) : Decidable (availL L b τ) := by
  unfold availL; infer_instance

/-- The kit's availability: an envelope of the payload was released by the time. -/
def availOf (hz : Nat) (b : PayloadId) (τ : Time) : Prop := availL (envRel hz) b τ

noncomputable instance (hz : Nat) (b : PayloadId) (τ : Time) : Decidable (availOf hz b τ) := by
  unfold availOf; infer_instance

/-- HK's availability. -/
abbrev availH : PayloadId → Time → Prop := availOf 18

end Consensus.EpbsGoldilocks.Healthy

end
