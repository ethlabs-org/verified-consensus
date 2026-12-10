module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Released

@[expose] public section

/-! # Healthy kit: the kernel check of HK

The facts the bundles read from HK: the simulation and validity checks (`HKOk`), the end cuts
(`EndOk`) and the concrete reads of G5(a). Each fact is decided by its own kernel evaluation of the
run; this module needs a large-memory job (see `HK.lean`). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

-- The checks run one after another: in parallel their peaks add up.
set_option Elab.async false

/-- G5(a): `v0` reads `(B1, FULL)` on its confirmed chain at the end of time `10`, and B1's
payload was released by then. -/
def G5aFacts : Prop := (BH 1, Status.full) ∈ chainC (worldH 10 0).S ∧ availH (payloadId (BH 1)) 10

noncomputable instance : Decidable G5aFacts := by unfold G5aFacts; infer_instance

/-! Each fact is its own kernel check. One combined check shares the run's evaluation but keeps
every cached term alive at once and exceeds 26 GB; separate checks peak at the largest one. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of the run, whose length the elaborator's heartbeats do not bound.
theorem hkOk : HKOk := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of the run, whose length the elaborator's heartbeats do not bound.
theorem endOk : EndOk := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of the run, whose length the elaborator's heartbeats do not bound.
theorem g5aFacts : G5aFacts := by decide +kernel

end Consensus.EpbsGoldilocks.Healthy

end
