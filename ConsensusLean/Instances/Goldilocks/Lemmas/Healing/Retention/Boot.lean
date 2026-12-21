module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Finality
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Prefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # Goldilocks Healing, HR.4: the base case, activation, the vote premises and the records

HBoot (`boot_caches`), the label bound, the carries
from a finalized ancestor (`first_carry_of_finalized_anc`, `later_carry_of_finalized_anc`), half
the committee (`half_committee`).

Proved here: the label bound, half the committee, both carries (relay after
the GST, `Retention/Relay`) and HBoot's caches from G1.2 over the run
(`finalized_anc_of_height_lt_of_run`, `Retention/Finality`). -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n}
  {tr : GoldilocksTrace sp} {K : AC.CommitteeDict sp.n} {H : Set (Fin sp.n)}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {g ΔF a : Time}

/-! ### The base case, the vote premises and the records -/

end Consensus.Goldilocks.Healing

end
