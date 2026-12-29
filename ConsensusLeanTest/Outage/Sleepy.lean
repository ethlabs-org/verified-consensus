module
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
import ConsensusLeanLayers.Slots.Certified
import ConsensusLeanLayers.Slots.CertifiedOccurs

public section

/-! # Goldilocks is correct when sleepy, at the numbers of a healthy setup

`GoldilocksCorrect` says it at the numbers of `goldilocksSleepyAdvert`. The outage examples use the
numbers of `goldilocksAdvert`, which ask for the same. -/

namespace Consensus.Goldilocks
open AsChainShape Model Layers.Slots

theorem sleepyCorrect_of_assumptions (S : Setup) (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
    (A : ContractAssumptions S) : SleepyCorrect (goldilocksLeaders S) (goldilocksAdvert A) :=
  fun V _ _ E rho hs => ((goldilocksCorrect.2 S hq).2.1 V E rho hs).imp_left fun h =>
    { sleepySafe := h.sleepySafe
      sleepyLive := fun cap g hcap hg => sleepyLive_of (K := goldilocksAdvert A)
        (Obligations.sleepyNumbers S A) rfl hcap (h.sleepyLive cap g hcap hg)
      persists := h.persists }

end Consensus.Goldilocks
end
