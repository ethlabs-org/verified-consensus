module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Accountable
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedAccountable
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Valset.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.HeldChains

public section

/-! # Stock supplier for selected shared-snapshot accountability

This adapter is separate from the stock Solution-path ancestry proof so its
selected interface and weighted arithmetic do not enter that proof's import closure.
-/

namespace Consensus.Goldilocks.Growing.GoldilocksRun

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

end Consensus.Goldilocks.Growing.GoldilocksRun
end
