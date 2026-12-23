module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Truncate
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

/-- A step of the node keeps the observations. -/
private theorem samples_inv {p : Public} {hn : 0 < p.n} (k : Fin p.n)
    (S : List (SampleObs × Time)) :
    NodeInv (ep := ep) (hn := hn) k fun st => S ⊆ st.ac.observations :=
  fun _ _ hs h => List.Subset.trans h hs.payload.2

theorem samples_recordOwn {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    L.node.ac.observations ⊆ (Family.recordOwn L o ds).node.ac.observations :=
  ((samples_inv (hn := Nat.zero_lt_of_lt L.key.isLt) L.key _).toDuty.recordOwn
    ⟨rfl, List.Subset.refl _⟩ trivial).2

/-- Observations, including those recorded on own release, persist through restarts. -/
theorem samples_mono (ρ : Run (epbsFamily ep) E) (v : V) {i j : Nat} (hij : i ≤ j) :
    Reads.samples (Reads.atCut ⟨E, ρ⟩ v i).node.ac ⊆
      Reads.samples (Reads.atCut ⟨E, ρ⟩ v j).node.ac :=
  (samples_inv (hn := Nat.zero_lt_of_lt (ρ.ownKey v).isLt) _ _).later (rho := ρ) hij
    (List.Subset.refl _)

end Consensus.EpbsGoldilocks

end
