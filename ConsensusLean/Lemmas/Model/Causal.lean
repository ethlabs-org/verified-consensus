module
public import ConsensusLean.Lemmas.Model.Canonical.Construction
public import ConsensusLean.Lemmas.Model.Protection

public section

/-! # Causal runs convict nobody

Every signed object in a causal run has genuine release provenance, even
after its signer is compromised. With an idle slashing guard (`Run.GuardIdle`)
there is therefore no conflicting evidence for any validator. -/

namespace Consensus.Model

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    {E : Env V}

namespace Run

variable (rho : Run F E)

/-- In a causal run every observed signature has genuine release provenance. -/
theorem released_of_causal (hc : rho.Causal) {o : (protoOf F E).Object}
    (ho : o ∈ rho.Observed) {u : V} (hs : rho.signerOf o = some u) :
    ∃ j t, rho.SendsAt u j t ∧ o ∈ rho.releasesAt j := by
  obtain ⟨v, i, _, _, hov⟩ := ho
  obtain ⟨p, hp, hpo⟩ := (mem_closure_iff _ _).mp hov
  have hsafe := (rho.causal_safe hc i).1 v p hp
  obtain ⟨j, t, _, hj, hr⟩ :=
    signedBefore_iff.mp (safeBefore_iff.mp hsafe o hpo) u hs
  exact ⟨j, t, hj, hr⟩

theorem not_slashable_of_causal (hc : rho.Causal) (hg : rho.GuardIdle) (x : V) :
    ¬ rho.Slashable rho.Observed x :=
  rho.not_slashable_of_released hg fun _ ho hs => rho.released_of_causal hc ho hs

end Run

end Consensus.Model
end
