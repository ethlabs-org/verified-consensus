module
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
public import ConsensusLean.Lemmas.Model.LeaderFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.ReadSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.PublishedBlocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.ReleasedBlock
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Model.Causal
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # What the outage runs use of Goldilocks

`compiled_leadersSend` and `compiled_readsLeaders`: the two facts of `Lemmas/Model/LeaderFacts` for
the compiled chain shape, the first at any advert with the sleepy numbers. -/

namespace Consensus.Goldilocks
open Model AsChainShape Shape Simulation Blocks Outages

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V]

/-- A ready proposer releases its block at the start of its slot and at no other time. -/
theorem compiled_leadersSend {K : Advert} (hK : Obligations.SleepyNumbers S K.contract) :
    LeadersSend (shapeLeaders S) K V := by
  unfold LeadersSend
  simp -zeta only [shapeLeaders_role, shapeLeaders_grid]
  intro E rho hv hc n k hn hk t h0 hh hr
  have hV : 1 ≤ Fintype.card V := k.pos
  have htn : t = (S.params (pubOf E) hV).ts n := by
    change (n : Int) * (4 * E.ΔAC) = 4 * E.ΔAC * (n : Int)
    ring
  obtain ⟨j, P, hmem, hP, ht, hs, -⟩ := Obligations.Growing.duty_proposal_at S V ⟨E, rho⟩ hV
    hv hc (hK.catchUp_le ⟨E, rho⟩ hV) (hold := 0) hn (htn.symm.trans_le hh)
    ⟨⟨k, by dsimp only; rw [hk]; exact Finset.mem_singleton_self k⟩, fun k' hk' => by
      dsimp only at hk' ⊢
      rw [hk, Finset.mem_singleton] at hk'
      subst hk'
      exact ⟨hr, fun hf => hr.1 (rho.faultyAt_mono ((min_le_left _ _).trans (add_zero _).le) hf)⟩⟩
  have hlead : runProposer S rho hV n = k := by
    have : runProposer S rho hV n ∈ rho.sel (ShapeRole.proposer n) := by
      rw [runProposer_eq S rho hV]
      split
      · exact Finset.min'_mem _ _
      · rename_i h
        exact absurd (hk ▸ Finset.singleton_nonempty k) h
    rw [hk] at this
    exact Finset.mem_singleton.1 this
  rw [hlead] at hP hmem
  have hrel := simTraceAt_block_released S rho hV hv.toStructuralValid k j P
    (by rw [ht]; simpa using hmem) hP.1
  rw [ht, ← htn] at hrel
  have hprop : P.proposer = k := hP.2.1
  refine ⟨_, hrel, ?_, ?_, fun s' hs' => ?_⟩
  · change some (rho.key P.proposer) = _
    rw [hprop]
  · exact id
  · refine (released_block rho hv hs').1.trans ?_
    change (P.slot : Int) * (4 * E.ΔAC) = (n : Int) * (4 * E.ΔAC)
    rw [show P.slot = n from hs]

/-- Every transaction that a node reads is in a block that it has seen. -/
theorem compiled_readsLeaders : ReadsLeaders (shapeLeaders S) V := by
  unfold ReadsLeaders
  simp only [shapeLeaders_role]
  intro E rho hv hcau g v i hi hh x hx
  obtain ⟨hn, X, hview, hx⟩ := read_source S rho hv hi hh hx
  obtain ⟨j, t, -, ho⟩ := rho.released_of_causal hcau ⟨v, i, hi, hh, hview⟩ rfl
  refine ⟨_, hview, X.slot, X.proposer, ?_, rfl, fun t ht => ?_⟩
  · exact rho.authorized_iff.1 (rho.releasesAt_authorized j _ ho) _ (Obj.Contains.refl _) _ _ rfl
  · have hin := (released_block rho hv ht).2
    change X.input = _ at hin
    change x ∈ decodeTxs X.input at hx
    rw [hin, decode_encodeTxs] at hx
    obtain ⟨s, h0, hs, hx⟩ := mem_mempool hx
    exact ⟨_, s, h0, hs, hx⟩

end Consensus.Goldilocks
end
