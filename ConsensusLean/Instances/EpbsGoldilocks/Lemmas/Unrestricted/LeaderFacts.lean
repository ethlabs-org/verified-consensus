module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Lemmas.Model.LeaderFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ReadSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.Causal
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What the outage runs use of ePBS

The facts of `Lemmas/Model/LeaderFacts` for ePBS, and the admissible parameters. -/

namespace Consensus.EpbsGoldilocks.Correct
open Model Family FGProjection FGProjection.Calls FGProjection.RunCuts Outages

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- A ready proposer releases its beacon block at the start of its slot and at no other time. -/
theorem leadersSend : LeadersSend (epbsLeaders ep) (epbsAdvert ep) V := by
  intro E rho hv hc n k hn hk t h0 hh hr
  have ht : t = 4 * E.ΔAC * n := by
    change (n : Int) * (4 * E.ΔAC) = 4 * E.ΔAC * (n : Int)
    ring
  change rho.sel (Role.proposer n) = {k} at hk
  obtain ⟨i, B, ⟨he, o, ho, it, hm, ha, -⟩, hp, hs, -⟩ :=
    ready_proposer_proposes (r := ⟨E, rho⟩) hv hn (k := k) (by
      change k ∈ rho.sel (Role.proposer n)
      rw [hk]; exact Finset.mem_singleton_self k) (by rw [← ht]; exact ⟨h0, hh, hr⟩)
  rw [hp, hs] at ha he
  refine ⟨o, ⟨i, Or.inl (ht ▸ he), ho⟩, ?_, ?_, fun s hs' => ?_⟩
  · obtain ⟨auth, msg, cs⟩ := o
    change auth = _ at ha
    subst ha
    rfl
  · obtain ⟨auth, msg, cs⟩ := o
    change auth = _ at ha
    change msg = _ at hm
    subst ha hm
    rintro ⟨a, h, -⟩
    cases h
  · rw [ht]
    exact (released_proposer_item_tick (r := ⟨E, rho⟩) hs' hm ha).2.1

/-- Every transaction that a node reads is in a block that it has seen, or in the payload of the
bid that the block carries. -/
theorem readsLeaders : ReadsLeaders (epbsLeaders ep) V := by
  intro E rho hv hcau g v i hi hh x hx
  obtain ⟨o, ho, k, s, ha, d, -, hod, -, u, hu, hsent⟩ := read_source rho hx
  have hsg : rho.signerOf o = some (rho.key k) := by
    obtain ⟨auth, msg, cs⟩ := o
    change auth = _ at ha
    subst ha
    rfl
  obtain ⟨j, t, -, hr⟩ := rho.released_of_causal hcau ⟨v, i, hi, hh, ho⟩ hsg
  refine ⟨o, ho, s, k, rho.authorized_iff.1 (rho.releasesAt_authorized j _ hr) _
    (Obj.Contains.refl _) _ _ ha, hsg, fun t ⟨j, hse, hr⟩ => ?_⟩
  -- what the block carries was released by then
  obtain ⟨j', t', hj', hse', hr'⟩ := Run.signedBefore_iff.1 (Run.safeBefore_iff.1
    ((rho.causal_safe hcau j).2 o hr) d hod) u hu
  obtain ⟨z, h0, hz, hx⟩ := mem_mempool (hsent j' t' hse' hr')
  refine ⟨u, z, h0, hz.trans ?_, hx⟩
  rw [← sendsAt_time rho hse', ← sendsAt_time rho hse]
  exact evTime_mono rho hv (Nat.lt_succ_iff.1 hj')

omit [DecidableEq V] in
/-- One validator can propose in every slot, under one committee. -/
theorem canLead (E : Env V) : CanLead (epbsLeaders ep) (pubOf E) := by
  classical
  obtain ⟨C, hC⟩ := SelSpec.admits_exists (.sized ep.headSeats : SelSpec (Fintype.card V))
  refine ⟨C, fun q => ?_⟩
  obtain ⟨sel, h, hp, hs⟩ := Correct.witness_selection (ep := ep) E C hC q
  exact ⟨sel, h, hp, fun t => Finset.map_injective (Fintype.equivFin V).symm.toEmbedding
    (hs (Fintype.equivFin V).symm t)⟩

/-- The advertised parameters are admissible, at any timeout. -/
theorem admissible : (epbsAdvert ep).params.Admissible := by
  have := ep.two_le_k
  exact {
    catchUp_pos := by change 1 ≤ 19; decide
    θ_range := by change (0 : ℚ) ≤ 1 / 2 ∧ (1 / 2 : ℚ) < 1; norm_num
    β_range := by change (0 : ℚ) < 1 / 3 ∧ (0 : ℚ) < 1 / 2; norm_num
    α_range := by change (1 / 3 : ℚ) ≤ 1 / 3 ∧ (1 / 3 : ℚ) ≤ 1; norm_num
    budget_pos := by change 1 ≤ 4 * ep.k - 5; omega }

end Consensus.EpbsGoldilocks.Correct
end
