module
public import ConsensusLeanTest.Outage.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.TraceDefs
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
import all ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
import all ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.ReadSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.PublishedBlocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.SleepyRows
import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Obligations.Main
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # Goldilocks: an outage with late messages and a transaction at stake

`goldilocks_lateOutage` is a run in the outage regime of `GoldilocksCorrect`. The block of an honest
proposer does not reach another honest node, awake throughout, before the outage ends, and a node
read a transaction as stable before the outage. In `goldilocks_lateOutage_growth` the reader of
that transaction is compromised later. `Run` says what these runs show and what they do not.

The construction is shared. It uses two facts of the protocol: a ready proposer releases its block
at the start of its slot and at no other time (`LeadersSend`), and every transaction that
a node reads is in a block that it has seen (`ReadsLeaders`). -/

namespace Consensus.Goldilocks
open Model AsChainShape Shape Simulation Blocks Outages

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V]

private theorem compiled_leadersSend {K : Advert} (hK : Obligations.SleepyNumbers S K.contract) :
    LeadersSend (shapeLeaders S) K V := by
  intro E rho hv hc n k hn hk t h0 hh hr
  have hV : 1 ≤ Fintype.card V := k.pos
  change rho.sel (ShapeRole.proposer n) = {k} at hk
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
  · refine (TableRule.released_block rho hv hs').1.trans ?_
    change (P.slot : Int) * (4 * E.ΔAC) = (n : Int) * (4 * E.ΔAC)
    rw [show P.slot = n from hs]

private theorem compiled_readsLeaders : ReadsLeaders (shapeLeaders S) V := by
  intro E rho hv hcau g v i hi hh x hx
  obtain ⟨hn, X, hview, hx⟩ := read_source S rho hv hi hh hx
  obtain ⟨j, t, -, ho⟩ := rho.released_of_causal hcau ⟨v, i, hi, hh, hview⟩ rfl
  refine ⟨_, hview, X.slot, X.proposer, ?_, rfl, fun t ht => ?_⟩
  · exact rho.authorized_iff.1 (rho.releasesAt_authorized j _ ho) _ (Obj.Contains.refl _) _ _ rfl
  · have hin := (TableRule.released_block rho hv ht).2
    change X.input = _ at hin
    change x ∈ decodeTxs X.input at hx
    rw [hin, decode_encodeTxs] at hx
    obtain ⟨s, h0, hs, hx⟩ := mem_mempool hx
    exact ⟨_, s, h0, hs, hx⟩

private theorem facts {K : Advert} (hK : Obligations.SleepyNumbers S K.contract) (V : Type)
    [Fintype V] [DecidableEq V] (hV : 0 < Fintype.card V) :
    LeadersSend (goldilocksLeaders S) K V ∧ ReadsLeaders (goldilocksLeaders S) V ∧
      ∀ E : Env V, CanLead (goldilocksLeaders S) (pubOf E) :=
  TableRule.of_compiled_led S (p := fun _ L _ => LeadersSend L K V ∧
      ReadsLeaders L V ∧ ∀ E : Env V, CanLead L (pubOf E))
    ⟨compiled_leadersSend hK, compiled_readsLeaders, fun E => exists_lead_selection (goldilocks S)
      (shapeLeaders_observes S) (fun pub s => congrFun (congrFun (shapeLeaders_role S) pub) s) E
      (fun _ => rfl) hV⟩

section Numbers
variable [S.Stock] {K : Advert} (hK : Obligations.SleepyNumbers S K.contract)
  (ha : K.params.Admissible) (hr : K.params.Room (Fintype.card V)) (h5 : 5 ≤ Fintype.card V)
  {Δ : Time} (hΔ : 1 < Δ) (k : Nat) (i : K.Idx)
include hK ha hr h5 hΔ

/-- An outage with late messages, at every advert with the sleepy numbers of the setup. -/
theorem lateOutage_of_numbers :
    ∃ (E : Env V) (rho : Model.Run (goldilocksFamily S) E) (T b₀ b₁ : Time) (u : V),
      StaticFaults rho.point ∧ (k : Time) * Δ ≤ T ∧
      LateOutage (goldilocksLeaders S) K Δ i rho T b₀ b₁ u :=
  have ⟨h1, h2, h3⟩ := facts hK V (by omega)
  exists_lateOutage ha hr (by omega) (Obligations.Growing.goldilocks_sleepyCorrect S hK)
    h1 h2 h3 rfl rfl hΔ k i

/-- The same with growing faults. -/
theorem lateOutage_growth_of_numbers :
    ∃ (E : Env V) (rho : Model.Run (goldilocksFamily S) E) (T b₀ b₁ : Time) (u : V) (κ : Time),
      (k : Time) * Δ ≤ T ∧ LateOutage (goldilocksLeaders S) K Δ i rho T b₀ b₁ u ∧ T < κ ∧
      u ∈ rho.point.faultyAt κ ∧
      ∃ w t, b₁ + delays rho K.params.recovery ≤ t ∧ κ ≤ t ∧ t ≤ rho.horizon ∧
        rho.point.Ready (delays rho K.params.catchUp) w t :=
  have ⟨h1, h2, h3⟩ := facts hK V (by omega)
  exists_lateOutage_growth ha hr (by omega) (Obligations.Growing.goldilocks_sleepyCorrect S hK)
    h1 h2 h3 rfl rfl hΔ k i

end Numbers

/-- With an outage budget of 15 delays or more (`k ≥ 5`) a transaction can be read as available
within the outage, if there were none. -/
private theorem budget_covers (A : ContractAssumptions S) (hk : 5 ≤ S.k) :
    ∃ i, (goldilocksAdvert A).params.latency .available i + 2 ≤
      (goldilocksAdvert A).params.budget := by
  refine ⟨⟨1, A.deepAdmits_one⟩, ?_⟩
  change 4 * 1 + 6 + 2 ≤ 4 * S.k - 5
  omega

variable (S) (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn) (A : ContractAssumptions S)
  (V : Type) [Fintype V] [DecidableEq V]
  (hr : (goldilocksAdvert A).params.Room (Fintype.card V)) {Δ : Time} (hΔ : 1 < Δ) (k : Nat)
  (i : (goldilocksAdvert A).Idx)
include hq hr hΔ

/-- **A Goldilocks outage with late messages and a transaction at stake**, at every delay above 1,
armed as late as wished and at every leader window `i`. At `S.k ≥ 5` the outage is also noticed:
without it, another node reads a transaction as available that it does not read. -/
theorem goldilocks_lateOutage :
    ∃ (E : Env V) (rho : Model.Run (goldilocksFamily S) E) (T b₀ b₁ : Time) (u : V),
      StaticFaults rho.point ∧ (k : Time) * Δ ≤ T ∧
      LateOutage (goldilocksLeaders S) (goldilocksAdvert A) Δ i rho T b₀ b₁ u ∧
      (5 ≤ S.k → Noticed (goldilocksLeaders S) (goldilocksAdvert A) rho b₀ b₁) := by
  have : S.Stock := ⟨hq⟩
  have h5 := (Obligations.meetsObligations_optimalFaultTolerance S A).room_iff _ |>.1 hr
  obtain ⟨E, rho, T, b₀, b₁, u, hs, hT, h⟩ := lateOutage_of_numbers
    (Obligations.sleepyNumbers S A) (Obligations.meetsObligations_admissible S A) hr h5 hΔ k i
  exact ⟨E, rho, T, b₀, b₁, u, hs, hT, h, fun hk => h.noticed (budget_covers A hk)⟩

/-- **The same with growing faults**: the reader `u` is compromised at `κ`, after it read the
transaction, and another node is ready after both that and the recovery point. -/
theorem goldilocks_lateOutage_growth :
    ∃ (E : Env V) (rho : Model.Run (goldilocksFamily S) E) (T b₀ b₁ : Time) (u : V) (κ : Time),
      (k : Time) * Δ ≤ T ∧
      LateOutage (goldilocksLeaders S) (goldilocksAdvert A) Δ i rho T b₀ b₁ u ∧ T < κ ∧
      u ∈ rho.point.faultyAt κ ∧
      ∃ w t, b₁ + delays rho (goldilocksAdvert A).params.recovery ≤ t ∧ κ ≤ t ∧ t ≤ rho.horizon ∧
        rho.point.Ready (delays rho (goldilocksAdvert A).params.catchUp) w t := by
  have : S.Stock := ⟨hq⟩
  have h5 := (Obligations.meetsObligations_optimalFaultTolerance S A).room_iff _ |>.1 hr
  exact lateOutage_growth_of_numbers (Obligations.sleepyNumbers S A)
    (Obligations.meetsObligations_admissible S A) hr h5 hΔ k i

end Consensus.Goldilocks
end
