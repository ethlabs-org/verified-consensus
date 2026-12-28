module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyAssumptions
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Effective
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.MassExit
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Split
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Goldilocks
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.ChangesOccur
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.FinalWindows
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Healthy
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Occurs
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Offline
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
import ConsensusLean.Instances.Goldilocks.Proofs.Always.Main
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # Goldilocks is correct with every policy that hands over and settles

The guarantees under the regimes hold because the healthy, sleepy and outage proofs of Goldilocks
hold for any quorum rule. A policy has to supply two facts about chains: `HandsOver` gives
accountability, and turns a bound on the weight of the tables in use into the facts about the rule;
`Settles r` makes requests take effect. `goldilocks_split` speaks about the chains of the Goldilocks
node, and `goldilocks_with` about the sets that it shows. -/

namespace Consensus.Goldilocks.TableRule
open Model AsChainShape Obligations

variable {M : Mechanism} {r : Nat}

/-- Requests are finalized by the final deadline (`Requested`), on every valid run. -/
private theorem goldilocks_requestedRow (hM : M.HandsOver) {S : Setup} (hS : S.quorum = M.quorum)
    (A : HealthyAssumptions S) {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (goldilocksFamily S) E) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (i : (healthyAdvert A).Idx) (gst : Time)
    (service : HealthyService (healthyAdvert A) rho gst)
    (bound : FaultsBelow (healthyAdvert A) M (goldilocksHost S (pubOf E) hn) rho)
    (led : LedOn (goldilocksLeaders S) (healthyAdvert A) rho .final i
      (readyFrom (healthyAdvert A) rho gst) rho.horizon) :
    Requested (healthyAdvert A) (goldilocksHost S (pubOf E) hn) rho i gst :=
  (goldilocks_requested S hS hM E hn le_rfl rho hv rfl
    (goldilocks_healthyLive S hS hM A rho hv _ _ rfl i gst ⟨service, fun _ => bound⟩
      led)).resolve_right hc

/-- The two healthy rows that the examples use (`HealthyRows`), on every valid run. -/
theorem goldilocks_healthyRows (hM : M.HandsOver) {S : Setup} (hS : S.quorum = M.quorum)
    (A : HealthyAssumptions S) {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (goldilocksFamily S) E) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (i : (healthyAdvert A).Idx) (gst : Time) :
    HealthyRows (goldilocksLeaders S) (healthyAdvert A) M (goldilocksHost S (pubOf E) hn)
      ((healthyAdvert A).params.latency .final) rho i gst where
  requested service bound led _ _ _ awake x t t' hx hd hle hh calm v :=
    requested_iff.1 (goldilocks_requestedRow hM hS A hn rho hv hc i gst service bound led) x t t' hx
      hd hle hh v ⟨by change v ∉ rho.faultyAt t'; rw [calm]; exact Finset.notMem_empty _,
        fun _ _ _ => awake _ _⟩
  fresh service bound led :=
    have h : 1 ≤ (healthyAdvert A).params.latency .final i := Nat.le_add_left 1 _
    ⟨_, _, by omega, by omega, goldilocks_freshFinal hS hM A rho hn hv hc service bound led⟩

/-- Goldilocks is correct, with the guarantees in the groups of a fixed validator
set. -/
theorem goldilocks_split (hM : M.HandsOver) (one : 1 ≤ r) (settles : M.Settles r) (S : Setup)
    (hS : S.quorum = M.quorum) (A : HealthyAssumptions S) :
    let L := goldilocksLeaders S
    let K := healthyAdvert A
    let N := goldilocksHost S
    Split.Correct (goldilocksTxs S) L K M (settleBy r K) N ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) (E : Env V)
      (rho : Model.Run (goldilocksFamily S) E), rho.StructuralValid →
      ∀ g, schema.output .final = some g →
        (SharedAccountable K M (N (Model.pubOf E) hn) rho g ∧
          ExactRead (N (Model.pubOf E) hn) rho g) ∨ rho.HashCollision := by
  have ho := Obligations.meetsObligations_optimalFaultTolerance S A
  have hα : (healthyAdvert A).params.α ≤ 1 / 3 := le_rfl
  refine ⟨⟨Obligations.meetsObligations_admissible S A, ho, rfl, hM.forward,
    fun pub hn => ⟨rfl, host_counts hS⟩, fun V _ _ hn => ⟨fun E rho hs => ?_,
      fun hr => ⟨weighted_occurs S A M hS V hr,
        goldilocks_changesOccur one S hS hM settles A V hn hr fun _ rho hv hc i =>
          goldilocks_healthyRows hM hS A hn rho hv hc i 0⟩⟩⟩,
    fun V _ _ hn E rho hs g hg => goldilocks_shared_accountable S hS hM E hn hα rho hs hg⟩
  have hK := sleepyNumbers S A
  have acc := fun g hg => goldilocks_shared_accountable S hS hM E hn
    (K := healthyAdvert A) (g := g) hα rho hs hg
  refine ⟨goldilocks_always rho hs fun g hg => (acc g hg).imp_left fun h => h.1.weight, {
    included := or_failure_of_valid hs fun hv _ => goldilocks_included _ E hn rho hv
    read := fun g hg => (acc g hg).imp_left fun h _ _ hi _ hx => h.2.mem hi hx },
    or_failure_of_valid hs fun hv hc => ⟨{
      sleepySafe := fun cap g hcap hg h =>
        (goldilocks_sleepySafe S hS hK rho hn hv cap g hcap hg h).resolve_right hc
      sleepyLive := fun cap g hcap hg i h led =>
        (goldilocks_sleepyLive S hS hK rho hn hv cap g hcap hg i h led).resolve_right hc
      persists := fun g hg T b₀ b₁ h =>
        (goldilocks_persists S hS hK rho hn hv g hg T b₀ b₁ h).resolve_right hc }, {
      healthyLive := fun cap g hg i gst h led =>
        (goldilocks_healthyLive S hS hM A rho hv cap g hg i gst h led).resolve_right hc
      healedSafe := fun cap g hcap hg i gst h led =>
        (goldilocks_healedSafe S hS hM A rho hv cap g hcap hg i gst h led).resolve_right hc }, {
      requested := fun i gst service bound led => requested_iff.1
        (goldilocks_requestedRow hM hS A hn rho hv hc i gst service bound led)
      effective := fun i gst service bound led _ _ _ _ hu hj hr ht =>
        goldilocks_effective hS hM A rho hn hv hc service bound led one settles hu hj hr ht }⟩⟩

/-- **The always guarantees need no assumption set**: they hold for every setup that counts with a
policy that hands over. -/
theorem goldilocks_alwaysCorrect (hM : M.HandsOver) (S : Setup) (hS : S.quorum = M.quorum) :
    Dynamic.AlwaysCorrect (views M (goldilocksHost S)) (goldilocksTxs S) (1 / 3) := by
  intro V _ _ E rho hs
  -- accountability is stated at an advert, of which it reads `α` alone
  let K : Advert := ⟨Unit, ⟨()⟩, Params.standard 1 0 0 (fun _ _ => 0) (fun _ _ => 0),
    fun _ _ => ⟨Blocks.Pattern.single, 1, 0⟩⟩
  have h := fun hn g hg => goldilocks_shared_accountable S hS hM E hn (K := K) (g := g) le_rfl
    rho hs hg
  exact ⟨goldilocks_always rho hs fun g hg => accountable_view rfl
      fun hn => (h hn g hg).imp_left And.left,
    requestsRead_view fun hn g hg => (h hn g hg).imp_left
      fun q _ _ hi _ hx => q.2.mem hi hx⟩

/-- **The sleepy guarantees need no assumption set**, and no fact about the policy. -/
theorem goldilocks_sleepyViews (S : Setup) (hS : S.quorum = M.quorum) :
    Dynamic.SleepyCorrect (goldilocksLeaders S) (goldilocksSleepyAdvert S)
      (views M (goldilocksHost S)) := by
  intro V _ _ E rho hs
  have hK := sleepyNumbers_every S
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    exact Or.inl sleepyRun_empty
  · refine or_failure_of_valid hs fun hv hc => ⟨?_, ?_, ?_⟩
    · exact fun c g hf hg x => (goldilocks_sleepySafe S hS hK rho hn hv c g hf hg
        ((regimes_sleepy hn).1 x)).resolve_right hc
    · exact fun c g hf hg i x led => (goldilocks_sleepyLive S hS hK rho hn hv c g hf hg i
        ((regimes_sleepy hn).1 x) led).resolve_right hc
    · exact fun g hg T b₀ b₁ x => (goldilocks_persists S hS hK rho hn hv g hg T b₀ b₁
        ((regimes_outage hn).1 x)).resolve_right hc

/-- **Goldilocks is correct with every policy that hands over and settles.** -/
theorem goldilocks_with (hM : M.HandsOver) (one : 1 ≤ r) (settles : M.Settles r) :
    GoldilocksWith M r := by
  refine ⟨fun c => by cases c <;> rfl, fun S => ?_⟩
  intro L N W
  refine ⟨fun pub hn => ⟨rfl, host_counts rfl⟩,
    goldilocks_alwaysCorrect hM (withPolicy M S) rfl,
    goldilocks_sleepyViews (withPolicy M S) rfl, fun V _ _ hr => sleepyOccurs_view (room_pos hr)
      (weighted_sleepyOccurs _ M rfl (sleepyNumbers_every _) (sleepyAdvert_admissible _)
        (sleepyAdvert_fits _) (sleepyAdvert_tolerant _) V hr (by
          have := (sleepyAdvert_room _).1 hr; omega)), fun A => ?_⟩
  intro K D
  obtain ⟨⟨-, ho, -, -, -, h⟩, -⟩ := goldilocks_split hM one settles (withPolicy M S) rfl A.healthy
  refine ⟨ho, fun V _ _ E rho hs => ?_, fun V _ _ hr => ?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
    · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
      exact Or.inl ⟨healthyRun_empty, requestsRun_empty⟩
    · refine ((h V hn).1 E rho hs).2.2.imp_left fun q =>
        ⟨⟨?_, ?_⟩, requestsRun_view hn (fun _ _ => rfl) q.2.2⟩
      · exact fun c g hg i t x => q.2.1.healthyLive c g hg i t ((regimes_healthy hn).1 x)
      · exact fun c g hc hg i t x => q.2.1.healedSafe c g hc hg i t ((regimes_healthy hn).1 x)
  · have hn := room_pos hr
    obtain ⟨o, c⟩ := (h V hn).2 hr
    exact ⟨occurs_view hn o, changesOccur_view hn (fun _ _ => rfl) c⟩

end Consensus.Goldilocks.TableRule
end
