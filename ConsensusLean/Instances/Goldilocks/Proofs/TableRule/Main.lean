module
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
open Model AsChainShape

variable {M : Mechanism} {r : Nat}

/-- Requests are finalized by the final deadline (`Requested`), on every valid run. -/
private theorem goldilocks_requestedRow (hM : M.HandsOver) {S : Setup} (hS : S.quorum = M.quorum)
    (A : ContractAssumptions S) {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (goldilocksFamily S) E) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (i : (goldilocksAdvert A).Idx) (gst : Time)
    (service : HealthyService (goldilocksLeaders S) (goldilocksAdvert A) rho gst)
    (bound : FaultsBelow (goldilocksAdvert A) M (goldilocksHost S (pubOf E) hn) rho)
    (led : LedOn (goldilocksLeaders S) (goldilocksAdvert A) rho .final i
      (readyFrom (goldilocksAdvert A) rho gst) rho.horizon) :
    Requested (goldilocksAdvert A) (goldilocksHost S (pubOf E) hn) rho i gst :=
  (goldilocks_requested S hS hM E hn le_rfl rho hv rfl
    (goldilocks_healthyLive S hS hM A rho hv _ _ rfl i gst ⟨service, fun _ => bound⟩
      led)).resolve_right hc

/-- The two healthy rows that the examples use (`HealthyRows`), on every valid run. -/
theorem goldilocks_healthyRows (hM : M.HandsOver) {S : Setup} (hS : S.quorum = M.quorum)
    (A : ContractAssumptions S) {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (goldilocksFamily S) E) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (i : (goldilocksAdvert A).Idx) (gst : Time) :
    HealthyRows (goldilocksLeaders S) (goldilocksAdvert A) M (goldilocksHost S (pubOf E) hn)
      ((goldilocksAdvert A).params.latency .final) rho i gst where
  requested service bound led _ _ awake x t t' hx hd hle hh calm v :=
    requested_iff.1 (goldilocks_requestedRow hM hS A hn rho hv hc i gst service bound led) x t t' hx
      hd hle hh v ⟨by change v ∉ rho.faultyAt t'; rw [calm]; exact Finset.notMem_empty _,
        fun _ _ _ => awake _ _⟩
  fresh service bound led := ⟨_, _, by omega, by omega,
    goldilocks_freshFinal hS hM A rho hn hv hc service bound led⟩

/-- Goldilocks is correct, with the guarantees in the groups of a fixed validator
set. -/
theorem goldilocks_split (hM : M.HandsOver) (one : 1 ≤ r) (settles : M.Settles r) (S : Setup)
    (hS : S.quorum = M.quorum) (A : ContractAssumptions S) :
    let L := goldilocksLeaders S
    let K := goldilocksAdvert A
    let N := goldilocksHost S
    Split.Correct (goldilocksTxs S) L K M (settleBy r K) N ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) (E : Env V)
      (rho : Model.Run (goldilocksFamily S) E), rho.StructuralValid →
      ∀ g, schema.output .final = some g →
        (SharedAccountable K M (N (Model.pubOf E) hn) rho g ∧
          ExactRead (N (Model.pubOf E) hn) rho g) ∨ rho.HashCollision := by
  have ho := Obligations.meetsObligations_optimalFaultTolerance S A
  have hα : (goldilocksAdvert A).params.α ≤ 1 / 3 := le_rfl
  refine ⟨⟨Obligations.meetsObligations_admissible S A, ho, rfl, hM.forward,
    fun pub hn => ⟨rfl, host_counts hS⟩, fun V _ _ hn => ⟨fun E rho hs => ?_,
      fun hr => ⟨weighted_occurs S A M V hr,
        goldilocks_changesOccur one S hS hM settles A V hn hr fun _ rho hv hc i =>
          goldilocks_healthyRows hM hS A hn rho hv hc i 0⟩⟩⟩,
    fun V _ _ hn E rho hs g hg => goldilocks_shared_accountable S hS hM E hn hα rho hs hg⟩
  have acc := fun g hg => goldilocks_shared_accountable S hS hM E hn
    (K := goldilocksAdvert A) (g := g) hα rho hs hg
  refine ⟨goldilocks_always rho hs fun g hg => (acc g hg).imp_left fun h => h.1.weight, {
    included := or_failure_of_valid hs fun hv _ => goldilocks_included _ E hn rho hv
    read := fun g hg => (acc g hg).imp_left fun h _ _ hi _ hx => h.2.mem hi hx },
    or_failure_of_valid hs fun hv hc => ⟨{
      sleepySafe := fun cap g hcap hg h =>
        (goldilocks_sleepySafe S hS A rho hn hv cap g hcap hg h).resolve_right hc
      sleepyLive := fun cap g hcap hg i h led =>
        (goldilocks_sleepyLive S hS A rho hn hv cap g hcap hg i h led).resolve_right hc
      persists := fun g hg T b₀ b₁ h =>
        (goldilocks_persists S hS A rho hn hv g hg T b₀ b₁ h).resolve_right hc }, {
      healthyLive := fun cap g hg i gst h led =>
        (goldilocks_healthyLive S hS hM A rho hv cap g hg i gst h led).resolve_right hc
      healedSafe := fun cap g hcap hg i gst h led =>
        (goldilocks_healedSafe S hS hM A rho hv cap g hcap hg i gst h led).resolve_right hc }, {
      requested := fun i gst service bound led => requested_iff.1
        (goldilocks_requestedRow hM hS A hn rho hv hc i gst service bound led)
      effective := fun i gst service bound led _ _ _ _ hu hj hr ht =>
        goldilocks_effective hS hM A rho hn hv hc service bound led one settles hu hj hr ht }⟩⟩

/-- **Goldilocks is correct with every policy that hands over and settles.** -/
theorem goldilocks_with (hM : M.HandsOver) (one : 1 ≤ r) (settles : M.Settles r) :
    GoldilocksWith M r := by
  refine ⟨fun c => by cases c <;> rfl, fun S A => ?_⟩
  intro L K N W D
  obtain ⟨⟨-, ho, -, -, hq, h⟩, h'⟩ := goldilocks_split hM one settles (withPolicy M S) rfl A
  refine ⟨hq, ho,
    fun V _ _ E rho hs => ⟨goldilocks_always rho hs fun g hg => accountable_view rfl
        fun hn => (h' V hn E rho hs g hg).imp_left And.left,
      requestsRead_view fun hn => ((h V hn).1 E rho hs).2.1.read⟩,
    fun V _ _ E rho hs => ?_, fun V _ _ E rho hs => ?_, fun V _ _ hr => ?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
    · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
      exact Or.inl sleepyRun_empty
    · refine ((h V hn).1 E rho hs).2.2.imp_left fun q => ⟨?_, ?_, ?_⟩
      · exact fun c g hc hg x => q.1.sleepySafe c g hc hg ((regimes_sleepy hn).1 x)
      · exact fun c g hc hg i x => q.1.sleepyLive c g hc hg i ((regimes_sleepy hn).1 x)
      · exact fun g hg T b₀ b₁ x => q.1.persists g hg T b₀ b₁ ((regimes_outage hn).1 x)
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
