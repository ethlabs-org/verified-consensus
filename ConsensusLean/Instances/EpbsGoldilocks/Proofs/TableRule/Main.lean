module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.TableRule.Epbs
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Effective
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.ChangesOccur
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Effective
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.TableRule.Occurs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.AnchorWindow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Main
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.TableRule.Requests
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # ePBS Goldilocks is correct with every policy that hands over and settles

A policy supplies the same two facts about chains as for Goldilocks. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule

variable {M : Mechanism} {r : Nat}

/-- **The clauses about requests** (`EpbsRequestsRun`), on every valid run without a hash
collision. -/
theorem epbs_requestsRun (hM : M.HandsOver) (one : 1 ≤ r) (settles : M.Settles r) {ep : EpbsParams}
    (hS : ep.quorum = M.quorum) (h2 : 2 * ep.fgSlots ≤ ep.timeout)
    (h6 : 6 ≤ ep.timeout) {V : Type} [Fintype V]
    [DecidableEq V] (hn : 1 ≤ Fintype.card V) {E : Env V} {rho : Model.Run (epbsFamily ep) E}
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) :
    EpbsRequestsRun (views M (epbsHost ep))
      (fun i => (r + 1) * (epbsAdvert ep).params.latency .final i) rho where
  finalized N X gst h hgood led x t d hx hd hle hh y hy := by
    rw [views_eq hn]
    have h := (regimes_healthy hn).1 h
    have ht : HealTimeout ep := ⟨by omega, h6⟩
    refine epbs_requested ht hn hv hc (healthyFacts_of_tables hS hM hn hv hc h.1 (h.2 hn))
      (ledInTime_of_led rho h2 led) hgood
      (readyFrom_le_healFrom .final gst X) hx hd hle ?_ hh hy
    have := E.ΔAC_pos
    linarith
  effective X gst h led u k v j hu hj hr hd := by
    rw [views_eq hn]
    have h := (regimes_healthy hn).1 h
    have ht : HealTimeout ep := ⟨by omega, h6⟩
    replace led := ledInTime_of_led rho h2 led
    have f := healthyFacts_of_tables hS hM hn hv hc h.1 (h.2 hn)
    exact (fun e => nextSets_view e.1 e.2) (epbs_effective hS rho hn hv h.1 led
      (Correct.anchorWindow_of_facts ht hv hc f led) hc
      (fun hb _ hs => Correct.healedFrom_of_facts ht hv hc f (led_available rho led hb)
        ((le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)).trans hb) hs)
      hM one settles (h.2 hn) hu hj hr hd)

section Clauses
variable (hM : M.HandsOver) {ep : EpbsParams} (hS : ep.quorum = M.quorum)
include hM hS

private theorem always : Dynamic.AlwaysCorrect (views M (epbsHost ep)) (epbsTxs ep) (1 / 3) := by
  intro V _ _ E rho hs
  refine ⟨epbs_always rho hs fun g hg => accountable_view (K := epbsAdvert ep) rfl fun hn => ?_,
    requestsRead_view fun hn g hg => Or.inl fun v i _ => epbs_read rho hn hg v i⟩
  by_cases hc : rho.HashCollision
  · exact .inr hc
  · exact .inl (epbs_shared_accountable hS hM rho hn hs hc le_rfl hg)

omit hM in
private theorem sleepy :
    EpbsSleepyCorrect ep
      (Dynamic.regimes (epbsAdvert ep) (views M (epbsHost ep))) :=
  Correct.sleepyCorrect_of
    (fun hn hv hc h =>
      have h := (regimes_sleepy hn).1 h
      Correct.runSleepy_of_facts hn hv hc h.1 (epbs_faultyFail hS _ hn hv hc (h.2 hn) _))
    fun hn hv hc _ _ _ h =>
      have h := (regimes_outage hn).1 h
      ⟨h.1, epbs_faultyFail hS _ hn hv hc (h.2 hn) _⟩

variable (h2 : 2 * ep.fgSlots ≤ ep.timeout) (h6 : 6 ≤ ep.timeout)
include h2 h6

private theorem healthy :
    EpbsHealthyCorrect ep
      (Dynamic.regimes (epbsAdvert ep) (views M (epbsHost ep))) :=
  Correct.healthyCorrect_of h2 h6 fun hn hv hc _ h =>
    have h := (regimes_healthy hn).1 h
    healthyFacts_of_tables hS hM hn hv hc h.1 (h.2 hn)

variable (one : 1 ≤ r) (settles : M.Settles r) (V : Type) [Fintype V] [DecidableEq V]
include one settles

private theorem requests (E : Env V) (rho : Model.Run (epbsFamily ep) E)
    (hs : rho.StructuralValid) : EpbsRequestsRun (views M (epbsHost ep))
      (fun i => (r + 1) * (epbsAdvert ep).params.latency .final i) rho ∨
      rho.Forgery ∨ rho.HashCollision := by
  refine or_failure_of_valid hs fun hv hc => ?_
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ v => isEmptyElim v, fun _ _ _ _ u => isEmptyElim u⟩
  · exact epbs_requestsRun hM one settles hS h2 h6 hn hv hc

private theorem changes (hr : (epbsAdvert ep).params.Room (Fintype.card V)) :
    Dynamic.ChangesOccur (epbsLeaders ep) (epbsAdvert ep) (views M (epbsHost ep))
      (fun i => (r + 1) * (epbsAdvert ep).params.latency .final i) V :=
  changesOccur_view (room_pos hr) (fun _ _ => rfl) (epbs_changesOccur hM one settles ep hS V
    (room_pos hr) hr fun _ rho hv hc X => epbs_healthyRows hS hM h2 h6 (room_pos hr) rho hv hc X 0)

end Clauses

/-- **ePBS is correct with every policy that hands over and settles.** -/
theorem epbs_with (hM : M.HandsOver) (one : 1 ≤ r) (settles : M.Settles r) : EpbsWith M r :=
  ⟨fun c => by cases c <;> rfl, fun ep => ⟨fun _ _ => ⟨rfl, epbsHost_counts rfl⟩, ⟨rfl, rfl, rfl⟩,
    always hM rfl, sleepy rfl,
    fun V _ _ hr => ⟨occurs_view (room_pos hr) (epbs_weighted_occurs _ M rfl V hr),
      epbs_goodSlotsOccur _ M rfl V hr⟩,
    fun h3 =>
      have h2 : 2 * ep.fgSlots ≤ ep.timeout := by omega
      have h6 := (HealTimeout.of_three h3).six
      ⟨healthy (ep := withPolicy M ep) hM rfl h2 h6,
      fun V _ _ => requests (ep := withPolicy M ep) hM rfl h2 h6 one settles V,
      fun V _ _ => changes (ep := withPolicy M ep) hM rfl h2 h6 one settles V⟩⟩⟩

/-- **The two facts about blocks**, for every mechanism that never takes a change back. -/
theorem epbs_blockFacts (hM : M.Forward) : EpbsBlockFacts M :=
  ⟨hM, fun _ _ _ _ hn _ rho _ hg v i => epbs_read rho hn hg v i⟩

end Consensus.EpbsGoldilocks
end
