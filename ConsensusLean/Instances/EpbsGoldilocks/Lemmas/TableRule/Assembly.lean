module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Split
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.RegimeProofs
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.MassExit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.AnchorWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.ChangesOccur
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Effective
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Occurs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.QuorumFacts
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # ePBS with a policy that hands over and settles, from the regime proofs

`epbs_split_of` derives correctness from `RegimeProofs`: what the proofs of the
healthy, sleepy and outage regimes show for any quorum rule. -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Goldilocks Goldilocks.TableRule FGProjection.RunCuts

variable {ep : EpbsParams} {M : Mechanism} {r : Nat} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

omit [DecidableEq V] in
/-- The final pattern starts with an honest proposer, which is all that the available output asks
for, once a final query fits in the run. -/
private theorem led_available (rho : Model.Run (epbsFamily ep) E) {g : Time} {X : ℕ+}
    (led : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X (readyFrom (epbsAdvert ep) rho g)
      rho.horizon)
    (hb : healFrom (epbsAdvert ep) rho .final X g +
      delays rho ((epbsAdvert ep).params.latency .final X) ≤ rho.horizon) :
    LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X (readyFrom (epbsAdvert ep) rho g)
      (healFrom (epbsAdvert ep) rho .available X g) := by
  have hΔ := E.ΔAC_pos
  let p : Pattern := ⟨[0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots], by simp⟩
  have led : PatternRecurrence rho.point rho.key (fun s => rho.sel (.proposer s))
      ⟨4 * E.ΔAC, Int.mul_pos (by decide) hΔ⟩ ⟨p, X, 1⟩ (delays rho (epbsAdvert ep).params.catchUp)
      (readyFrom (epbsAdvert ep) rho g) rho.horizon := led
  refine (led.single_of_zero (by simp [p])).mono le_rfl ?_
  rw [show min rho.horizon rho.point.horizon = rho.horizon from min_self _]
  have hp : p.span = 3 * ep.fgSlots := by
    simp only [Pattern.span, p, List.foldr_cons, List.foldr_nil]
    omega
  rw [hp]
  change healFrom (epbsAdvert ep) rho .final X g ≤ rho.horizon - _ * (4 * E.ΔAC)
  have hl : delays rho ((epbsAdvert ep).params.latency .final X) =
      (↑(4 * ((X : Nat) + 3 * ep.fgSlots) + 1) : Time) * E.ΔAC := rfl
  rw [hl] at hb
  push_cast at hb ⊢
  have h0 : (0 : Time) ≤ ((X : Nat) : Time) * E.ΔAC := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  linarith

/-- The healthy service and the bound on the tables in use give the premise of the healthy
proofs. -/
private theorem healthyFacts (hS : ep.quorum = M.quorum) (hM : M.HandsOver) (hn : 1 ≤ (pubOf E).n)
    (rho : Model.Run (epbsFamily ep) E) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) {g : Time}
    (service : HealthyService (epbsAdvert ep) rho
      g) (bound : FaultsBelow (epbsAdvert ep) M
      (epbsHost ep (pubOf E) hn) rho) : HealthyFacts hn rho g :=
  healthyFacts_iff.2 ⟨service.1, service.2.1, service.2.2.1, service.2.2.2,
    epbs_quorumFacts hS rho hn hv hc hM le_rfl bound _⟩

/-- The rows about requests on a healthy run (`HealthyRows`), from the regime proofs. -/
theorem epbs_healthyRows (hS : ep.quorum = M.quorum) (hM : M.HandsOver)
    (ht : 3 * ep.fgSlots ≤ ep.timeout) (hn : 1 ≤ (pubOf E).n)
    (rho : Model.Run (epbsFamily ep) E) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (p : RegimeProofs ep V E hn rho)
    (X : ℕ+) (g : Time) :
    HealthyRows (epbsLeaders ep) (epbsAdvert ep) M
      (epbsHost ep (pubOf E) hn) rho X g where
  requested service bound led := epbs_requested rho hn service led
    (p.anchorWindow g (healthyFacts hS hM hn rho hv hc service bound) X led)
  fresh service bound led := by
    have h := healthyFacts hS hM hn rho hv hc service bound
    have hl : 1 ≤ (epbsAdvert ep).params.latency .final X := Nat.le_add_left 1 _
    exact ⟨_, _, by omega, by omega, epbs_freshFinal hS rho hn hv service led
      (p.anchorWindow g h X led) hc ht fun hb =>
        p.healedFrom g h X (led_available rho led hb)
          ((le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)).trans hb)⟩

/-- **ePBS is correct**, with the guarantees in the groups of a fixed validator set,
from the regime proofs and the guarantees on every run. -/
theorem epbs_split_of (hM : M.HandsOver) (one : 1 ≤ r) (settles : M.Settles r)
    (p : ∀ ep : EpbsParams, 3 * ep.fgSlots ≤ ep.timeout → ∀ (V : Type) [Fintype V] [DecidableEq V]
      (E : Env V) (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (epbsFamily ep) E),
      rho.ExecutionValid → ¬ rho.HashCollision → RegimeProofs ep V E hn rho)
    (always : ∀ (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] (E : Env V)
      (rho : Model.Run (epbsFamily ep) E), rho.StructuralValid →
      ∀ accountable : epbsSchema.Id → Prop,
        (∀ g, epbsSchema.output .final = some g → accountable g ∨ rho.HashCollision) →
        AlwaysRun rho (epbsTxs ep (pubOf E)) accountable) (ep : EpbsParams)
    (hS : ep.quorum = M.quorum) :
    let L := epbsLeaders ep
    let K := epbsAdvert ep
    let N := epbsHost ep
    (3 * ep.fgSlots ≤ ep.timeout →
      Split.Correct (epbsTxs ep) L K M (settleBy r K)
        N) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) (E : Env V)
      (rho : Model.Run (epbsFamily ep) E), rho.StructuralValid →
      AlwaysRun rho (epbsTxs ep (pubOf E))
        (SharedAccountable K M (N (pubOf E) hn) rho) := by
  intro L K N
  have hα : K.params.α ≤ 1 / 3 := le_rfl
  have ha := Params.standard_admissible (catchUp := K.params.catchUp) (lag := 4 * ep.k + 6)
    (budget := 4 * ep.k - 5) (Idx := ℕ+) (heal := K.params.heal) (latency := K.params.latency)
    (Nat.succ_pos _) (by have := ep.two_le_k; omega)
  have acc : ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) (E : Env V)
      (rho : Model.Run (epbsFamily ep) E), rho.StructuralValid →
      ∀ g, epbsSchema.output .final = some g →
        SharedAccountable K M (N (pubOf E) hn) rho g ∨ rho.HashCollision := by
    intro V _ _ hn E rho hs g hg
    by_cases hc : rho.HashCollision
    · exact Or.inr hc
    · exact Or.inl (epbs_shared_accountable hS hM rho hn hs hc hα hg)
  refine ⟨fun ht => ⟨⟨ha.catchUp_pos, ha.θ_range, ha.β_range, ha.α_range, ha.budget_pos⟩,
    ⟨rfl, rfl, rfl⟩, rfl, hM.forward, fun pub hn => ⟨rfl, epbsHost_counts hS⟩,
    fun V _ _ hn => ⟨fun E rho hs => ?_, fun hr =>
      ⟨epbs_weighted_occurs ep M V hr fun hn {E} rho hv hc hf hs =>
        (p ep ht V E hn rho hv hc).sleepyLive hs (epbs_faultyFail hS rho hn hv hc hf _),
        epbs_changesOccur hM one settles ep hS V hn hr
        fun E rho hv hc X => epbs_healthyRows hS hM ht hn rho hv hc
          (p ep ht V E hn rho hv hc) X 0⟩⟩⟩,
    fun V _ _ hn E rho hs => always _ V E rho hs _ (acc V hn E rho hs)⟩
  refine ⟨always _ V E rho hs _ fun g hg => (acc V hn E rho hs g hg).imp_left fun h => h.weight,
    { included := or_failure_of_valid hs fun hv _ => epbs_included rho hn hv
      read := fun g hg => Or.inl fun v i _ => epbs_read rho hn hg v i },
    or_failure_of_valid hs fun hv hc => ?_⟩
  have q := p ep ht V E hn rho hv hc
  exact ⟨{
    sleepySafe := fun cap g hcap hg h =>
      q.sleepySafe h.1 (epbs_faultyFail hS rho hn hv hc (h.2 hn) _) cap g hcap hg
    sleepyLive := fun cap g hcap hg X h led =>
      q.sleepyLive h.1 (epbs_faultyFail hS rho hn hv hc (h.2 hn) _) cap g hcap hg X led
    persists := fun g hg T b₀ b₁ h =>
      q.persists T b₀ b₁ h.1 (epbs_faultyFail hS rho hn hv hc (h.2 hn) _) g hg }, {
    healthyLive := fun cap g hg X gst h led =>
      q.healthyLive gst (healthyFacts hS hM hn rho hv hc h.1 (h.2 hn)) cap g hg X led
    healedSafe := fun cap g hcap hg X gst h led =>
      q.healedSafe gst (healthyFacts hS hM hn rho hv hc h.1 (h.2 hn)) cap g hcap hg X led }, {
    requested := fun X gst service bound led =>
      requested_iff.1 ((epbs_healthyRows hS hM ht hn rho hv hc q X gst).requested service bound led)
    effective := fun X gst service bound led u k v j hu hj hr hd => by
      have f := healthyFacts hS hM hn rho hv hc service bound
      exact epbs_effective hS rho hn hv service led (q.anchorWindow gst f X led) hc ht
        (fun hb => q.healedFrom gst f X (led_available rho led hb)
          ((le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)).trans hb))
        hM one settles bound hu hj hr hd }⟩

end Consensus.EpbsGoldilocks
end
