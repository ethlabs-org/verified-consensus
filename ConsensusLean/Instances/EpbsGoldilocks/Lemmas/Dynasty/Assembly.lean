module
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyHost
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.RegimeProofs
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.MassExit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.AnchorWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.ChangesOccur
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.Effective
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.Occurs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Counted
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # ePBS with dynasties, from the regime proofs

`epbsDynastyCorrect_of` derives `EpbsDynastyCorrect` from `RegimeProofs`: what the proofs of the
healthy, sleepy and outage regimes show for any quorum rule. -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Goldilocks Goldilocks.TableRule Goldilocks.DynastyRule FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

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
private theorem healthyFacts (hn : 1 ≤ (pubOf E).n)
    (rho : Model.Run (epbsFamily (withDynasties ep)) E) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) {g : Time}
    (service : HealthyService (epbsLeaders (withDynasties ep)) (epbsAdvert (withDynasties ep)) rho
      g) (bound : FaultsBelow (epbsAdvert (withDynasties ep)) dynasty
      (epbsHost (withDynasties ep) (pubOf E) hn) rho) : HealthyFacts hn rho g :=
  healthyFacts_iff.2 ⟨service.1, service.2.1, service.2.2.1, service.2.2.2,
    epbs_quorumFacts rho hn hv hc le_rfl bound _⟩

/-- The rows about requests on a healthy run (`HealthyRows`), from the regime proofs. -/
theorem epbs_healthyRows (ht : 3 * ep.fgSlots ≤ ep.timeout) (hn : 1 ≤ (pubOf E).n)
    (rho : Model.Run (epbsFamily (withDynasties ep)) E) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (p : RegimeProofs (withDynasties ep) V E hn rho)
    (X : ℕ+) (g : Time) :
    HealthyRows (epbsLeaders (withDynasties ep)) (epbsAdvert (withDynasties ep))
      (epbsHost (withDynasties ep) (pubOf E) hn) rho X g where
  requested service bound led := epbs_requested rho hn service led
    (p.anchorWindow g (healthyFacts hn rho hv hc service bound) X led)
  fresh service bound led := by
    have h := healthyFacts hn rho hv hc service bound
    exact ⟨_, _, by omega, by omega, epbs_freshFinal rho hn hv service led
      (p.anchorWindow g h X led) hc ht fun hb =>
        p.healedFrom g h X (led_available rho led hb)
          ((le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)).trans hb)⟩

/-- **`EpbsDynastyCorrect`, from the regime proofs.** -/
theorem epbsDynastyCorrect_of
    (p : ∀ ep : EpbsParams, 3 * ep.fgSlots ≤ ep.timeout → ∀ (V : Type) [Fintype V] [DecidableEq V]
      (E : Env V) (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (epbsFamily ep) E),
      rho.ExecutionValid → ¬ rho.HashCollision → RegimeProofs ep V E hn rho) :
    EpbsDynastyCorrect := by
  intro ep L K N
  have hα : K.params.α ≤ 1 / 3 := le_rfl
  have ha := Params.standard_admissible (catchUp := 19) (lag := 4 * ep.k + 6)
    (budget := 4 * ep.k - 5) (Idx := ℕ+) (heal := K.params.heal) (latency := K.params.latency)
    (by decide) (by have := ep.two_le_k; omega)
  have acc : ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) (E : Env V)
      (rho : Model.Run (epbsFamily (withDynasties ep)) E), rho.ExecutionValid →
      ∀ g, epbsSchema.output .final = some g →
        SharedAccountable K dynasty (N (pubOf E) hn) rho g ∨ rho.HashCollision := by
    intro V _ _ hn E rho hv g hg
    by_cases hc : rho.HashCollision
    · exact Or.inr hc
    · exact Or.inl (epbs_shared_accountable rho hn hv hc hα hg)
  refine ⟨fun ht => ⟨⟨ha.catchUp_pos, ha.θ_range, ha.β_range, ha.α_range, ha.budget_pos⟩,
    ⟨rfl, rfl, rfl⟩, rfl, dynasty_forward, fun pub hn => ⟨rfl, (dynasty.quorum_rule _ _).symm⟩,
    fun V _ _ hn => ⟨fun E rho hv => ?_, fun hr =>
      ⟨epbs_weighted_occurs (withDynasties ep) dynasty V hr, epbs_changesOccur ep V hn hr
        fun E rho hv hc X => epbs_healthyRows ht hn rho hv hc
          (p (withDynasties ep) ht V E hn rho hv hc) X 0⟩⟩⟩, fun V _ _ hn E rho hv => {
    nonFraming := epbs_nonFraming rho hv
    nested := epbs_nested rho hv
    finalMonotone := epbs_finalMonotone rho hv
    finalAccountable := acc V hn E rho hv
    healthyLive := fun _ _ _ _ _ h => h.elim
    sleepySafe := fun _ _ _ _ h => h.elim
    sleepyLive := fun _ _ _ _ _ h => h.elim
    healedSafe := fun _ _ _ _ _ _ h => h.elim
    persists := fun _ _ _ _ _ h => h.elim }⟩
  have orCollision : ∀ {P : Prop}, (¬ rho.HashCollision → P) → P ∨ rho.HashCollision := fun h =>
    (Classical.em rho.HashCollision).elim Or.inr fun hc => Or.inl (h hc)
  have q := fun hc => p (withDynasties ep) ht V E hn rho hv hc
  exact ⟨{
    nonFraming := epbs_nonFraming rho hv
    nested := epbs_nested rho hv
    finalMonotone := epbs_finalMonotone rho hv
    finalAccountable := fun g hg => (acc V hn E rho hv g hg).imp_left fun h => h.weight
    healthyLive := fun cap g hg X gst h led => orCollision fun hc =>
      (q hc).healthyLive gst (healthyFacts hn rho hv hc h.1 (h.2 hn)) cap g hg X led
    sleepySafe := fun cap g hcap hg h => orCollision fun hc =>
      (q hc).sleepySafe h.1 (epbs_faultyFail rho hn hv hc (h.2 hn) _) cap g hcap hg
    sleepyLive := fun cap g hcap hg X h led => orCollision fun hc =>
      (q hc).sleepyLive h.1 (epbs_faultyFail rho hn hv hc (h.2 hn) _) cap g hcap hg X led
    healedSafe := fun cap g hcap hg X gst h led => orCollision fun hc =>
      (q hc).healedSafe gst (healthyFacts hn rho hv hc h.1 (h.2 hn)) cap g hcap hg X led
    persists := fun g hg T b₀ b₁ h => orCollision fun hc =>
      (q hc).persists T b₀ b₁ h.1 (epbs_faultyFail rho hn hv hc (h.2 hn) _) g hg }, {
    included := Or.inl (epbs_included rho hn hv)
    read := fun g hg => Or.inl fun v i _ => epbs_read rho hn hg v i
    requested := fun X gst service bound led => orCollision fun hc =>
      requested_iff.1 ((epbs_healthyRows ht hn rho hv hc (q hc) X gst).requested service bound led)
    effective := fun X gst service bound led => orCollision fun hc u k v j hu hj hr hd => by
      have f := healthyFacts hn rho hv hc service bound
      exact epbs_effective rho hn hv service led ((q hc).anchorWindow gst f X led) hc ht
        (fun hb => (q hc).healedFrom gst f X (led_available rho led hb)
          ((le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)).trans hb))
        bound hu hj hr hd }⟩

end Consensus.EpbsGoldilocks
end
