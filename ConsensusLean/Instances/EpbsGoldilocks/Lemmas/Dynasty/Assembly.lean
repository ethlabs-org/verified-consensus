module
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyHost
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.AnchorWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.MassExit
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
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

`RegimeProofs ep` is what the proofs of the healthy, sleepy and outage regimes owe for the quorum
rule of `ep`, whatever it is. They may use the rule only through `QuorumFacts` or `FaultyFail`.
`epbsDynastyCorrect_of` derives `EpbsDynastyCorrect` from it and from `ChangesOccur`. -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Goldilocks Goldilocks.TableRule Goldilocks.DynastyRule FGProjection.RunCuts

/-- **What the regime proofs of ePBS owe**, on every valid run without a hash collision and for
every quorum rule. The first four use the rule through `QuorumFacts` and the other three through
`FaultyFail`; none may count the faulty validators. -/
structure RegimeProofs (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] (E : Env V)
    (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (epbsFamily ep) E) : Prop where
  healthyLive : ∀ g, HealthyService (epbsLeaders ep) (epbsAdvert ep) rho g →
    QuorumFacts (runTrace rho hn) (honestAt rho) rho.horizon →
    ∀ cap out, epbsSchema.output cap = some out → ∀ X : ℕ+,
      LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho g)
        rho.horizon →
      (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) out
        (healFrom (epbsAdvert ep) rho cap X g) (delays rho ((epbsAdvert ep).params.latency cap X))
  healedSafe : ∀ g, HealthyService (epbsLeaders ep) (epbsAdvert ep) rho g →
    QuorumFacts (runTrace rho hn) (honestAt rho) rho.horizon →
    ∀ cap out, cap ≠ .final → epbsSchema.output cap = some out → ∀ X : ℕ+,
      LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho g)
        (healFrom (epbsAdvert ep) rho cap X g) →
      (reads rho).ReadySafe (delays rho (epbsAdvert ep).params.catchUp) out
        (healFrom (epbsAdvert ep) rho cap X g)
  anchorWindow : ∀ g, HealthyService (epbsLeaders ep) (epbsAdvert ep) rho g →
    QuorumFacts (runTrace rho hn) (honestAt rho) rho.horizon → ∀ X : ℕ+,
      LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X (readyFrom (epbsAdvert ep) rho g)
        rho.horizon → AnchorWindow (ep := ep) ⟨E, rho⟩ g X
  healedFrom : ∀ g, HealthyService (epbsLeaders ep) (epbsAdvert ep) rho g →
    QuorumFacts (runTrace rho hn) (honestAt rho) rho.horizon → ∀ X : ℕ+,
      LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X (readyFrom (epbsAdvert ep) rho g)
        (healFrom (epbsAdvert ep) rho .available X g) →
      healFrom (epbsAdvert ep) rho .available X g ≤ rho.horizon →
      ∀ s : Nat, healFrom (epbsAdvert ep) rho .available X g ≤
        slotStart (ep := ep) (V := V) ⟨E, rho⟩ s → HealedFrom (ep := ep) ⟨E, rho⟩ s rho.horizon
  sleepySafe : Consensus.Sleepy (epbsLeaders ep) (epbsAdvert ep) rho →
    FaultyFail (runTrace rho hn) (honestAt rho) rho.horizon →
    ∀ cap out, cap ≠ .final → epbsSchema.output cap = some out →
      (reads rho).ReadySafe (delays rho (epbsAdvert ep).params.catchUp) out 0
  sleepyLive : Consensus.Sleepy (epbsLeaders ep) (epbsAdvert ep) rho →
    FaultyFail (runTrace rho hn) (honestAt rho) rho.horizon →
    ∀ cap out, cap ≠ .final → epbsSchema.output cap = some out → ∀ X : ℕ+,
      LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X 0 rho.horizon →
      (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) out 0
        (delays rho ((epbsAdvert ep).params.latency cap X))
  persists : ∀ T b₀ b₁, Consensus.Outage (epbsLeaders ep) (epbsAdvert ep) rho T b₀ b₁ →
    FaultyFail (runTrace rho hn) (honestAt rho) rho.horizon →
    ∀ out, epbsSchema.output .stable = some out →
      (reads rho).ProtectedReadyFrom (delays rho (epbsAdvert ep).params.catchUp) out
        ((epbsSchema.output .available).getD out) T
        (b₁ + delays rho (epbsAdvert ep).params.recovery)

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

/-- The rows about requests on a healthy run (`HealthyRows`), from the regime proofs. -/
theorem epbs_healthyRows (ht : 3 * ep.fgSlots ≤ ep.timeout) (hn : 1 ≤ (pubOf E).n)
    (rho : Model.Run (epbsFamily (withDynasties ep)) E) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (p : RegimeProofs (withDynasties ep) V E hn rho) (X : ℕ+) (g : Time) :
    HealthyRows (epbsLeaders (withDynasties ep)) (epbsAdvert (withDynasties ep))
      (epbsHost (withDynasties ep) (pubOf E) hn) rho X g where
  requested service bound led := epbs_requested rho hn service led
    (p.anchorWindow g service (epbs_quorumFacts rho hn hv hc le_rfl bound _) X led)
  fresh service bound led := by
    have q := epbs_quorumFacts rho hn hv hc (K := epbsAdvert (withDynasties ep)) le_rfl bound
      rho.horizon
    exact ⟨_, _, by omega, by omega, epbs_freshFinal rho hn hv service led
      (p.anchorWindow g service q X led) hc ht fun hb =>
        p.healedFrom g service q X (led_available rho led hb)
          ((le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)).trans hb)⟩

/-- **`EpbsDynastyCorrect`, from the regime proofs and from runs on which changes happen.** -/
theorem epbsDynastyCorrect_of
    (p : ∀ ep : EpbsParams, 3 * ep.fgSlots ≤ ep.timeout → ∀ (V : Type) [Fintype V] [DecidableEq V]
      (E : Env V) (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (epbsFamily ep) E),
      rho.ExecutionValid → ¬ rho.HashCollision → RegimeProofs ep V E hn rho)
    (changes : ∀ ep : EpbsParams, 3 * ep.fgSlots ≤ ep.timeout →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V),
      (epbsAdvert (withDynasties ep)).params.Room (Fintype.card V) →
      (∀ (E : Env V) (rho : Model.Run (epbsFamily (withDynasties ep)) E), rho.ExecutionValid →
        ¬ rho.HashCollision → ∀ X, HealthyRows (epbsLeaders (withDynasties ep))
          (epbsAdvert (withDynasties ep)) (epbsHost (withDynasties ep) (pubOf E) hn) rho X 0) →
      ChangesOccur (epbsLeaders (withDynasties ep)) (epbsAdvert (withDynasties ep)) dynasty
        (Goldilocks.DynastyRule.deadline (epbsAdvert (withDynasties ep)))
        (epbsHost (withDynasties ep)) V hn) : EpbsDynastyCorrect := by
  intro ep ht L K N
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
  refine ⟨⟨⟨ha.catchUp_pos, ha.θ_range, ha.β_range, ha.α_range, ha.budget_pos⟩, ⟨rfl, rfl, rfl⟩,
    rfl, dynasty_forward, fun pub hn => ⟨rfl, (dynasty.quorum_rule _ _).symm⟩,
    fun V _ _ hn => ⟨fun E rho hv => ?_, fun hr =>
      ⟨epbs_weighted_occurs (withDynasties ep) dynasty V hr, changes ep ht V hn hr
        fun E rho hv hc X => epbs_healthyRows ht hn rho hv hc
          (p (withDynasties ep) ht V E hn rho hv hc) X 0⟩⟩⟩, acc⟩
  have orCollision : ∀ {P : Prop}, (¬ rho.HashCollision → P) → P ∨ rho.HashCollision := fun h =>
    (Classical.em rho.HashCollision).elim Or.inr fun hc => Or.inl (h hc)
  have q := fun hc => p (withDynasties ep) ht V E hn rho hv hc
  exact ⟨{
    nonFraming := epbs_nonFraming rho hv
    nested := epbs_nested rho hv
    finalMonotone := epbs_finalMonotone rho hv
    finalAccountable := fun g hg => (acc V hn E rho hv g hg).imp_left fun h => h.weight
    healthyLive := fun cap g hg X gst h led => orCollision fun hc =>
      (q hc).healthyLive gst h.1 (epbs_quorumFacts rho hn hv hc le_rfl (h.2 hn) _) cap g hg X led
    sleepySafe := fun cap g hcap hg h => orCollision fun hc =>
      (q hc).sleepySafe h.1 (epbs_faultyFail rho hn hv hc (h.2 hn) _) cap g hcap hg
    sleepyLive := fun cap g hcap hg X h led => orCollision fun hc =>
      (q hc).sleepyLive h.1 (epbs_faultyFail rho hn hv hc (h.2 hn) _) cap g hcap hg X led
    healedSafe := fun cap g hcap hg X gst h led => orCollision fun hc =>
      (q hc).healedSafe gst h.1 (epbs_quorumFacts rho hn hv hc le_rfl (h.2 hn) _) cap g hcap hg X
        led
    persists := fun g hg T b₀ b₁ h => orCollision fun hc =>
      (q hc).persists T b₀ b₁ h.1 (epbs_faultyFail rho hn hv hc (h.2 hn) _) g hg }, {
    included := Or.inl (epbs_included rho hn hv)
    read := fun g hg => Or.inl fun v i _ => epbs_read rho hn hg v i
    requested := fun X gst service bound led => orCollision fun hc =>
      requested_iff.1 ((epbs_healthyRows ht hn rho hv hc (q hc) X gst).requested service bound led)
    effective := fun X gst service bound led => orCollision fun hc u k v j hu hj hr hd => by
      have f := epbs_quorumFacts rho hn hv hc (K := K) le_rfl bound rho.horizon
      exact epbs_effective rho hn hv service led ((q hc).anchorWindow gst service f X led) hc ht
        (fun hb => (q hc).healedFrom gst service f X (led_available rho led hb)
          ((le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)).trans hb))
        bound hu hj hr hd }⟩

end Consensus.EpbsGoldilocks
end
