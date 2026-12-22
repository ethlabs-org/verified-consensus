module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.SysLog
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts

public section

/-! # What the regime proofs of ePBS owe, for any quorum rule

`RegimeProofs` lists what the proofs of the healthy, sleepy and outage regimes show on one valid run
without a hash collision, whatever the quorum rule of `ep` is. They use the rule and the faulty
validators only through `QuorumFacts` (healthy) or `FaultyFail` (sleepy and outage), and never count
the faulty validators. A headline needs only these rows and its own bound on the faults. -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Goldilocks FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- `HealthyFor` on a run given by its environment. The argument `_hn` is not used. -/
def HealthyFacts {E : Env V} (_hn : 1 ≤ (pubOf E).n) (rho : Model.Run (epbsFamily ep) E)
    (g : Time) : Prop :=
  HealthyFor (ep := ep) ⟨E, rho⟩ g

theorem healthyFacts_iff_healthyFor {E : Env V} {hn : 1 ≤ (pubOf E).n}
    {rho : Model.Run (epbsFamily ep) E} {g : Time} :
    HealthyFacts hn rho g ↔ HealthyFor (ep := ep) ⟨E, rho⟩ g := Iff.rfl

theorem healthyFacts_iff {E : Env V} {hn : 1 ≤ (pubOf E).n} {rho : Model.Run (epbsFamily ep) E}
    {g : Time} : HealthyFacts hn rho g ↔ rho.log.PSync rho.point g ∧
      (∀ v t, max g 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t → E.awake v t = true) ∧
      rho.log.SlowWithin rho.point (delays rho (epbsAdvert ep).params.slowDelay) g ∧
      rho.point.CommitteeHealthyOn (committee (epbsLeaders ep) rho) (epbsAdvert ep).params.βK
        (max g 0) rho.horizon ∧
      QuorumFacts (runTrace rho hn) (honestAt rho) rho.horizon := by
  rw [← selected_eq (Correct.epbsLeaders_observes (ep := ep)) rho]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(sysOf_delivers_iff rho _ _).1 h1, h3, (sysOf_slowWithin_iff rho _ _).1 h4, h5, h2 hn⟩
  · rintro ⟨h1, h3, h4, h5, h2⟩
    exact ⟨(sysOf_delivers_iff rho _ _).2 h1, fun _ => h2, h3,
      (sysOf_slowWithin_iff rho _ _).2 h4, h5⟩

/-- **What the regime proofs of ePBS owe** on one valid run without a hash collision, for every
quorum rule. -/
structure RegimeProofs (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] (E : Env V)
    (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (epbsFamily ep) E) : Prop where
  /-- Transactions reach every output from the heal point on. -/
  healthyLive : ∀ g, HealthyFacts hn rho g →
    ∀ cap out, epbsSchema.output cap = some out → ∀ X : ℕ+,
      LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho g)
        rho.horizon →
      (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) out
        (healFrom (epbsAdvert ep) rho cap X g) (delays rho ((epbsAdvert ep).params.latency cap X))
  /-- Ready readers are safe again from the heal point on. -/
  healedSafe : ∀ g, HealthyFacts hn rho g →
    ∀ cap out, cap ≠ .final → epbsSchema.output cap = some out → ∀ X : ℕ+,
      LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho g)
        (healFrom (epbsAdvert ep) rho cap X g) →
      (reads rho).ReadySafe (delays rho (epbsAdvert ep).params.catchUp) out
        (healFrom (epbsAdvert ep) rho cap X g)
  /-- Four anchors after the heal point finalize the first one. -/
  anchorWindow : ∀ g, HealthyFacts hn rho g → ∀ X : ℕ+,
    LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X (readyFrom (epbsAdvert ep) rho g)
      rho.horizon → AnchorWindow (ep := ep) ⟨E, rho⟩ g X
  /-- From the heal point on, honest proposals extend one another. -/
  healedFrom : ∀ g, HealthyFacts hn rho g → ∀ X : ℕ+,
    LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X (readyFrom (epbsAdvert ep) rho g)
      (healFrom (epbsAdvert ep) rho .available X g) →
    healFrom (epbsAdvert ep) rho .available X g ≤ rho.horizon →
    ∀ s : Nat, healFrom (epbsAdvert ep) rho .available X g ≤
      slotStart (ep := ep) (V := V) ⟨E, rho⟩ s → HealedFrom (ep := ep) ⟨E, rho⟩ s rho.horizon
  /-- Ready readers agree and never roll back. -/
  sleepySafe : Sleepy (epbsLeaders ep) (epbsAdvert ep) rho →
    FaultyFail (runTrace rho hn) (honestAt rho) rho.horizon →
    ∀ cap out, cap ≠ .final → epbsSchema.output cap = some out →
      (reads rho).ReadySafe (delays rho (epbsAdvert ep).params.catchUp) out 0
  /-- Transactions reach the available and stable outputs. -/
  sleepyLive : Sleepy (epbsLeaders ep) (epbsAdvert ep) rho →
    FaultyFail (runTrace rho hn) (honestAt rho) rho.horizon →
    ∀ cap out, cap ≠ .final → epbsSchema.output cap = some out → ∀ X : ℕ+,
      LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X 0 rho.horizon →
      (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) out 0
        (delays rho ((epbsAdvert ep).params.latency cap X))
  /-- A stable read from before the outage is a prefix of every ready read after recovery. -/
  persists : ∀ T b₀ b₁, Outage (epbsLeaders ep) (epbsAdvert ep) rho T b₀ b₁ →
    FaultyFail (runTrace rho hn) (honestAt rho) rho.horizon →
    ∀ out, epbsSchema.output .stable = some out →
      (reads rho).ProtectedReadyFrom (delays rho (epbsAdvert ep).params.catchUp) out
        ((epbsSchema.output .available).getD out) T
        (b₁ + delays rho (epbsAdvert ep).params.recovery)

end Consensus.EpbsGoldilocks
end
