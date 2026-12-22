module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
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

/-- **The final windows of a run healthy from `g`.** If
four ready honest proposers lead slots one FG gap apart, the first of them after the heal point,
then the first one proposes `B` and the last one `D`; an honest node holds `D` above `B`, three
heights higher; and `B` is on the finalized chain of every reader that is ready one delay after
`D` or later. -/
def AnchorWindow (r : (epbsSystem ep V).Run) (g : Time) (X : ℕ+) : Prop :=
  ∀ s, 0 < s → (epbsSystem ep V).heal (epbsContract ep) .final X g r < slotStart r s →
    slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤ r.2.horizon →
    (∀ j ∈ [0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots],
      HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
        (s + j) ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r (s + j)) r.1.ΔAC) →
    ∃ i B l D, EpbsGoldilocks.HonestProposal r i B ∧ B.slot = s ∧
      EpbsGoldilocks.HonestProposal r l D ∧ D.slot = s + 3 * ep.fgSlots ∧
      B.root ≠ ep.genesisRoot ∧ ReadyRead ep r (r.2.key B.proposer) (slotStart r s) ∧
      (∃ u k, EpbsGoldilocks.HonestCut r u k ∧ let st := (Reads.atCut r u k).node.fg
        D ∈ st.tree ∧ st.Anc B D ∧ (st.σ B.root).h + 3 ≤ (st.σ D.root).h) ∧
      ∀ T, slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤ T → T ≤ r.2.horizon →
        ∀ y, ReadyRead ep r y T → ∃ status, OnChain ep r .finalized y T (eraseBlock B) status

theorem anchorWindow_iff {r : (epbsSystem ep V).Run} {g : Time} {X : ℕ+} : AnchorWindow r g X ↔
    ∀ s, 0 < s → (epbsSystem ep V).heal (epbsContract ep) .final X g r < slotStart r s →
      slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤ r.2.horizon →
      (∀ j ∈ [0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots],
        HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
          (s + j) ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r (s + j)) r.1.ΔAC) →
      ∃ i B l D, EpbsGoldilocks.HonestProposal r i B ∧ B.slot = s ∧
        EpbsGoldilocks.HonestProposal r l D ∧ D.slot = s + 3 * ep.fgSlots ∧
        B.root ≠ ep.genesisRoot ∧ ReadyRead ep r (r.2.key B.proposer) (slotStart r s) ∧
        (∃ u k, EpbsGoldilocks.HonestCut r u k ∧ let st := (Reads.atCut r u k).node.fg
          D ∈ st.tree ∧ st.Anc B D ∧ (st.σ B.root).h + 3 ≤ (st.σ D.root).h) ∧
        ∀ T, slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤ T → T ≤ r.2.horizon →
          ∀ y, ReadyRead ep r y T → ∃ status, OnChain ep r .finalized y T (eraseBlock B) status :=
  Iff.rfl

/-- **The premise of the healthy proofs**, healthy from `g`: synchrony from `g`, every honest
validator awake from `max g 0` on, the slow messages within the slow delay, the bound on the faulty
members of a committee, and the facts about the quorum rule. -/
structure HealthyFacts {E : Env V} (hn : 1 ≤ (pubOf E).n) (rho : Model.Run (epbsFamily ep) E)
    (g : Time) : Prop where
  sync : rho.log.PSync rho.point g
  awake : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t → E.awake v t = true
  slow : rho.log.SlowWithin rho.point (delays rho (epbsAdvert ep).params.slowDelay) g
  committee : rho.point.CommitteeHealthyOn (committee (epbsLeaders ep) rho)
    (epbsAdvert ep).params.βK (max g 0) rho.horizon
  quorum : QuorumFacts (runTrace rho hn) (honestAt rho) rho.horizon

theorem healthyFacts_iff {E : Env V} {hn : 1 ≤ (pubOf E).n} {rho : Model.Run (epbsFamily ep) E}
    {g : Time} : HealthyFacts hn rho g ↔ rho.log.PSync rho.point g ∧
      (∀ v t, max g 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t → E.awake v t = true) ∧
      rho.log.SlowWithin rho.point (delays rho (epbsAdvert ep).params.slowDelay) g ∧
      rho.point.CommitteeHealthyOn (committee (epbsLeaders ep) rho) (epbsAdvert ep).params.βK
        (max g 0) rho.horizon ∧
      QuorumFacts (runTrace rho hn) (honestAt rho) rho.horizon :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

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
