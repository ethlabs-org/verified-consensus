module
public import ConsensusLean.Proofs.RegimesRealizable.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.LeaderFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SteadyLive

@[expose] public section

/-! # ePBS: an outage with late messages and a transaction at stake

`epbs_lateOutage` is a run in the outage regime of `EpbsCorrect`. A message of an honest
validator does not reach another honest node, awake throughout, before the outage ends, and a node
read a transaction as stable before the outage. In `epbs_lateOutage_growth` the reader of
that transaction is compromised later. `Proofs/RegimesRealizable/LateOutage`
says what these runs show and what they do not. They read `k ≥ 6` here for its `k ≥ 5`: a
transaction needs a payload, so it takes up to 17 delays. `Occurs` asks for such runs; here they come with
everything that `LateOutage` says, and with `Noticed`. -/

namespace Consensus.EpbsGoldilocks
open Model Outages

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- With an outage budget of 19 delays or more (`k ≥ 6`) a transaction can be read as available
within the outage, if there were none. -/
private theorem budget_covers (hk : 6 ≤ ep.k) : ∃ i,
    (epbsTxAdvert ep 1).params.latency .available i + 2 ≤ (epbsTxAdvert ep 1).params.budget := by
  refine ⟨(1 : ℕ+), ?_⟩
  change 4 * 1 + 12 + 2 ≤ 4 * ep.k - 5
  omega

/-- What the runs use of ePBS: transactions get in while every slot is good. -/
private theorem live [ep.Stock] (h5 : 5 ≤ Fintype.card V) (ys : List Tx) :
    LiveOn (epbsLeaders ep) (epbsTxAdvert ep 1) (committeeSeats ep) V ys :=
  Correct.liveOn h5 fun hv hc _ h => Correct.runSleepy_of_stock hv hc h

private theorem admissible : (epbsTxAdvert ep 1).params.Admissible :=
  have a := Correct.admissible (ep := ep)
  ⟨a.catchUp_pos, a.θ_range, a.β_range, a.α_range, a.budget_pos⟩

variable (ep) (hq : ∀ gp, ep.quorum gp = .stock gp.n gp.hn) (V : Type) [Fintype V] [DecidableEq V]
  (hr : (epbsAdvert ep).params.Room (Fintype.card V)) {Δ : Time} (hΔ : 1 < Δ) (k : Nat)
  (i : (epbsTxAdvert ep 1).Idx)
include hq hr hΔ

/-- **An ePBS outage with late messages and a transaction at stake**, at every delay above 1,
armed as late as wished and at every leader window `i`. At `ep.k ≥ 6` the outage is also noticed:
without it, another node reads a transaction as available that it does not read. -/
theorem epbs_lateOutage :
    ∃ (E : Env V) (rho : Model.Run (epbsFamily ep) E) (T b₀ b₁ : Time) (u : V),
      StaticFaults rho.point ∧ (k : Time) * Δ ≤ T ∧
      LateOutage (epbsLeaders ep) (epbsTxAdvert ep 1) Δ i rho T b₀ b₁ u ∧
      (6 ≤ ep.k → Noticed (epbsTxAdvert ep 1) rho b₀ b₁) := by
  have : ep.Stock := ⟨hq⟩
  have hz : (0 : Tx) ∉ [1] := by simp
  have h5 := Correct.room_population (ep := ep) hr
  obtain ⟨E, rho, T, b₀, b₁, u, hs, hT, h, -, h'⟩ := exists_lateOutage
    (K := epbsTxAdvert ep 1) admissible hr (by omega) (live h5 [1]) Correct.leadersSend
    Correct.readsLeaders (Correct.canLead (by omega)) rfl rfl hz hΔ k i
  exact ⟨E, rho, T, b₀, b₁, u, hs, hT, h,
    fun hk => h' (List.mem_singleton_self 1) (budget_covers hk)⟩

/-- **The same with growing faults**: the reader `u` is compromised at `κ`, after it read the
transaction, and another node is ready after both that and the recovery point. -/
theorem epbs_lateOutage_growth :
    ∃ (E : Env V) (rho : Model.Run (epbsFamily ep) E) (T b₀ b₁ : Time) (u : V) (κ : Time),
      (k : Time) * Δ ≤ T ∧ LateOutage (epbsLeaders ep) (epbsTxAdvert ep 1) Δ i rho T b₀ b₁ u ∧ T < κ ∧
      u ∈ rho.point.faultyAt κ ∧
      ∃ w t, b₁ + delays rho (epbsAdvert ep).params.recovery ≤ t ∧ κ ≤ t ∧ t ≤ rho.horizon ∧
        rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) w t := by
  have : ep.Stock := ⟨hq⟩
  have hz : (0 : Tx) ∉ [1] := by simp
  have h5 := Correct.room_population (ep := ep) hr
  obtain ⟨E, rho, T, b₀, b₁, u, κ, hT, h, hκ, huf, -, hw⟩ :=
    exists_lateOutage_growth (K := epbsTxAdvert ep 1) admissible hr (by omega) (live h5 [1])
      Correct.leadersSend Correct.readsLeaders (Correct.canLead (by omega)) rfl rfl hz hΔ k i
  exact ⟨E, rho, T, b₀, b₁, u, κ, hT, h, hκ, huf, hw⟩

end Consensus.EpbsGoldilocks
end
