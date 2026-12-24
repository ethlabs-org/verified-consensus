module
public import ConsensusLean.Proofs.RegimesRealizable.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.LeaderFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main

@[expose] public section

/-! # ePBS: an outage with late messages and a transaction at stake

`epbs_lateOutage` is a run in the outage regime of `EpbsCorrect`. The beacon block of an honest
proposer does not reach another honest node, awake throughout, before the outage ends, and a node
read a transaction as stable just before the outage. In `epbs_lateOutage_growth` the reader of
that transaction is compromised later. `Proofs/RegimesRealizable/LateOutage`
says what these runs show and what they do not. `Occurs` asks for such runs; here they come with
everything that `LateOutage` says, and with `Noticed`. -/

namespace Consensus.EpbsGoldilocks
open Model Outages

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- With an outage budget of 15 delays or more (`k ≥ 5`) a transaction can be read as available
within the outage, if there were none. -/
private theorem budget_covers (hk : 5 ≤ ep.k) :
    ∃ i, (epbsAdvert ep).params.latency .available i + 2 ≤ (epbsAdvert ep).params.budget := by
  refine ⟨(1 : ℕ+), ?_⟩
  change 4 * 1 + 6 + 2 ≤ 4 * ep.k - 5
  omega

variable (ep) (hq : ∀ gp, ep.quorum gp = .stock gp.n gp.hn) (V : Type) [Fintype V] [DecidableEq V]
  (hr : (epbsAdvert ep).params.Room (Fintype.card V)) {Δ : Time} (hΔ : 1 < Δ) (k : Nat)
  (i : (epbsAdvert ep).Idx)
include hq hr hΔ

/-- **An ePBS outage with late messages and a transaction at stake**, at every delay above 1,
armed as late as wished and at every leader window `i`. At `ep.k ≥ 5` the outage is also noticed:
without it, another node reads a transaction as available that it does not read. -/
theorem epbs_lateOutage :
    ∃ (E : Env V) (rho : Model.Run (epbsFamily ep) E) (T b₀ b₁ : Time) (u : V),
      StaticFaults rho.point ∧ (k : Time) * Δ ≤ T ∧
      LateOutage (epbsLeaders ep) (epbsAdvert ep) Δ i rho T b₀ b₁ u ∧
      (5 ≤ ep.k → Noticed (epbsLeaders ep) (epbsAdvert ep) rho b₀ b₁) := by
  have : ep.Stock := ⟨hq⟩
  have hz : (0 : Tx) ∉ [1] := by simp
  have h5 := Correct.room_population (ep := ep) hr
  obtain ⟨E, rho, T, b₀, b₁, u, hs, hT, h, -, h'⟩ := exists_lateOutage
    Correct.admissible hr (by omega) (Correct.sleepyCorrect.liveOn V [1]) Correct.leadersSend
    Correct.readsLeaders Correct.canLead rfl rfl hz hΔ k i
  exact ⟨E, rho, T, b₀, b₁, u, hs, hT, h,
    fun hk => h' (List.mem_singleton_self 1) (budget_covers hk)⟩

/-- **The same with growing faults**: the reader `u` is compromised at `κ`, after it read the
transaction, and another node is ready after both that and the recovery point. -/
theorem epbs_lateOutage_growth :
    ∃ (E : Env V) (rho : Model.Run (epbsFamily ep) E) (T b₀ b₁ : Time) (u : V) (κ : Time),
      (k : Time) * Δ ≤ T ∧ LateOutage (epbsLeaders ep) (epbsAdvert ep) Δ i rho T b₀ b₁ u ∧ T < κ ∧
      u ∈ rho.point.faultyAt κ ∧
      ∃ w t, b₁ + delays rho (epbsAdvert ep).params.recovery ≤ t ∧ κ ≤ t ∧ t ≤ rho.horizon ∧
        rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) w t := by
  have : ep.Stock := ⟨hq⟩
  have hz : (0 : Tx) ∉ [1] := by simp
  have h5 := Correct.room_population (ep := ep) hr
  obtain ⟨E, rho, T, b₀, b₁, u, κ, hT, h, hκ, huf, -, hw⟩ :=
    exists_lateOutage_growth Correct.admissible hr (by omega) (Correct.sleepyCorrect.liveOn V [1])
      Correct.leadersSend Correct.readsLeaders Correct.canLead rfl rfl hz hΔ k i
  exact ⟨E, rho, T, b₀, b₁, u, κ, hT, h, hκ, huf, hw⟩

end Consensus.EpbsGoldilocks
end
