module
public import ConsensusLeanTest.Outage.Goldilocks
public import ConsensusLeanTest.Outage.Epbs

@[expose] public section

/-! # A stronger wording of the certified outage examples (a proposal)

`OutageExamples` holds the two outage fields of `Occurs` in a stronger wording: a message is late,
and before the outage a ready node read a transaction as stable. The regimes are a parameter, as in
`Occurs`. `OutageExamples.outage_old` and `OutageExamples.outageGrowth_old` give back the present
fields; `goldilocks_outageExamples` and `epbs_outageExamples` show that both protocols meet the new
ones under the assumptions of the certified statements. -/

namespace Consensus.Outages
open Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O}

/-- The two outage fields of `Occurs`, in the proposed wording. -/
structure OutageExamples (L : Leaders F) (K : Advert) (R : Regimes F) (V : Type) [Fintype V]
    [DecidableEq V] : Prop where
  /-- An outage armed as late as wished, in which a message is late. Before it, the ready node `u`
  read a transaction as stable. -/
  outage : ∀ (Δ : Time) (k : Nat), 1 < Δ →
    ∃ (E : Env V) (rho : Model.Run F E) (T b₀ b₁ : Time) (u : V),
      CleanAt Δ rho ∧ StaticFaults rho.point ∧ R.outage rho T b₀ b₁ ∧ (k : Time) * Δ ≤ T ∧
      OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁ rho.point ∧
      LateMessage rho b₀ b₁ ∧ ReadsSomething K rho T u
  /-- The same with growing faults: `u` is compromised at `κ`, with a reader ready after both that
  and the recovery point. -/
  outageGrowth : ∀ (Δ : Time) (k : Nat), 1 < Δ →
    ∃ (E : Env V) (rho : Model.Run F E) (T b₀ b₁ : Time) (u : V) (κ : Time),
      CleanAt Δ rho ∧ R.outage rho T b₀ b₁ ∧ (k : Time) * Δ ≤ T ∧
      OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁ rho.point ∧
      LateMessage rho b₀ b₁ ∧ ReadsSomething K rho T u ∧ T < κ ∧ u ∈ rho.point.faultyAt κ ∧
      ∃ w t, b₁ + delays rho K.params.recovery ≤ t ∧ κ ≤ t ∧ t ≤ rho.horizon ∧
        rho.point.Ready (delays rho K.params.catchUp) w t

variable {L : Leaders F} {K : Advert} {R : Regimes F} {V : Type} [Fintype V] [DecidableEq V]

/-- The proposed `outage` implies the present one. -/
theorem OutageExamples.outage_old (h : OutageExamples L K R V) : ∀ (Δ : Time) (k : Nat), 1 < Δ →
    ∃ (E : Env V) (rho : Model.Run F E) (T b₀ b₁ : Time),
      CleanAt Δ rho ∧ StaticFaults rho.point ∧ R.outage rho T b₀ b₁ ∧ (k : Time) * Δ ≤ T ∧
      OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁
        rho.point := by
  intro Δ k hΔ
  obtain ⟨E, rho, T, b₀, b₁, u, h1, h2, h3, h4, h5, -, -⟩ := h.outage Δ k hΔ
  exact ⟨E, rho, T, b₀, b₁, h1, h2, h3, h4, h5⟩

/-- The proposed `outageGrowth` implies the present one. -/
theorem OutageExamples.outageGrowth_old (h : OutageExamples L K R V) :
    ∀ (Δ : Time) (k : Nat), 1 < Δ →
    ∃ (E : Env V) (rho : Model.Run F E) (T b₀ b₁ : Time) (u : V) (κ : Time),
      CleanAt Δ rho ∧ R.outage rho T b₀ b₁ ∧ (k : Time) * Δ ≤ T ∧
      OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁ rho.point ∧
      rho.point.Ready (delays rho K.params.catchUp) u T ∧ T < κ ∧ u ∈ rho.point.faultyAt κ ∧
      ∃ w t, b₁ + delays rho K.params.recovery ≤ t ∧ κ ≤ t ∧ t ≤ rho.horizon ∧
        rho.point.Ready (delays rho K.params.catchUp) w t := by
  intro Δ k hΔ
  obtain ⟨E, rho, T, b₀, b₁, u, κ, h1, h2, h3, h4, -, h5, h6⟩ := h.outageGrowth Δ k hΔ
  exact ⟨E, rho, T, b₀, b₁, u, κ, h1, h2, h3, h4, h5.1, h6⟩

end Consensus.Outages

open Consensus Consensus.Goldilocks.AsChainShape in
/-- Goldilocks meets the proposed wording, under the assumptions of `GoldilocksRegimesOccur`. -/
theorem Consensus.Goldilocks.goldilocks_outageExamples (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
    (hr : (goldilocksAdvert A).params.Room (Fintype.card V)) :
    Outages.OutageExamples (goldilocksLeaders S) (goldilocksAdvert A)
      (regimes (goldilocksLeaders S) (goldilocksAdvert A)) V where
  outage Δ k hΔ := by
    obtain ⟨E, rho, T, b₀, b₁, u, hs, hT, h, -⟩ := goldilocks_lateOutage S hq A V hr hΔ k
    exact ⟨E, rho, T, b₀, b₁, u, h.clean, hs, h.outage, hT, h.active, h.late, h.stake⟩
  outageGrowth Δ k hΔ := by
    obtain ⟨E, rho, T, b₀, b₁, u, κ, hT, h, hκ⟩ := goldilocks_lateOutage_growth S hq A V hr hΔ k
    exact ⟨E, rho, T, b₀, b₁, u, κ, h.clean, h.outage, hT, h.active, h.late, h.stake, hκ⟩

/-- ePBS meets the proposed wording, under the assumptions of `EpbsRegimesOccur`. -/
theorem Consensus.EpbsGoldilocks.epbs_outageExamples (ep : EpbsParams) (V : Type) [Fintype V]
    [DecidableEq V] (hq : ∀ gp, ep.quorum gp = .stock gp.n gp.hn)
    (hr : (epbsAdvert ep).params.Room (Fintype.card V)) :
    Outages.OutageExamples (epbsLeaders ep) (epbsAdvert ep)
      (regimes (epbsLeaders ep) (epbsAdvert ep)) V where
  outage Δ k hΔ := by
    obtain ⟨E, rho, T, b₀, b₁, u, hs, hT, h, -⟩ := epbs_lateOutage ep hq V hr hΔ k
    exact ⟨E, rho, T, b₀, b₁, u, h.clean, hs, h.outage, hT, h.active, h.late, h.stake⟩
  outageGrowth Δ k hΔ := by
    obtain ⟨E, rho, T, b₀, b₁, u, κ, hT, h, hκ⟩ := epbs_lateOutage_growth ep hq V hr hΔ k
    exact ⟨E, rho, T, b₀, b₁, u, κ, h.clean, h.outage, hT, h.active, h.late, h.stake, hκ⟩
end
