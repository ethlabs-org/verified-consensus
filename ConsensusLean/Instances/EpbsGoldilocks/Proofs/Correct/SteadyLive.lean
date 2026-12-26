module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.LeaderFacts
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Proofs.RegimesRealizable.LateOutage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Outside
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Genesis
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OfflineRows
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.PayloadLive
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Every slot is good on a steady run of ePBS

The outage runs of `Occurs` are steady until the outage starts (`Outages.Steady`): two validators at
most are away, and nothing that is sent is late. With five validators or more, enough of both
committees is there, so every slot with an honest, ready proposer is good, and transactions get in
(`txLive_steady`). -/

namespace Consensus.EpbsGoldilocks.Correct
open Model Outages

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  {rho : Model.Run (epbsFamily ep) E}

/-- Of a committee, everybody is there, or all validators but two. -/
private theorem here_card (h : Steady (committeeSeats ep) rho) {ro : Role}
    (hr : committeeSeats ep (pubOf E) ro) :
    ((rho.sel ro).filter fun k => Here (⟨E, rho⟩ : (epbsSystem ep V).Run) rho.horizon
      (rho.key k)).card = (rho.sel ro).card ∨
    Fintype.card V - 2 ≤ ((rho.sel ro).filter fun k =>
      Here (⟨E, rho⟩ : (epbsSystem ep V).Run) rho.horizon (rho.key k)).card := by
  classical
  obtain ⟨f, s, here, fits⟩ := h.seats
  have hk : ∀ k, k ≠ rho.key.symm f → k ≠ rho.key.symm s →
      Here (⟨E, rho⟩ : (epbsSystem ep V).Run) rho.horizon (rho.key k) := fun k h1 h2 =>
    here _ (fun h => h1 (by rw [← h, Equiv.symm_apply_apply]))
      fun h => h2 (by rw [← h, Equiv.symm_apply_apply])
  rcases fits ro hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl (congrArg Finset.card (Finset.filter_true_of_mem fun k hm =>
      hk k (fun h => h1 (h ▸ hm)) fun h => h2 (h ▸ hm)))
  · refine .inr (le_trans ?_ (Finset.card_le_card (s := ((rho.sel ro).erase
      (rho.key.symm f)).erase (rho.key.symm s)) fun k hm => ?_))
    · have h3 := Finset.pred_card_le_card_erase (s := rho.sel ro) (a := rho.key.symm f)
      have h4 := Finset.pred_card_le_card_erase (s := (rho.sel ro).erase (rho.key.symm f))
        (a := rho.key.symm s)
      by_cases hs : rho.key.symm s ∈ rho.sel ro
      · have := not_lt.1 fun h => h2 h hs
        omega
      · rw [Finset.erase_eq_of_notMem fun h => hs (Finset.mem_of_mem_erase h)]
        omega
    · obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hm
      obtain ⟨h4, h5⟩ := Finset.mem_erase.1 h4
      exact Finset.mem_filter.2 ⟨h5, hk k h4 h3⟩

/-- **Transactions get in on a steady run** of five validators or more on which every leader pattern
recurs: every slot is good. -/
theorem txLive_steady (h5 : 5 ≤ Fintype.card V)
    (h : RunSleepy (⟨E, rho⟩ : (epbsSystem ep V).Run)) (steady : Steady (committeeSeats ep) rho)
    (hsl : Sleepy (epbsAdvert ep) rho)
    (led : ∀ cap i, LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap i 0 rho.horizon) :
    (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) .confirmed 0
      (delays rho (4 * ((1 : ℕ+) : Nat) + 12)) := by
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  have hv : rho.ExecutionValid := h.clean.1
  have hΔ := E.ΔAC_pos
  have svc := sleepyRowInputs.service r h.clean.1 h.clean.2 h.sleepy
  have calm : Calm r rho.horizon := ⟨steady.people, steady.causal, steady.served⟩
  refine txLive_of_goodSlots hv h.fromGenesis svc (by simp [Start.genesis]) le_rfl (b := 0)
    (by simp) (e := rho.horizon - 5 * E.ΔAC) ?_ (by linarith)
  intro t ht0 hte hth
  have hlen : delays rho (4 * ((1 : ℕ+) : Nat)) = 4 * E.ΔAC := by
    change ((4 * ((1 : ℕ+) : Nat) : Nat) : Time) * E.ΔAC = _
    norm_num
  rw [hlen] at hte ⊢
  have hw : ((((1 : ℕ+) : Nat) + 0 : Nat) : Time) * (4 * E.ΔAC) = 4 * E.ΔAC := by norm_num
  obtain ⟨s, h1, h2, h3⟩ := led .available 1 t ht0
    (by change t + ((((1 : ℕ+) : Nat) + 0 : Nat) : Time) * (4 * E.ΔAC) ≤ rho.horizon
        rw [hw]; linarith)
    (by change t + ((((1 : ℕ+) : Nat) + 0 : Nat) : Time) * (4 * E.ΔAC) ≤ rho.horizon
        rw [hw]; linarith)
  have hs : (s : Time) * (4 * E.ΔAC) = 4 * E.ΔAC * s := mul_comm _ _
  change t < (s : Time) * (4 * E.ΔAC) at h1
  change (s : Time) * (4 * E.ΔAC) ≤ t + ((((1 : ℕ+) : Nat) : Nat) : Time) * (4 * E.ΔAC) at h2
  have h3 : Blocks.HonestReadyIn _ _ _ _ _ ((s : Time) * (4 * E.ΔAC)) _ := h3 0 (by simp)
  rw [hs] at h1 h2 h3
  have h2 : 4 * E.ΔAC * (s : Time) ≤ t + 4 * E.ΔAC := by simpa using h2
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht0
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => by subst h; simp at h1; linarith
  have hs1 : (1 : Time) ≤ s := by exact_mod_cast hs0
  have hs4 : 4 * E.ΔAC ≤ 4 * E.ΔAC * (s : Time) := le_mul_of_one_le_right (by linarith) hs1
  have hle : 4 * E.ΔAC * (s : Time) + 5 * E.ΔAC ≤ rho.horizon := by linarith
  have more (ro : Role) : ((rho.sel ro).filter fun k => Here r rho.horizon (rho.key k)).card ≤
      ((rho.sel ro).filter fun k => Here r (4 * E.ΔAC * s + 5 * E.ΔAC) (rho.key k)).card :=
    Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.mono hle)
  have all (ro : Role) : (rho.sel ro).card ≤ Fintype.card V :=
    (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  refine ⟨s, h1, h2, goodSlot_of_calm (r := r) (g := 0) sleepyReadInputs h.fromGenesis svc
    ((sysOf_delivers_iff (F := epbsFamily ep) rho _ _).2 hsl.1) hs0 ?_ hle
    (calm.mono ?_ hle) h3 ?_ ?_⟩
  · change (0 : Time) + 3 * E.ΔAC < 4 * E.ΔAC * s
    linarith
  · change (0 : Time) ≤ 4 * E.ΔAC * s + 5 * E.ΔAC
    linarith
  · have h1 := here_card steady (ro := .c1 s) (.inl ⟨s, rfl⟩)
    have h2 := more (.c1 s)
    have h3 := all (.c1 s)
    have h4 := Finset.card_filter_le (rho.sel (.c1 s)) fun k => Here r rho.horizon (rho.key k)
    change releaseCount (rho.sel (.c1 s)).card ≤ _
    refine le_trans ?_ h2
    unfold releaseCount
    omega
  · have h1 := here_card steady (ro := .ptc s) (.inr ⟨s, rfl⟩)
    have h2 := more (.ptc s)
    have h3 := all (.ptc s)
    have h4 : 0 < (rho.sel (.ptc s)).card := by
      rw [show (rho.sel (.ptc s)).card = min ep.ptcSeats (Fintype.card V) from
        hv.selValid (.ptc s)]
      have := ep.ptcSeats_pos
      omega
    change (rho.sel (.ptc s)).card < 2 * _
    omega

/-- **What the outage runs of `Occurs` use of ePBS**, with the latency of transactions where every
slot is good: they are live on steady runs. `fails` says that the faulty validators pass no
certificate alone. -/
theorem liveOn (h5 : 5 ≤ Fintype.card V) {ys : List Tx}
    (sleepy : ∀ {E : Env V} {rho : Model.Run (epbsFamily ep) E}, rho.ExecutionValid →
      ¬ rho.HashCollision → (ys = [] → Shape.Quiet rho) → Sleepy (epbsAdvert ep) rho →
      RunSleepy (⟨E, rho⟩ : (epbsSystem ep V).Run)) :
    LiveOn (epbsLeaders ep) (epbsTxAdvert ep 1) (committeeSeats ep) V ys := by
  intro E rho hv hc hq steady hsl led cap g hcap hg _
  have live := txLive_steady h5 (sleepy hv hc hq hsl) steady hsl led
  cases cap <;> first | exact absurd rfl hcap | (obtain rfl := Option.some.inj hg; exact live)

/-- The outage fields of `Occurs` for ePBS, at regimes `Q` that contain the quiet outage runs. -/
theorem outagesOccur (hr : (epbsAdvert ep).params.Room (Fintype.card V))
    {Q : Regimes (epbsFamily ep)}
    (sleepy : ∀ {E : Env V} {rho : Model.Run (epbsFamily ep) E}, rho.ExecutionValid →
      ¬ rho.HashCollision → Shape.Quiet rho → Sleepy (epbsAdvert ep) rho →
      RunSleepy (⟨E, rho⟩ : (epbsSystem ep V).Run))
    (out : ∀ {E : Env V} (rho : Model.Run (epbsFamily ep) E) T b₀ b₁, rho.ExecutionValid →
      ¬ rho.HashCollision → Shape.Quiet rho → Outage (epbsAdvert ep) rho T b₀ b₁ →
        Q.outage rho T b₀ b₁) :
    Shape.OutagesOccur (epbsLeaders ep) (epbsAdvert ep) Q V := by
  have h5 := room_population (ep := ep) hr
  have a := admissible (ep := ep)
  obtain ⟨h1, h2⟩ := outagesOccur_of (K := epbsTxAdvert ep 1) (Q := Q)
    ⟨a.catchUp_pos, a.θ_range, a.β_range, a.α_range, a.budget_pos⟩ hr (by omega) leadersSend
    readsLeaders (canLead (by omega)) rfl rfl
    (liveOn h5 fun hv hc hq hsl => sleepy hv hc (hq rfl) hsl) out
  exact ⟨h1, h2⟩

end Consensus.EpbsGoldilocks.Correct
end
