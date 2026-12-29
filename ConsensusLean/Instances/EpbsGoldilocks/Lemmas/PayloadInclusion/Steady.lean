module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Calm
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.LeaderFacts
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Every slot is good on a steady run of ePBS

The outage runs of `Occurs` are steady until the outage starts (`Outages.Steady`): two validators at
most are away, and nothing that is sent is late. With five validators or more, enough of both
committees is there, so every slot with an honest, ready proposer is good (`goodSlots_of_steady`).
The same holds as long as everybody is honest and awake and nothing is late (`goodSlots_of_awake`).
What this needs of the fork choice is a hypothesis (`Followed`).

`occurs_if`: so the regimes occur, if transactions get in on steady runs. -/

namespace Consensus.EpbsGoldilocks.Correct
open Model Outages

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  {rho : Model.Run (epbsFamily ep) E}

open Classical in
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

/-- **Every slot is good on a steady run** of five validators or more on which every leader pattern
recurs, if the nodes follow the blocks of honest proposers. -/
theorem goodSlots_of_steady (h5 : 5 ≤ Fintype.card V)
    (clean : CleanRun (⟨E, rho⟩ : (epbsSystem ep V).Run)) (steady : Steady (committeeSeats ep) rho)
    (sync : rho.log.PSync rho.point 0)
    (led : ∀ cap i, LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap i 0 rho.horizon)
    (follow : ∀ i B, HonestProposal (⟨E, rho⟩ : (epbsSystem ep V).Run) i B →
      (∀ t, E.awake (rho.key B.proposer) t = true) →
      4 * E.ΔAC * (B.slot : Time) + 5 * E.ΔAC ≤ rho.horizon →
        Followed (⟨E, rho⟩ : (epbsSystem ep V).Run) rho.horizon B) :
    GoodSlotsOn rho 1 0 (rho.horizon - 5 * E.ΔAC) := by
  classical
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  have hv : rho.ExecutionValid := clean.1
  have hΔ := E.ΔAC_pos
  have calm : Calm r rho.horizon := ⟨steady.people, steady.causal, steady.served⟩
  intro t ht0 hte hth
  have hlen : delays rho (4 * ((1 : ℕ+) : Nat)) = 4 * E.ΔAC := by
    change ((4 * ((1 : ℕ+) : Nat) : Nat) : Time) * E.ΔAC = _
    norm_num
  rw [hlen] at hte ⊢
  have hw : ((((1 : ℕ+) : Nat) + 0 : Nat) : Time) * (4 * E.ΔAC) = 4 * E.ΔAC := by norm_num
  obtain ⟨s, h1, h2, h3⟩ := led .available (1 : ℕ+) t ht0
    (by change t + ((((1 : ℕ+) : Nat) + 0 : Nat) : Time) * (4 * E.ΔAC) ≤ rho.horizon
        rw [hw]; linarith)
    (by change t + ((((1 : ℕ+) : Nat) + 0 : Nat) : Time) * (4 * E.ΔAC) ≤ rho.horizon
        rw [hw]; linarith)
  have hs : (s : Time) * (4 * E.ΔAC) = 4 * E.ΔAC * s := mul_comm _ _
  change t < (s : Time) * (4 * E.ΔAC) at h1
  change (s : Time) * (4 * E.ΔAC) ≤ t + ((((1 : ℕ+) : Nat) : Nat) : Time) * (4 * E.ΔAC) at h2
  have h3 : Blocks.HonestReadyIn _ _ _ _ _ ((s : Time) * (4 * E.ΔAC)) _ := h3 0 List.mem_cons_self
  rw [hs] at h1 h2 h3
  have h2 : 4 * E.ΔAC * (s : Time) ≤ t + 4 * E.ΔAC := by simpa using h2
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht0
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => by subst h; simp at h1; linarith
  have hs1 : (1 : Time) ≤ s := by exact_mod_cast hs0
  have hs4 : 4 * E.ΔAC ≤ 4 * E.ΔAC * (s : Time) := le_mul_of_one_le_right (by linarith) hs1
  have hle : 4 * E.ΔAC * (s : Time) + 5 * E.ΔAC ≤ rho.horizon := by linarith
  have more (ro : Role) : ((rho.sel ro).filter fun k => Here r rho.horizon (rho.key k)).card ≤
      ((rho.sel ro).filter fun k => Here r (4 * E.ΔAC * s + 5 * E.ΔAC) (rho.key k)).card :=
    Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => Here.mono h hle)
  have hpr {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) :
      ∀ t, E.awake (rho.key B.proposer) t = true := by
    have hm := List.mem_of_getElem? hB.1
    refine ((calm.people _).resolve_right fun hf => ?_).2
    have := hf _ (hv.in_horizon _ hm).1 (hv.in_horizon _ hm).2 (hv.honest_only _ hm)
    exact Bool.false_ne_true (this.symm.trans (hv.tick_awake _ _ hm))
  have all (ro : Role) : (rho.sel ro).card ≤ Fintype.card V :=
    (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  have few {ro : Role} (hr : committeeSeats ep (pubOf E) ro) :
      ((rho.sel ro).filter fun k => Here r rho.horizon (rho.key k)).card = (rho.sel ro).card ∨
        Fintype.card V - 2 ≤
          ((rho.sel ro).filter fun k => Here r rho.horizon (rho.key k)).card :=
    here_card steady hr
  refine ⟨s, h1, h2, goodSlot_of_followed (r := r) (g := 0) clean
    ((sysOf_delivers_iff (F := epbsFamily ep) rho _ _).2 sync) ?_ hle hle (calm.mono ?_ hle)
    (fun i B hB hBs => follow i B hB (hpr hB.1) (by rw [hBs]; exact hle)) h3 ?_ ?_⟩
  · change (0 : Time) + 3 * E.ΔAC < 4 * E.ΔAC * s
    linarith
  · change (0 : Time) ≤ 4 * E.ΔAC * s + 5 * E.ΔAC
    linarith
  · have h1 := few (ro := .c1 s) (Or.inl ⟨s, rfl⟩)
    have h2 := all (.c1 s)
    change releaseCount (rho.sel (.c1 s)).card ≤
      ((rho.sel (.c1 s)).filter fun k => Here r rho.horizon (rho.key k)).card
    unfold releaseCount
    omega
  · refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 2 (more (.ptc s)))
    have h1 := few (ro := .ptc s) (Or.inr ⟨s, rfl⟩)
    have h2 := all (.ptc s)
    have h3 : (rho.sel (.ptc s)).card = min ep.ptcSeats (Fintype.card V) := hv.selValid (.ptc s)
    have h4 := ep.ptcSeats_pos
    change (rho.sel (.ptc s)).card < _
    omega

/-- **Every slot is good** as long as everybody is honest and awake and nothing is late, if the
nodes follow the blocks of honest proposers. -/
theorem goodSlots_of_awake [Nonempty V] {g a d w : Time}
    (clean : CleanRun (⟨E, rho⟩ : (epbsSystem ep V).Run)) (sync : rho.log.PSync rho.point g)
    (ha : g + 3 * E.ΔAC ≤ a) (eager : rho.log.EagerFrom rho.point 0) (served : rho.TicksServed)
    (causal : rho.Causal) (awake : ∀ v t, E.awake v t = true) (hd : d ≤ rho.horizon)
    (honest : rho.faultyAt d = ∅) (hw : 5 * E.ΔAC ≤ w)
    (follow : ∀ i B, HonestProposal (⟨E, rho⟩ : (epbsSystem ep V).Run) i B →
      a < 4 * E.ΔAC * (B.slot : Time) → 4 * E.ΔAC * (B.slot : Time) + w ≤ d →
        Followed (⟨E, rho⟩ : (epbsSystem ep V).Run) d B) :
    GoodSlotsOn rho 1 a (d - w) := by
  have hΔ := E.ΔAC_pos
  obtain ⟨calm, here⟩ := calm_of_eager (r := (⟨E, rho⟩ : (epbsSystem ep V).Run)) clean.1 eager
    served causal awake hd honest
  intro t hat htd hth
  have ha' := (le_max_left _ _).trans hat
  have ht0 := (le_max_right _ _).trans hat
  have hdel : delays rho (4 * ((1 : ℕ+) : Nat)) = 4 * E.ΔAC := by
    change ((4 * ((1 : ℕ+) : Nat) : Nat) : Time) * E.ΔAC = _
    norm_num
  rw [hdel] at htd ⊢
  obtain ⟨s, hlt, hle⟩ := exists_slot_after (E := E) ht0
  have hsd : 4 * E.ΔAC * (s : Time) + 5 * E.ΔAC ≤ d := by linarith
  refine ⟨s, hlt, hle, goodSlot_of_everybody (r := (⟨E, rho⟩ : (epbsSystem ep V).Run)) (g := g)
    clean ((sysOf_delivers_iff (F := epbsFamily ep) rho _ _).2 sync) ?_ (hsd.trans hd) hsd
    (calm.mono ?_ hsd) (fun i B hB hBs => follow i B hB (by rw [hBs]; linarith)
      (by rw [hBs]; linarith)) here⟩
  · change g + 3 * E.ΔAC < 4 * E.ΔAC * _
    linarith
  · change 0 ≤ 4 * E.ΔAC * _ + 5 * E.ΔAC
    linarith

/-- The outage fields of `Occurs` for ePBS, at regimes `Q` that contain the quiet outage runs, if
transactions get in on quiet steady runs. -/
theorem outagesOccur_if (hr : (epbsAdvert ep).params.Room (Fintype.card V))
    {Q : Regimes (epbsFamily ep)}
    (live : LiveOn (epbsLeaders ep) (epbsTxAdvert ep 1) (committeeSeats ep) V [])
    (out : ∀ {E : Env V} (rho : Model.Run (epbsFamily ep) E) T b₀ b₁, rho.ExecutionValid →
      ¬ rho.HashCollision → Shape.Quiet rho → Outage (epbsAdvert ep) rho T b₀ b₁ →
        Q.outage rho T b₀ b₁) :
    OutagesOccur (epbsLeaders ep) (epbsAdvert ep) Q V := by
  have h5 := room_population (ep := ep) hr
  have a := admissible (ep := ep)
  obtain ⟨h1, h2⟩ := outagesOccur_of (K := epbsTxAdvert ep 1) (Q := Q)
    ⟨a.catchUp_pos, a.θ_range, a.β_range, a.α_range, a.budget_pos⟩ hr (by omega) leadersSend
    readsLeaders (canLead (by omega)) rfl rfl live out
  exact ⟨h1, h2⟩

/-- **The regimes of ePBS occur**, at any timeout: on the quiet runs. -/
theorem occurs_if (hr : (epbsAdvert ep).params.Room (Fintype.card V))
    (live : LiveOn (epbsLeaders ep) (epbsTxAdvert ep 1) (committeeSeats ep) V []) :
    Occurs (epbsLeaders ep) (epbsAdvert ep) (regimes (epbsAdvert ep)) V := by
  have real : Consensus.Realizable
      ((Model.sysOf epbsSchema (epbsFamily ep) V).withValid (QuietRun ep V))
      (((epbsLeaders ep).progress V).withValid (QuietRun ep V)) (epbsAdvert ep).contract := by
    rw [← epbsLeaders_progress]
    exact realizable_quiet hr
  exact occurs_of_realizable_on (fun _ h => h.1) real
    (fun _ _ _ _ h => h) (fun _ _ _ h => h) (outagesOccur_if hr live fun _ _ _ _ _ _ _ h => h)

end Consensus.EpbsGoldilocks.Correct
end
