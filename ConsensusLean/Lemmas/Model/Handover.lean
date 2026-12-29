module
public import ConsensusLean.Milestones.Continuation
public import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Model.Truncate
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The hand-over regime (generic facts)

* Past the horizon the hand-over is the healthy regime (`Handover.healthy_past`), a healthy run
  hands over at its horizon (`Handover.of_healthy`), and the run cut short at a hand-over within the
  horizon is healthy (`Handover.healthy_upTo`).
* Full participation on `[max g 0, T]` extends the sleepy budget at `T` back to `readyFrom`
  (`Handover.sleepyOn_from_ready`), and with the bound on the committees that cross `T` the
  committee budget too (`Handover.committeeSleepyOn_from_ready`).
* A protocol that is healthy-correct continues if its guarantees hold on the runs that hand over
  within their horizon (`Continues.of_healthy`). -/

namespace Consensus

open Model

namespace EnvPoint

variable {V : Type} [Fintype V] {p : EnvPoint V}

/-- **An awake committee with an honest majority is sleepy**: where every honest validator is awake
on the ready window, the ready members are those not compromised by the look-ahead, and at `θ ≤ ½`
an honest majority of the committee is enough. -/
theorem committeeSleepyOn_of_awake [DecidableEq V] {K : Time → Finset V} {θ : ℚ} (hθ : θ ≤ 1 / 2)
    {c W a b : Time} (hW : 0 ≤ W) (hb : b ≤ p.horizon)
    (h : ∀ t, a ≤ t → t ≤ b → (K t).Nonempty →
      (∀ v u, max 0 (t - c - 1) ≤ u → u ≤ t → p.HonestAt v u → p.env.awake v u = true) ∧
        2 * (p.faultyAt (p.lookAhead W t) ∩ K t).card < (K t).card) :
    p.CommitteeSleepyOn K θ 0 c W a b := by
  classical
  intro t hat htb hne
  obtain ⟨haw, hF⟩ := h t hat htb hne
  set C := K t
  set D := p.lookAhead W t
  have htL : t ≤ D := le_min (le_add_of_nonneg_right hW) (htb.trans hb)
  -- the ready members are the members not compromised by `D`
  have hR : (p.retain D).readyAt c t ∩ C = C \ p.faultyAt D := by
    ext v
    simp only [readyAt, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hv, -⟩, hvC⟩
      exact ⟨hvC, hv⟩
    · rintro ⟨hvC, hv⟩
      exact ⟨⟨hv, fun u hu hut => haw v u hu hut fun hf =>
        hv (p.faultyAt_mono (hut.trans htL) hf)⟩, hvC⟩
  have hsplit := Finset.card_sdiff_add_card_inter C (p.faultyAt D)
  rw [Finset.inter_comm C (p.faultyAt D)] at hsplit
  change (if (0 : Time) ≤ 0 then _ else _)
  simp only [le_refl, ↓reduceIte]
  change θ * ((((p.retain D).readyAt c t ∩ C).card + (p.faultyAt D ∩ C).card : Nat) : ℚ) <
    (((p.retain D).readyAt c t ∩ C).card : ℚ)
  rw [hR]
  have hlt : ((p.faultyAt D ∩ C).card : ℚ) < ((C \ p.faultyAt D).card : ℚ) := by
    exact_mod_cast (by omega : (p.faultyAt D ∩ C).card < (C \ p.faultyAt D).card)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hθ (by positivity :
    (0 : ℚ) ≤ ((C \ p.faultyAt D).card : ℚ) + ((p.faultyAt D ∩ C).card : ℚ))]

end EnvPoint

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {L : Leaders F} {K : Advert} {rho : Run F E} {g T : Time}

omit [DecidableEq V] in
private theorem delays_nonneg (rho : Run F E) (n : Nat) : 0 ≤ delays rho n :=
  mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le

/-- **A hand-over at or after the horizon is the healthy regime**: faults only grow, and the
windows that start at `max g 0` end at the horizon. -/
theorem Handover.healthy_past (h : Handover K rho g T) (hT : rho.horizon ≤ T) :
    Healthy K rho g := by
  obtain ⟨hf, haw⟩ := h.healthy
  refine ⟨h.sync, ⟨lt_of_le_of_lt ?_ hf, fun v t hg ht => haw v t hg (ht.trans hT)⟩,
    fun v o t hs hv hr w a hta _ hh hw ha =>
      h.slow v o t hs hv hr w a hta ((hh : _ ≤ rho.horizon).trans hT) hh hw ha,
    fun t ht htb hne => lt_of_le_of_lt ?_ (h.healthyCommittee t ht (htb.trans hT) hne)⟩
  · exact_mod_cast Finset.card_le_card (rho.point.faultyAt_mono hT)
  · exact_mod_cast Finset.card_le_card
      (Finset.inter_subset_inter_right (rho.point.faultyAt_mono hT))

/-- **Committee sleepy participation from `readyFrom`.** Full participation on `[max g 0, T]`
extends the committee budget at `T` back to `readyFrom`, at `θ ≤ ½` and a committee look-ahead of
at most six delays. At `t ∈ [readyFrom g, T)` every member of the committee selected at `t` that is
not compromised by the look-ahead of `t` is honest, hence awake, on the ready window of `t`, which
lies in `[max g 0, T]`: so the ready members and the retained faulty members make up the
committee, and the faulty ones are fewer than half of it by the bound on crossing committees. -/
theorem Handover.committeeSleepyOn_from_ready (h : Handover K rho g T)
    (hθ : K.params.θ ≤ 1 / 2) (hW : K.params.committeeAhead ≤ 6) :
    rho.point.CommitteeSleepyOn (committee rho) K.params.θ 0 (delays rho K.params.catchUp)
      (delays rho K.params.committeeAhead) (readyFrom K rho g) rho.horizon := by
  classical
  intro t ht htb hne
  rcases le_or_gt T t with hTt | htT
  · exact h.sleepyCommittee t hTt htb hne
  set p := rho.point
  set C := committee rho t
  set D := p.lookAhead (delays rho K.params.committeeAhead) t
  have hc0 := delays_nonneg rho K.params.catchUp
  have ht' : max g 0 + delays rho K.params.catchUp + 1 ≤ t := ht
  refine EnvPoint.committeeSleepyOn_of_awake hθ (delays_nonneg rho _) htb (fun s hs hst hne =>
    ?_) t le_rfl le_rfl hne
  obtain rfl : s = t := le_antisymm hst hs
  refine ⟨fun v u hu hut hf => h.healthy.2 v u ?_ (hut.trans htT.le) hf, ?_⟩
  · linarith only [ht', hu, le_max_right 0 (s - delays rho K.params.catchUp - 1)]
  -- the faulty members by the look-ahead are fewer than half of the committee
  have h6 : delays rho K.params.committeeAhead ≤ delays rho 6 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hW) E.ΔAC_pos.le
  have hLM : rho.point.lookAhead (delays rho K.params.committeeAhead) s ≤
      min (s + delays rho 6) rho.horizon := min_le_min_right _ (by linarith only [h6])
  refine lt_of_le_of_lt ?_ (h.crossing s (by linarith only [ht', hc0]) (le_min htT.le htb) hne)
  exact Nat.mul_le_mul_left 2 (Finset.card_le_card
    (Finset.inter_subset_inter_right (rho.point.faultyAt_mono hLM)))

/-- **Continuation from the healthy guarantees**: they cover the hand-overs at or after the horizon,
so only runs that hand over within their horizon, without a forgery or a collision, remain. -/
theorem Continues.of_healthy {L : Leaders F} {K : Advert} (healthy : HealthyCorrect L K)
    (safe : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {rho : Run F E},
      rho.ExecutionValid → ¬ rho.HashCollision → ∀ {g T : Time}, Handover K rho g T →
      T ≤ rho.horizon → ∀ {cap : Capability}, cap ≠ .final → ∀ {out : O.Id},
      O.output cap = some out → ∀ {i : K.Idx}, healFrom K rho cap i g ≤ T →
      LedOn L K rho cap i (readyFrom K rho g) (healFrom K rho cap i g) →
        (reads rho).ReadySafe (delays rho K.params.catchUp) out (healFrom K rho cap i g))
    (live : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {rho : Run F E},
      rho.ExecutionValid → ¬ rho.HashCollision → ∀ {g T : Time}, Handover K rho g T →
      T ≤ rho.horizon → ∀ {cap : Capability}, cap ≠ .final → ∀ {out : O.Id},
      O.output cap = some out → ∀ {i : K.Idx}, healFrom K rho cap i g ≤ T →
      LedOn L K rho cap i (readyFrom K rho g) rho.horizon →
        (reads rho).TxLive (delays rho K.params.catchUp) out (healFrom K rho cap i g)
          (delays rho (K.params.latency cap i))) : Continues L K := by
  intro V _ _ E rho hs
  by_cases hbad : rho.Forgery ∨ rho.HashCollision
  · exact .inr hbad
  have h := (healthy V E rho hs).resolve_right hbad
  refine or_failure_of_valid hs fun hv hc => ⟨?_, ?_⟩
  · intro cap out hcap hout i g T hh hheal hled
    rcases le_total rho.horizon T with hT | hT
    · exact h.healedSafe cap out hcap hout i g (hh.healthy_past hT) hled
    · exact safe hv hc hh hT hcap hout hheal hled
  · intro cap out hcap hout i g T hh hheal hled
    rcases le_total rho.horizon T with hT | hT
    · exact h.healthyLive cap out hout i g (hh.healthy_past hT) hled
    · exact live hv hc hh hT hcap hout hheal hled

end Consensus

end
