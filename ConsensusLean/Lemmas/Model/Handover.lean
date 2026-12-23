module
public import ConsensusLean.Milestones.Continuation
public import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Model.Truncate
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The hand-over regime (generic facts)

* Past the horizon the hand-over is the healthy regime (`Handover.healthy_past`), and the run cut
  short at a hand-over within the horizon is healthy (`Handover.healthy_upTo`).
* Full participation on `[max g 0, T]` extends the sleepy budget at `T` back to `readyFrom`
  (`Handover.sleepyOn_from_ready`), and with the bound on the committees that cross `T` the
  committee budget too (`Handover.committeeSleepyOn_from_ready`).
* A protocol that is healthy-correct continues if its guarantees hold on the runs that hand over
  within their horizon (`Continues.of_healthy`). -/

namespace Consensus

open Model

namespace EnvPoint

variable {V : Type} [Fintype V] {p : EnvPoint V}

/-- On a retained view, the ready validators and the retained faults are disjoint. -/
private theorem card_readyAt_retain_add_le (c t D : Time) :
    ((p.retain D).readyAt c t).card + (p.faultyAt D).card ≤ Fintype.card V := by
  classical
  have hdis : Disjoint ((p.retain D).readyAt c t) (p.faultyAt D) := by
    refine Finset.disjoint_left.mpr fun v hv hf => ?_
    unfold readyAt at hv
    exact (Finset.mem_filter.mp hv).2.1 hf
  rw [← Finset.card_union_of_disjoint hdis]
  exact Finset.card_le_univ _

/-- On a retained view, a validator compromised by the retention time `D` only after the ready
window of `t` (`t ≤ D`), and awake whenever honest on that window, is ready at `t`: so the ready
validators and the retained faults make up all validators. -/
private theorem card_readyAt_retain_add_eq {c t D : Time} (htD : t ≤ D)
    (haw : ∀ v u, max 0 (t - c - 1) ≤ u → u ≤ t → p.HonestAt v u → p.env.awake v u = true) :
    ((p.retain D).readyAt c t).card + (p.faultyAt D).card = Fintype.card V := by
  classical
  refine le_antisymm (card_readyAt_retain_add_le c t D) ?_
  have hsub : Finset.univ \ p.faultyAt D ⊆ (p.retain D).readyAt c t := by
    intro v hv
    have hvD : v ∉ p.faultyAt D := (Finset.mem_sdiff.mp hv).2
    unfold readyAt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD,
      fun u hu ht => haw v u hu ht fun hf => hvD (p.faultyAt_mono (ht.trans htD) hf)⟩
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (p.faultyAt D))
  rw [Finset.card_univ] at hc
  have := Finset.card_le_card hsub
  omega

end EnvPoint

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {L : Leaders F} {K : Advert} {rho : Run F E} {g T : Time}

omit [DecidableEq V] in
private theorem delays_nonneg (rho : Run F E) (n : Nat) : 0 ≤ delays rho n :=
  mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le

private theorem le_deadline {D : Time} (hD : 0 < D) (g a : Time) : a ≤ max a g + D - 1 := by
  have := le_max_left a g
  have : 1 ≤ D := hD
  linarith

/-- **A hand-over at or after the horizon is the healthy regime**: faults only grow, and the
windows that start at `max g 0` end at the horizon. -/
theorem Handover.healthy_past (h : Handover L K rho g T) (hT : rho.horizon ≤ T) :
    Healthy L K rho g := by
  obtain ⟨hf, haw⟩ := h.healthy
  refine ⟨h.sync, ⟨lt_of_le_of_lt ?_ hf, fun v t hg ht => haw v t hg (ht.trans hT)⟩,
    fun v o t hs hv hr w a hta _ hh hw ha =>
      h.slow v o t hs hv hr w a hta ((hh : _ ≤ rho.horizon).trans hT) hh hw ha,
    fun t ht htb hne => lt_of_le_of_lt ?_ (h.healthyCommittee t ht (htb.trans hT) hne)⟩
  · exact_mod_cast Finset.card_le_card (rho.point.faultyAt_mono hT)
  · exact_mod_cast Finset.card_le_card
      (Finset.inter_subset_inter_right (rho.point.faultyAt_mono hT))

/-- **The run up to the hand-over is healthy.** -/
theorem Handover.healthy_upTo (hL : L.Observes) (hv : rho.ExecutionValid)
    (h : Handover L K rho g T) (hT : T ≤ rho.horizon) : Healthy L K (rho.upTo T) g := by
  have he : rho.upTo T = rho.truncate T := (rho.truncate_eq T).symm
  have hag := (rho.truncate_prefix hv T).2.2.1
  rw [← he] at hag
  refine (healthy_iff hL (rho.upTo T) g).1 ?_
  have hs := (sysOf_delivers_iff (F := F) rho _ _).2 h.sync
  have hslow := (sysOf_arrives_iff (F := F) rho (sysOf_log_slow rho) _ _).2 h.slow
  have hc : (sysExternal O F V).selected E ((rho.upTo T).key, (rho.upTo T).sel) =
      committee L rho := (selected_eq hL (rho.upTo T)).trans rfl
  refine ⟨?_, h.healthy, ?_, ?_⟩
  · exact CommLog.Delivers.prefix (hs.reindex (fun _ => le_rfl) (fun _ => rfl) hT) hag hT
      (le_deadline E.ΔAC_pos g)
  · change CommLog.SlowWithin _ _ _ _
    unfold CommLog.SlowWithin
    rw [hag.2.2]
    exact CommLog.Arrives.prefix hslow hag hT
      (le_deadline (mul_pos (by exact_mod_cast K.params.slowDelay.pos) E.ΔAC_pos) g)
  · have := h.healthyCommittee
    rw [← hc] at this
    exact this

/-- Full participation on `[max g 0, T]` extends the sleepy budget at `T` back to `readyFrom`. At
`t ∈ [readyFrom g, T)` every validator not compromised by the look-ahead of `t` is honest, hence
awake, on the ready window of `t`, which lies in `[max g 0, T]`: so the ready validators and the
retained faults make up all validators at `t`. At `T` they make up at most all validators, the
faults at the look-ahead of `t` are at most those at the look-ahead of `T`, and `θ ≤ 1`. -/
theorem Handover.sleepyOn_from_ready (h : Handover L K rho g T) (hT : T ≤ rho.horizon)
    (hθ : K.params.θ ≤ 1) :
    rho.point.SleepyOn K.params.θ (delays rho K.params.catchUp) (delays rho K.params.ahead)
      (readyFrom K rho g) rho.horizon := by
  intro t ht htb
  rcases le_or_gt T t with hTt | htT
  · exact h.sleepy t hTt htb
  have hW := delays_nonneg rho K.params.ahead
  have ht' : max g 0 + delays rho K.params.catchUp + 1 ≤ t := ht
  have hDt : t ≤ rho.point.lookAhead (delays rho K.params.ahead) t :=
    le_min (le_add_of_nonneg_right hW) htb
  have hDtT : rho.point.lookAhead (delays rho K.params.ahead) t ≤
      rho.point.lookAhead (delays rho K.params.ahead) T :=
    min_le_min_right _ (by linarith only [htT])
  have heq := EnvPoint.card_readyAt_retain_add_eq (c := delays rho K.params.catchUp) hDt
    fun v u hu hut hv => h.healthy.2 v u
      (by linarith only [ht', hu, le_max_right 0 (t - delays rho K.params.catchUp - 1)])
      (hut.trans htT.le) hv
  have hle := EnvPoint.card_readyAt_retain_add_le (p := rho.point) (delays rho K.params.catchUp) T
    (rho.point.lookAhead (delays rho K.params.ahead) T)
  have hF := Finset.card_le_card (rho.point.faultyAt_mono hDtT)
  have hT' := h.sleepy T le_rfl hT
  unfold EnvPoint.ReadyAbove EnvPoint.faultCount at hT' ⊢
  set Rt := (rho.point.retain (rho.point.lookAhead (delays rho K.params.ahead) t)).readyAt
    (delays rho K.params.catchUp) t
  set RT := (rho.point.retain (rho.point.lookAhead (delays rho K.params.ahead) T)).readyAt
    (delays rho K.params.catchUp) T
  set Ft := rho.point.faultyAt (rho.point.lookAhead (delays rho K.params.ahead) t)
  set FT := rho.point.faultyAt (rho.point.lookAhead (delays rho K.params.ahead) T)
  change K.params.θ * ((RT.card : ℚ) + FT.card) < RT.card at hT'
  change K.params.θ * ((Rt.card : ℚ) + Ft.card) < Rt.card
  have heq' : (Rt.card : ℚ) + Ft.card = Fintype.card V := by exact_mod_cast heq
  have hle' : (RT.card : ℚ) + FT.card ≤ Fintype.card V := by exact_mod_cast hle
  have hF' : (Ft.card : ℚ) ≤ FT.card := by exact_mod_cast hF
  have hslack := mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr hle')
  rw [heq']
  linarith

/-- **Committee sleepy participation from `readyFrom`.** Full participation on `[max g 0, T]`
extends the committee budget at `T` back to `readyFrom`, at `θ ≤ ½` and a committee look-ahead of
at most six delays. At `t ∈ [readyFrom g, T)` every member of the committee selected at `t` that is
not compromised by the look-ahead of `t` is honest, hence awake, on the ready window of `t`, which
lies in `[max g 0, T]`: so the ready members and the retained faulty members make up the
committee, and the faulty ones are fewer than half of it by the bound on crossing committees. -/
theorem Handover.committeeSleepyOn_from_ready (h : Handover L K rho g T)
    (hθ : K.params.θ ≤ 1 / 2) (hW : K.params.committeeAhead ≤ 6) :
    rho.point.CommitteeSleepyOn (committee L rho) K.params.θ 0 (delays rho K.params.catchUp)
      (delays rho K.params.committeeAhead) (readyFrom K rho g) rho.horizon := by
  classical
  intro t ht htb hne
  rcases le_or_gt T t with hTt | htT
  · exact h.sleepyCommittee t hTt htb hne
  set p := rho.point
  set C := committee L rho t
  set D := p.lookAhead (delays rho K.params.committeeAhead) t
  have hc0 := delays_nonneg rho K.params.catchUp
  have hW0 := delays_nonneg rho K.params.committeeAhead
  have ht' : max g 0 + delays rho K.params.catchUp + 1 ≤ t := ht
  have htL : t ≤ D := le_min (le_add_of_nonneg_right hW0) htb
  -- the ready members are the members not compromised by `D`
  have hR : (p.retain D).readyAt (delays rho K.params.catchUp) t ∩ C = C \ p.faultyAt D := by
    ext v
    simp only [EnvPoint.readyAt, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hv, -⟩, hvC⟩
      exact ⟨hvC, hv⟩
    · rintro ⟨hvC, hv⟩
      refine ⟨⟨hv, fun u hu hut => h.healthy.2 v u ?_ (hut.trans htT.le) fun hf =>
        hv (p.faultyAt_mono (hut.trans htL) hf)⟩, hvC⟩
      linarith only [ht', hu, le_max_right 0 (t - delays rho K.params.catchUp - 1)]
  -- the faulty members by `D` are fewer than half of the committee
  have hF : 2 * (p.faultyAt D ∩ C).card < C.card := by
    have h6 : delays rho K.params.committeeAhead ≤ delays rho 6 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hW) E.ΔAC_pos.le
    have hLM : D ≤ min (t + delays rho 6) rho.horizon :=
      min_le_min_right _ (by linarith only [h6])
    refine lt_of_le_of_lt ?_ (h.crossing t (by linarith only [ht', hc0]) (le_min htT.le htb) hne)
    exact Nat.mul_le_mul_left 2 (Finset.card_le_card
      (Finset.inter_subset_inter_right (p.faultyAt_mono hLM)))
  have hsplit := Finset.card_sdiff_add_card_inter C (p.faultyAt D)
  rw [Finset.inter_comm C (p.faultyAt D)] at hsplit
  change (if (0 : Time) ≤ 0 then _ else _)
  simp only [le_refl, ↓reduceIte]
  change K.params.θ * ((((p.retain D).readyAt (delays rho K.params.catchUp) t ∩ C).card +
    (p.faultyAt D ∩ C).card : Nat) : ℚ) <
      (((p.retain D).readyAt (delays rho K.params.catchUp) t ∩ C).card : ℚ)
  rw [hR]
  have hlt : ((p.faultyAt D ∩ C).card : ℚ) < ((C \ p.faultyAt D).card : ℚ) := by
    exact_mod_cast (by omega : (p.faultyAt D ∩ C).card < (C \ p.faultyAt D).card)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hθ (by positivity :
    (0 : ℚ) ≤ ((C \ p.faultyAt D).card : ℚ) + ((p.faultyAt D ∩ C).card : ℚ))]

/-- **Continuation from the healthy guarantees**: they cover the hand-overs at or after the horizon,
so only runs that hand over within their horizon, without a forgery or a collision, remain. -/
theorem Continues.of_healthy {L : Leaders F} {K : Advert} (healthy : HealthyCorrect L K)
    (safe : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {rho : Run F E},
      rho.ExecutionValid → ¬ rho.HashCollision → ∀ {g T : Time}, Handover L K rho g T →
      T ≤ rho.horizon → ∀ {cap : Capability}, cap ≠ .final → ∀ {out : O.Id},
      O.output cap = some out → ∀ {i : K.Idx}, healFrom K rho cap i g ≤ T →
      LedOn L K rho cap i (readyFrom K rho g) (healFrom K rho cap i g) →
        (reads rho).ReadySafe (delays rho K.params.catchUp) out (healFrom K rho cap i g))
    (live : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {rho : Run F E},
      rho.ExecutionValid → ¬ rho.HashCollision → ∀ {g T : Time}, Handover L K rho g T →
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
