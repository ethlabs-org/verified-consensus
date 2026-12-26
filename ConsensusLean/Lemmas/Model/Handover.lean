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

private theorem le_deadline {D : Time} (hD : 0 < D) (g a : Time) : a ≤ max a g + D - 1 := by
  have := le_max_left a g
  have : 1 ≤ D := hD
  linarith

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

/-- **A healthy run hands over at its horizon**, if readers are ready by then and few validators are
convicted: a bound `β ≤ 1 - θ` on the faults, with full participation, is the sleepy bound at the
horizon. -/
theorem Handover.of_healthy (h : Healthy K rho g) (hr : readyFrom K rho g ≤ rho.horizon)
    (hβ : K.params.β ≤ 1 - K.params.θ) (hβK : K.params.βK ≤ 1 - K.params.θ)
    (hK : K.params.βK ≤ 1 / 2) (hc : ConvictedBelow K.params.α rho) :
    Handover K rho g rho.horizon := by
  classical
  obtain ⟨hs, ⟨hf, haw⟩, hslow, hcom⟩ := h
  have hr' : max g 0 + delays rho K.params.catchUp + 1 ≤ rho.horizon := hr
  have hc0 := delays_nonneg rho K.params.catchUp
  have hg0 : max g 0 ≤ rho.horizon := by linarith only [hr', hc0]
  -- at the horizon the look-ahead ends, and every honest validator is ready
  have hD (W : Nat) : rho.point.lookAhead (delays rho W) rho.horizon = rho.horizon :=
    min_eq_right (le_add_of_nonneg_right (delays_nonneg rho W))
  have hready v (hv : v ∉ rho.point.faultyAt rho.horizon) :
      v ∈ (rho.point.retain rho.horizon).readyAt (delays rho K.params.catchUp) rho.horizon :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, fun u hu hut => haw v u
      (by linarith only [hr', hu, le_max_right 0 (rho.horizon - delays rho K.params.catchUp - 1)])
      hut fun hf' => hv (rho.point.faultyAt_mono hut hf')⟩
  refine ⟨hs, hslow, ⟨hf, haw⟩, hcom, fun t h1 h2 => ?_, fun t h1 h2 hne => ?_,
    fun t h1 h2 hne => ?_, hc⟩
  · obtain rfl : t = rho.horizon := le_antisymm h2 h1
    rw [hD]
    have hle : Fintype.card V ≤ ((rho.point.retain rho.horizon).readyAt
        (delays rho K.params.catchUp) rho.horizon).card +
          (rho.point.faultyAt rho.horizon).card := by
      rw [← Finset.card_univ]
      refine (Finset.card_le_card fun v _ => ?_).trans (Finset.card_union_le _ _)
      by_cases hv : v ∈ rho.point.faultyAt rho.horizon
      · exact Finset.mem_union_right _ hv
      · exact Finset.mem_union_left _ (hready v hv)
    have hge := EnvPoint.card_readyAt_retain_add_le (p := rho.point) (delays rho K.params.catchUp)
      rho.horizon rho.horizon
    have heq := le_antisymm hge hle
    unfold EnvPoint.ReadyAbove EnvPoint.faultCount
    change K.params.θ * (_ + ((rho.point.faultyAt rho.horizon).card : ℚ)) < _
    have heq' : ((((rho.point.retain rho.horizon).readyAt (delays rho K.params.catchUp)
        rho.horizon).card : ℚ)) + (rho.point.faultyAt rho.horizon).card = Fintype.card V := by
      exact_mod_cast heq
    have hf' : ((rho.point.faultyAt rho.horizon).card : ℚ) < K.params.β * Fintype.card V := hf
    rw [heq']
    nlinarith [mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℚ) (Fintype.card V))]
  · obtain rfl : t = rho.horizon := le_antisymm h2 h1
    set C := committee rho rho.horizon
    have hF := hcom rho.horizon hg0 le_rfl hne
    dsimp only
    rw [hD]
    have hR : (rho.point.retain rho.horizon).readyAt (delays rho K.params.catchUp) rho.horizon ∩ C =
        C \ rho.point.faultyAt rho.horizon := by
      ext v
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · obtain ⟨hv, hC⟩ := Finset.mem_inter.mp hv
        exact Finset.mem_sdiff.mpr ⟨hC, (Finset.mem_filter.mp hv).2.1⟩
      · obtain ⟨hC, hv⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_inter.mpr ⟨hready v hv, hC⟩
    simp only [le_refl, ↓reduceIte]
    change K.params.θ * (((_ + (rho.point.faultyAt rho.horizon ∩ C).card : Nat)) : ℚ) < _
    rw [hR]
    have hsplit := Finset.card_sdiff_add_card_inter C (rho.point.faultyAt rho.horizon)
    rw [Finset.inter_comm C] at hsplit
    have hsplit' : ((C \ rho.point.faultyAt rho.horizon).card : ℚ) +
        (rho.point.faultyAt rho.horizon ∩ C).card = C.card := by exact_mod_cast hsplit
    push_cast
    rw [hsplit']
    nlinarith [mul_le_mul_of_nonneg_right hβK (Nat.cast_nonneg (α := ℚ) C.card)]
  · have h2' : t ≤ rho.horizon := h2.trans (min_le_left _ _)
    have hF := hcom t h1 h2' hne
    have hle : ((rho.point.faultyAt (min (t + delays rho 6) rho.horizon) ∩ committee rho t).card :
        ℚ) ≤ (rho.point.faultyAt rho.horizon ∩ committee rho t).card := by
      exact_mod_cast Finset.card_le_card
        (Finset.inter_subset_inter_right (rho.point.faultyAt_mono (min_le_right _ _)))
    have : 2 * ((rho.point.faultyAt (min (t + delays rho 6) rho.horizon) ∩
        committee rho t).card : ℚ) < (committee rho t).card := by
      nlinarith [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℚ) (committee rho t).card)]
    exact_mod_cast this

/-- **The run up to the hand-over is healthy.** -/
theorem Handover.healthy_upTo (hv : rho.ExecutionValid)
    (h : Handover K rho g T) (hT : T ≤ rho.horizon) : Healthy K (rho.upTo T) g := by
  have he : rho.upTo T = rho.truncate T := (rho.truncate_eq T).symm
  have hag := (rho.truncate_prefix hv T).2.2.1
  rw [← he] at hag
  refine (healthy_iff (rho.upTo T) g).1 ?_
  have hs := (sysOf_delivers_iff (F := F) rho _ _).2 h.sync
  have hslow := (sysOf_arrives_iff (F := F) rho (sysOf_log_slow rho) _ _).2 h.slow
  have hc : (sysExternal O F V).selected E ((rho.upTo T).key, (rho.upTo T).sel) =
      committee rho := (selected_eq (rho.upTo T)).trans rfl
  refine ⟨?_, h.healthy, ?_, ?_⟩
  · exact CommLog.Delivers.prefix (hs.reindex (fun _ => le_rfl) (fun _ => rfl) hT) hag hT
      (le_deadline E.ΔAC_pos g)
  · unfold CommLog.SlowWithin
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
theorem Handover.sleepyOn_from_ready (h : Handover K rho g T) (hT : T ≤ rho.horizon)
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
