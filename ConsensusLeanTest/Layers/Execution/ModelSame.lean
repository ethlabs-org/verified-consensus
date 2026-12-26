module
public import ConsensusLeanTest.Layers.Execution.Model
public import ConsensusLean.Spec.Occurs
public import ConsensusLeanTest.Layers.Execution.ModelOccurs
import ConsensusLean.Lemmas.Model.Alone
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Model.Truncate
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Problem.Facts.Properties

@[expose] public section

/-! # Nothing is lost for today's model

`slots` states today's leaders and committees as a condition on the draw. With it the new
definition says the same as the certified one (`Spec/Correct`), for every protocol: `same`. No level
reads this file.

Three things differ in the words.
* **How long a situation, luck and cryptography have to hold.** Today a guarantee is about a whole
  run: it holds if the run was in the situation until its end, no signature was forged in it, and
  the leaders were good until its end. Here it holds until each time until which this was so, and an
  item needs good leaders only until it is due. That is no more, since a run cut short at any time
  is a run too (`keeps_iff`). For this the share in the sleepy situation must not be negative.
* **No repeats.** That no ledger lists a transaction twice is a guarantee of its own today, about
  all honest nodes in every run. Here it is `Fit.proper`, and only this gives today's guarantee.
  `Safe` and `NeverBack` ask for it once more, in their situations, and get it from today's
  guarantee.
* **Occurrences.** Today's do not say that the transaction is new, or that it was offered after the
  run had recovered, or that the run goes past a missed duty. So `Occurs` in `ModelOccurs`, which is
  today's (`occurs_same`), does not give those of `Generic/Correct`. -/

namespace Consensus.Layers.Model

open Consensus.Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O}

/-- The members of the watched committee at `t`. -/
def watched (L : Leaders F) {V : Type} [Fintype V] {E : Env V} (d : Drawn F E) (t : Time) :
    Finset V :=
  (L.committee (pubOf E) t).elim Finset.univ fun r => (d.sel r).map d.key.toEmbedding

/-- **Slots, leaders and committees, as a condition on the draw.** -/
def slots (L : Leaders F) (K : Advert) (c : Capability) : Draw F K.Idx where
  sleepy {_ _ _ E} d := d.point.CommitteeSleepyOn (watched L d) K.params.θ 0
    (K.params.catchUp * E.ΔAC) (K.params.committeeAhead * E.ΔAC) 0 d.point.horizon
  outage {_ _ _ E} d := ∀ δ, 0 ≤ δ → δ ≤ K.params.η * E.ΔAC →
    d.point.CommitteeSleepyOn (fun t => watched L d (max 0 (t - δ))) K.params.θ
      (K.params.η * E.ΔAC) (max (K.params.catchUp * E.ΔAC) (K.params.η * E.ΔAC - 1))
      (K.params.committeeAhead * E.ΔAC) 0 d.point.horizon
  healthy {_ _ _ _} g d :=
    d.point.CommitteeHealthyOn (watched L d) K.params.βK (max g 0) d.point.horizon
  lucky {_ _ _ E} i a b d := PatternRecurrence d.point d.key (fun s => d.sel (L.role (pubOf E) s))
    (L.grid (pubOf E)) (K.progress c i) (K.params.catchUp * E.ΔAC) a b
  part h ha hb t ht h1 h2 := h t ((max_le_max_right 0 ha).trans ht) (h1.trans hb) h2

/-- The pace of one ledger. -/
def pace (K : Advert) (c : Capability) : Pace K.Idx :=
  ⟨K.params.latency c, fun i _ => K.params.heal c i, K.params.catchUp⟩

variable (L : Leaders F) (K : Advert)

/-- The numbers, with their new names. -/
def numbers (K : Advert) (α : ℚ) : Numbers where
  sleepy := ⟨K.params.θ, K.params.catchUp, K.params.ahead⟩
  healthy := ⟨K.params.β, K.params.slowDelay⟩
  outage := ⟨K.params.lag, K.params.budget, K.params.η⟩
  recovery := K.params.recovery
  convicted := α

/-- The new definition, for every validator set and environment. -/
def AllCorrect (list : ∀ pub, (F pub).Object → List Tx) (α : ℚ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V),
    Correct F (fun s => slots L K (cap s)) (fun s => pace K (cap s)) (numbers K α) list E

section Proof

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {rho : Run F E}

omit [DecidableEq V] in
theorem cutTime_nonneg (h : rho.StructuralValid) (i : Nat) : 0 ≤ rho.cutTime i := by
  unfold Run.cutTime
  split
  · exact le_rfl
  · split
    · exact (h.in_horizon _ (List.mem_of_getElem? ‹_›)).1
    · exact le_rfl

omit [DecidableEq V] in
theorem cutTime_le (h : rho.StructuralValid) (i : Nat) : rho.cutTime i ≤ rho.horizon := by
  unfold Run.cutTime
  split
  · exact h.horizon_nonneg
  · split
    · exact (h.in_horizon _ (List.mem_of_getElem? ‹_›)).2
    · exact h.horizon_nonneg

/-- What users see fits together, in every run. -/
theorem sound (E : Env V) (c : Nat) (rho : Run F E) : ((system F E c).shown rho).Sound :=
  ⟨fun _ _ h => h.1, fun _ t h0 _ => ⟨Nat.findGreatest_le _,
    Nat.findGreatest_spec (P := fun i => rho.cutTime i ≤ t) (Nat.zero_le _) h0,
    fun _ hi ht => Nat.le_findGreatest hi ht⟩⟩

/-- `cap` the other way round. -/
def svc : Capability → Service
  | .final => .final
  | .stable => .stable
  | .available => .available

theorem cap_svc (c : Capability) : cap (svc c) = c := by cases c <;> rfl

theorem read_svc {c : Capability} {n : Nat} {g : O.Id} (h : O.output c = some g) :
    (system F E n).read (svc c) = some fun rho => rho.readIdx g := by
  simp [system, cap_svc, h]

/-- `cutAt` is today's cut. -/
theorem cutAt_eq (rho : Run F E) (t : Int) : cutAt rho t = rho.upTo t := rfl

theorem live_iff {c : Nat} {g : O.Id} {t₀ e : Int} {D : Nat} {well : Int → Prop} :
    ((system F E c).shown rho).Live (rho.readIdx g) t₀ e ((system F E c).delays rho (D + 1)) well ↔
      ∀ x t t', rho.point.SubmittedToSome x t → max t t₀ + E.ΔAC + delays rho D ≤ t' →
        t' ≤ e → well t' → ∀ v, rho.point.Ready (c * E.ΔAC) v t' →
          x ∈ (reads rho).readAt g v t' := by
  have e : ∀ t : Int, max t t₀ + (system F E c).delays rho (D + 1) =
      max t t₀ + E.ΔAC + delays rho D := fun t => by
    simp only [System.delays, delays, system, Nat.cast_add, Nat.cast_one,
      Int.add_mul, Int.one_mul]
    omega
  constructor
  · intro h x t t' hx ht hl hw v hv
    exact h x t t' hx ((e t).trans_le ht) hl hw v hv
  · intro h x t t' hx ht hl hw v hv
    exact h x t t' hx ((e t).symm.trans_le ht) hl hw v hv

/-- Safety until the end of a run is today's. -/
theorem safe_iff (hr : rho.StructuralValid) {c : Nat} {g : O.Id} {t₀ : Int} :
    ((system F E c).shown rho).Safe (rho.readIdx g) t₀ rho.horizon ↔
      (reads rho).ReadySafe (c * E.ΔAC) g t₀ ∧
        ((system F E c).shown rho).ProperAmong ((system F E c).shown rho).ready
          (rho.readIdx g) t₀ rho.horizon :=
  ⟨fun h => ⟨⟨fun u v i j hi hj hu hv => h.1 u v i j ⟨hi.1, hi.2, cutTime_le hr i⟩
      ⟨hj.1, hj.2, cutTime_le hr j⟩ hu hv, fun v i j hi hij hj hu hv => h.2 v i j
        ⟨hi.1, hi.2, cutTime_le hr i⟩ hij ⟨hj.1, hj.2, cutTime_le hr j⟩ hu hv⟩, h.3⟩,
    fun ⟨h, h'⟩ => ⟨fun u v i j hi hj hu hv => h.1 u v i j ⟨hi.1, hi.2.1⟩ ⟨hj.1, hj.2.1⟩ hu hv,
      fun v i j hi hij hj hu hv => h.2 v i j ⟨hi.1, hi.2.1⟩ hij ⟨hj.1, hj.2.1⟩ hu hv, h'⟩⟩

theorem convict_iff {α : ℚ} {u v : V} {i j : Nat} : Convict α rho u i v j ↔
    (Fintype.card V : ℚ) * α ≤
      (convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)).card ∨ rho.HashCollision := by
  refine or_congr_left ⟨fun ⟨A, hA, h⟩ => h.trans ?_, fun h => ⟨_, fun x hx => ?_, h⟩⟩
  · exact_mod_cast Finset.card_le_card fun x hx => by simpa [convicted] using hA x hx
  · simpa [convicted] using hx

variable {L : Leaders F} {K : Advert} {c : Capability} {α : ℚ}

omit [DecidableEq V] in
theorem watched_eq : watched L (drawn rho) = committee L rho := by
  funext t
  change (L.committee (pubOf E) t).elim Finset.univ (fun r => (rho.sel r).map rho.key.toEmbedding)
    = _
  unfold committee
  cases L.committee (pubOf E) t <;> rfl

theorem sleepy_iff : Sleepy (slots L K c) (numbers K α).sleepy rho ↔
    Consensus.Sleepy L K rho := by
  unfold Sleepy Consensus.Sleepy
  rw [← watched_eq]
  rfl

theorem healthy_iff {g : Int} : Healthy (slots L K c) (numbers K α).healthy rho g ↔
    Consensus.Healthy L K rho g := by
  unfold Healthy Consensus.Healthy
  rw [← watched_eq]
  rfl

theorem outage_iff {T b₀ b₁ : Int} : Outage (slots L K c) (numbers K α).sleepy
    (numbers K α).outage rho T b₀ b₁ ↔
      Consensus.Outage L K rho T b₀ b₁ := by
  unfold Outage Consensus.Outage
  rw [← watched_eq]
  rfl

theorem kept_iff {n : Nat} {f g : O.Id} {T t₀ : Int} :
    ((system F E n).shown rho).Kept (rho.readIdx f) (rho.readIdx g) T t₀ rho.horizon ↔
      (reads rho).ProtectedReadyFrom (n * E.ΔAC) f g T t₀ :=
  ⟨fun h v hv t h1 h2 w hw => h v hv t h1 h2 w hw, fun h v hv t h1 h2 w hw => h v hv t h1 h2 w hw⟩

theorem getD_read {n : Nat} {g : O.Id} : (((system F E n).read .available).map (· rho)).getD
    (rho.readIdx g) = rho.readIdx ((O.output .available).getD g) := by
  simp only [system, cap]
  cases O.output .available <;> rfl

/-- Luck is today's pattern of honest leaders. -/
theorem lucky_iff {n : Nat} {i : K.Idx} {a b : Int} :
    lucky (slots L K c) ((system F E n).draw rho) i a b ↔
      LedOn L K rho c i a b := Iff.rfl

end Proof

theorem ne_final {s : Service} (h : s ≠ .final) : cap s ≠ .final := by cases s <;> simp_all [cap]

theorem svc_ne {c : Capability} (h : c ≠ .final) : svc c ≠ .final := by cases c <;> simp_all [svc]

/-! ## A run cut short -/

section Cut

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {rho : Run F E} {b : Int}

private theorem upTo_eq (rho : Run F E) (b : Int) : rho.upTo b = rho.truncate b :=
  (rho.truncate_eq b).symm

/-- If cryptography holds in a run, it holds in the run cut short. -/
theorem upTo_clean (hr : rho.StructuralValid) (hb : ¬ rho.Forgery ∧ ¬ rho.HashCollision)
    (h0 : 0 ≤ b) (hh : b ≤ rho.horizon) :
    ¬ ((rho.upTo b).Forgery ∨ (rho.upTo b).HashCollision) := by
  rw [upTo_eq]
  exact fun h => h.elim (rho.truncate_valid ⟨hr, hb.1⟩ h0 hh).unforged
    fun h => hb.2 ((rho.truncate_prefix ⟨hr, hb.1⟩ b).2.2.2 h)

theorem read_upTo (hr : rho.StructuralValid) (h0 : 0 ≤ b) (hh : b ≤ rho.horizon) {g : O.Id}
    {v : V} {t : Int} (ht : t ≤ b) : (reads (rho.upTo b)).readAt g v t = (reads rho).readAt g v t :=
  (Consensus.cutShort F V E rho hr b h0 hh).2 g v t ht

/-- In the shorter run every node is in the same state, at the same times. -/
theorem before_upTo (hr : rho.StructuralValid) {i : Nat}
    (hi : i ≤ (rho.upTo b).events.length) : i ≤ rho.events.length ∧
      (rho.upTo b).cutTime i = rho.cutTime i ∧ (rho.upTo b).stateBefore i = rho.stateBefore i := by
  rw [upTo_eq] at hi ⊢
  obtain ⟨ys, hs, -⟩ := rho.truncate_split hr.sorted b
  refine ⟨hi.trans ?_, Run.truncate_cutTime hs hi, Run.truncate_stateBefore hs hi⟩
  rw [hs, List.length_append]; omega

/-- A moment up to time `b` is one of the shorter run. -/
theorem le_upTo (hr : rho.StructuralValid) {i : Nat} (hi : i ≤ rho.events.length)
    (hb : rho.cutTime i ≤ b) : i ≤ (rho.upTo b).events.length := by
  rw [upTo_eq]
  obtain ⟨ys, hs, hys⟩ := rho.truncate_split hr.sorted b
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    refine Run.truncate_index_lt hs hys (List.getElem?_eq_getElem hi) (le_of_eq_of_le ?_ hb)
    simp only [Run.cutTime, List.getElem?_eq_getElem (show i < rho.events.length from hi)]

/-- What is safe in the shorter run is safe in the longer one until then. -/
theorem safe_of_upTo (hr : rho.StructuralValid) {c : Nat} {g : O.Id} {t₀ : Int}
    (h : ((system F E c).shown (rho.upTo b)).Safe ((rho.upTo b).readIdx g) t₀ b) :
    ((system F E c).shown rho).Safe (rho.readIdx g) t₀ b := by
  have key {i : Nat} (hi : ((system F E c).shown rho).Within t₀ b i) :
      ((system F E c).shown (rho.upTo b)).Within t₀ b i ∧ ∀ v,
        (rho.upTo b).readIdx g v i = rho.readIdx g v i ∧
        (rho.point.Ready (c * E.ΔAC) v (rho.cutTime i) →
          rho.point.Ready (c * E.ΔAC) v ((rho.upTo b).cutTime i)) := by
    have hi' := le_upTo hr hi.1 hi.2.2
    obtain ⟨-, h2, h3⟩ := before_upTo hr hi'
    exact ⟨⟨hi', hi.2.1.trans h2.ge, h2.trans_le hi.2.2⟩, fun v =>
      ⟨by unfold Run.readIdx; rw [h3], fun h => h2.symm ▸ h⟩⟩
  refine ⟨fun u v i j hi hj hu hv => ?_, fun v i j hi hij hj hu hv => ?_, fun v i hi hv => ?_⟩
  · obtain ⟨wi, ri⟩ := key hi
    obtain ⟨wj, rj⟩ := key hj
    exact (ri u).1 ▸ (rj v).1 ▸ h.agree u v i j wi wj ((ri u).2 hu) ((rj v).2 hv)
  · obtain ⟨wi, ri⟩ := key hi
    obtain ⟨wj, rj⟩ := key hj
    exact (ri v).1 ▸ (rj v).1 ▸ h.grows v i j wi hij wj ((ri v).2 hu) ((rj v).2 hv)
  · obtain ⟨wi, ri⟩ := key hi
    exact (ri v).1 ▸ h.proper v i wi ((ri v).2 hv)

theorem upTo_upTo {a : Int} (h : b ≤ a) : (rho.upTo a).upTo b = rho.upTo b := by
  unfold Run.upTo
  simp only [List.filter_filter, Run.mk.injEq, true_and, and_true]
  exact List.filter_congr fun e _ => by
    by_cases he : e.time ≤ b
    · simp [he, he.trans h]
    · simp [he]

omit [DecidableEq V] in
theorem deadline_nonneg {x : Tx} {t t₀ t' : Int} {D : Nat} (hx : rho.point.SubmittedToSome x t)
    (ht : max t t₀ + E.ΔAC + delays rho D ≤ t') : 0 ≤ t' := by
  obtain ⟨_, τ, h0, h1, -⟩ := hx
  have h2 : (0 : Int) < E.ΔAC := E.ΔAC_pos
  have h3 : (0 : Int) ≤ delays rho D := mul_nonneg (Nat.cast_nonneg _) h2.le
  have h4 : (0 : Int) ≤ t := h0.trans h1
  have h5 := (le_max_left t t₀).trans ((le_add_of_nonneg_right h2.le).trans
    (le_add_of_nonneg_right h3))
  exact h4.trans (h5.trans ht)

private theorem le_deadline {D : Int} (hD : 0 < D) (g a : Int) : a ≤ max a g + D - 1 := by
  have := le_max_left a g
  omega

theorem delivers_upTo (hv : rho.ExecutionValid) (hh : b ≤ rho.horizon) {dl : Int → Int} {cut : Int}
    (hd : ∀ a, a ≤ dl a) (h : rho.log.Delivers rho.point dl cut) :
    (rho.upTo b).log.Delivers (rho.upTo b).point dl cut := by
  have hag := (rho.truncate_prefix hv b).2.2.1
  rw [← upTo_eq] at hag
  exact (sysOf_delivers_iff (F := F) (rho.upTo b) _ _).1
    (CommLog.Delivers.prefix ((sysOf_delivers_iff (F := F) rho _ _).2 h) hag hh hd)

/-- The network delivers in the shorter run as it does in the longer one. -/
theorem psync_upTo (hv : rho.ExecutionValid) (hh : b ≤ rho.horizon) {g : Int}
    (h : rho.log.PSync rho.point g) : (rho.upTo b).log.PSync (rho.upTo b).point g := by
  have hag := (rho.truncate_prefix hv b).2.2.1
  rw [← upTo_eq] at hag
  refine (sysOf_delivers_iff (F := F) (rho.upTo b) _ _).1 ?_
  exact CommLog.Delivers.prefix (((sysOf_delivers_iff (F := F) rho _ _).2 h).reindex
    (fun _ => le_rfl) (fun _ => rfl) hh) hag hh (le_deadline E.ΔAC_pos g)

theorem slow_upTo (hv : rho.ExecutionValid) (hh : b ≤ rho.horizon) {g D : Int} (hD : 0 < D)
    (h : rho.log.SlowWithin rho.point D g) :
    (rho.upTo b).log.SlowWithin (rho.upTo b).point D g := by
  have hag := (rho.truncate_prefix hv b).2.2.1
  rw [← upTo_eq] at hag
  refine (sysOf_arrives_iff (F := F) (rho.upTo b) (sysOf_log_slow (rho.upTo b)) _ _).1 ?_
  rw [hag.2.2]
  have h' := CommLog.Arrives.prefix
    ((sysOf_arrives_iff (F := F) rho (sysOf_log_slow rho) _ _).2 h) hag hh (le_deadline hD g)
  exact fun v m t a1 a2 a3 w a a4 a5 => h' v m t a1 a2 a3 w a a4 (a5.trans hh)

variable {L : Leaders F} {K : Advert}

/-- Who is faulty by the end of the shorter run is faulty by the end of the longer one. -/
theorem healthyOn_upTo {β : ℚ} {g : Int} (hh : b ≤ rho.horizon)
    (h : rho.point.HealthyOn β g rho.horizon) : (rho.upTo b).point.HealthyOn β g b :=
  ⟨lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card (rho.point.faultyAt_mono hh)) h.1,
    fun v t hg ht => h.2 v t hg (ht.trans hh)⟩

theorem ledOn_upTo {c : Capability} {i : K.Idx} {a e : Int} (hh : b ≤ rho.horizon)
    (h : LedOn L K rho c i a e) : LedOn L K (rho.upTo b) c i a e :=
  fun t h1 h2 h2' =>
    let ⟨s, h3, h4, h5⟩ := h t h1 h2 (h2'.trans hh)
    ⟨s, h3, h4, fun j hj => ⟨(h5 j hj).1, fun u hu => ⟨((h5 j hj).2 u hu).1, fun hf =>
      ((h5 j hj).2 u hu).2 (rho.point.faultyAt_mono (min_le_min_left _ hh) hf)⟩⟩⟩

/-- With fewer faults to count, more validators are ready, and fewer are ready or faulty. -/
theorem ready_upTo {W c t : Int} (hh : b ≤ rho.horizon) :
    let q := rho.point.retain (rho.point.lookAhead W t)
    let q' := (rho.upTo b).point.retain ((rho.upTo b).point.lookAhead W t)
    q.readyAt c t ⊆ q'.readyAt c t ∧
      q'.readyAt c t ∪ q'.faultyAt t ⊆ q.readyAt c t ∪ q.faultyAt t := by
  classical
  intro q q'
  have hf : q'.faultyAt t ⊆ q.faultyAt t :=
    rho.point.faultyAt_mono (min_le_min_left (t + W) hh)
  have mem {p : EnvPoint V} {v : V} : v ∈ p.readyAt c t ↔ p.Ready c v t := by
    simp [EnvPoint.readyAt]
  refine ⟨fun v hv => mem.2 ⟨fun h => (mem.1 hv).1 (hf h), (mem.1 hv).2⟩, fun v hv => ?_⟩
  by_cases h : v ∈ q.faultyAt t
  · exact Finset.mem_union_right _ h
  · refine Finset.mem_union_left _ (mem.2 ⟨h, ?_⟩)
    exact (mem.1 ((Finset.mem_union.1 hv).resolve_right fun h' => h (hf h'))).2

/-- A sleepy run stays sleepy if it is cut short. This needs a share that is not negative. -/
theorem sleepy_upTo (hθ : 0 ≤ K.params.θ) (hv : rho.ExecutionValid) (hh : b ≤ rho.horizon)
    (h : Consensus.Sleepy L K rho) : Consensus.Sleepy L K (rho.upTo b) := by
  classical
  have dis {p : EnvPoint V} {c t : Int} : Disjoint (p.readyAt c t) (p.faultyAt t) := by
    refine Finset.disjoint_left.2 fun v h1 h2 => ?_
    simp only [EnvPoint.readyAt, Finset.mem_filter] at h1
    exact h1.2.1 h2
  refine ⟨psync_upTo hv hh h.1, fun t h1 h2 => ?_, fun t h1 h2 hne => ?_⟩
  · obtain ⟨hr, hu⟩ := ready_upTo (rho := rho) (W := delays rho K.params.ahead)
      (c := delays rho K.params.catchUp) (t := t) hh
    have h3 := h.2.1 t h1 (h2.trans hh)
    have h4 := Finset.card_le_card hu
    rw [Finset.card_union_of_disjoint dis, Finset.card_union_of_disjoint dis] at h4
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast h4) hθ)
      (lt_of_lt_of_le h3 ?_)
    exact_mod_cast Finset.card_le_card hr
  · obtain ⟨hr, hu⟩ := ready_upTo (rho := rho) (W := delays rho K.params.committeeAhead)
      (c := delays rho K.params.catchUp) (t := t) hh
    have h3 := h.2.2 t h1 (h2.trans hh) hne
    rw [ite_eq_left le_rfl] at h3 ⊢
    have h4 := Finset.card_le_card (Finset.inter_subset_inter_right (u := committee L rho t) hu)
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint (dis.mono Finset.inter_subset_left Finset.inter_subset_left),
      Finset.card_union_of_disjoint (dis.mono Finset.inter_subset_left Finset.inter_subset_left)]
      at h4
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast h4) hθ)
      (lt_of_lt_of_le h3 ?_)
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hr)

theorem committeeHealthy_upTo {g : Int} (hh : b ≤ rho.horizon)
    (h : rho.point.CommitteeHealthyOn (committee L rho) K.params.βK g rho.horizon) :
    (rho.upTo b).point.CommitteeHealthyOn (committee L (rho.upTo b)) K.params.βK g b := by
  intro t h1 h2 hne
  refine lt_of_le_of_lt ?_ (h t h1 (h2.trans hh) hne)
  exact_mod_cast Finset.card_le_card
    (Finset.inter_subset_inter_right (rho.point.faultyAt_mono hh))

theorem healthy_upTo {g : Int} (hv : rho.ExecutionValid) (hh : b ≤ rho.horizon)
    (h : Consensus.Healthy L K rho g) : Consensus.Healthy L K (rho.upTo b) g := by
  classical
  refine ⟨psync_upTo hv hh h.1, healthyOn_upTo hh h.2.1, slow_upTo hv hh
    (mul_pos (by exact_mod_cast K.params.slowDelay.pos) E.ΔAC_pos) h.2.2.1,
    committeeHealthy_upTo hh h.2.2.2⟩

theorem outage_order {T b₀ b₁ : Int} (h : Consensus.Outage L K rho T b₀ b₁) : T ≤ b₁ := by
  have h1 : (0 : Int) ≤ (K.params.lag : Int) * E.ΔAC :=
    mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le
  exact (le_add_of_nonneg_right h1).trans (h.1.2.1.trans h.1.2.2.1)

/-- An outage in a run is one in the run cut at its end. -/
theorem outage_end {T b₀ b₁ : Int} (hv : rho.ExecutionValid)
    (h : Consensus.Outage L K rho T b₀ b₁) :
    Consensus.Outage L K (rho.upTo rho.horizon) T b₀ b₁ :=
  ⟨h.1, ⟨delivers_upTo hv le_rfl (fun a => by
    have : (0 : Int) < E.ΔAC := E.ΔAC_pos
    change a ≤ a + E.ΔAC - 1
    omega)
    h.2.1.1, psync_upTo hv le_rfl h.2.1.2⟩, h.2.2⟩

end Cut

section Keeps

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {L : Leaders F} {K : Advert}
  {X : Situations F E} {sl : Run F E → Prop} {out : Run F E → Time → Time → Time → Prop}
  {he : Run F E → Time → Prop} {acc : Run F E → O.Id → Prop}
  {list : (protoOf F E).Object → List Tx}

/-- **The guarantees in given situations are today's**, once the situations are today's regimes and
what convicts is today's accountability. For a fixed and for a changing set.

Today a guarantee is about a whole run. Here it holds until each time until which the situation
held. Both say the same of all runs, since a run can be cut short at any time, and its end is one of
these times. The situation still holds in a run cut short when an item is due (`cs`, `ch`), and an
outage in the run cut at its end (`co`). -/
theorem keeps_iff
    (cs : ∀ (rho : Run F E) b, rho.ExecutionValid → 0 ≤ b → b ≤ rho.horizon → sl rho →
      sl (rho.upTo b))
    (ch : ∀ (rho : Run F E) b g, rho.ExecutionValid → 0 ≤ b → b ≤ rho.horizon → he rho g →
      he (rho.upTo b) g)
    (co : ∀ (rho : Run F E) T b₀ b₁, rho.ExecutionValid → out rho T b₀ b₁ →
      T ≤ b₁ ∧ out (rho.upTo rho.horizon) T b₀ b₁)
    (hs : ∀ s rho, X.sleepy s rho ↔ sl rho)
    (hh : ∀ s rho g, X.healthy s g rho ↔ he rho g)
    (ho : ∀ rho T b₀ b₁, X.outage T b₀ b₁ rho ↔ out rho T b₀ b₁)
    (hc : ∀ (rho : Run F E) g, rho.StructuralValid →
      ((∀ u v i j, i ≤ rho.events.length → j ≤ rho.events.length →
        rho.point.HonestAt u (rho.cutTime i) → rho.point.HonestAt v (rho.cutTime j) →
        Compatible (rho.readIdx g u i) (rho.readIdx g v j) ∨ X.convict rho u i v j) ↔
      (acc rho g ∨ rho.HashCollision))) :
    Keeps X (fun s => slots L K (cap s)) (fun s => pace K (cap s)) K.params.catchUp
      K.params.recovery list ↔
    ∀ rho : Run F E, rho.StructuralValid → AlwaysRun rho list (acc rho) ∧
      (SleepyRun L K rho (sl rho) (out rho) ∨ rho.Forgery ∨ rho.HashCollision) ∧
      (HealthyRun L K rho (he rho) ∨ rho.Forgery ∨ rho.HashCollision) := by
  constructor
  · intro h rho hr
    have grow {t : Int} (i : Nat) (hi : i ≤ rho.events.length ∧ t ≤ rho.cutTime i) :
        ((system F E K.params.catchUp).shown rho).Within t rho.horizon i :=
      ⟨hi.1, hi.2, cutTime_le hr i⟩
    have whole {P : Run F E → Prop} (hb : ¬ (rho.Forgery ∨ rho.HashCollision))
        (hP : P (rho.upTo rho.horizon)) :
        (system F E K.params.catchUp).Until (Upto P) rho rho.horizon :=
      ⟨⟨hr.horizon_nonneg, le_rfl, hP⟩, upTo_clean hr (not_or.1 hb) hr.horizon_nonneg le_rfl⟩
    refine ⟨?_, or_iff_not_imp_right.2 fun hb => ?_, or_iff_not_imp_right.2 fun hb => ?_⟩
    · refine ⟨fun c₁ c₂ g₁ g₂ hc h₁ h₂ v i hi hv => ?_, fun g hg v i j hi hij hj hu hv => ?_,
        fun c g hg v i hi hv => ?_, (h.noneInvented rho hr).imp_left fun h c g hg => ?_,
        fun g hg => ?_, h.nobodyFramed rho hr⟩
      · exact h.fit.nested (svc c₁) (svc c₂) _ _ (by cases c₁ <;> cases c₂ <;> simp_all
          [svc, Capability.rank]) (read_svc h₁) (read_svc h₂) rho hr v i hi hv
      · exact (h.neverBack _ (read_svc hg) rho hr).grows rho.horizon v i j (grow i hi) hij
          (grow j hj) hu hv
      · exact h.fit.proper (svc c) _ (read_svc hg) rho hr v i hi hv
      · exact h (svc c) g (by rwa [cap_svc])
      · exact (hc rho g hr).1 fun u v i j hi hj hu hv =>
          (h.neverBack _ (read_svc hg) rho hr).accountable u v i j hi hj hu hv
    · have hv : rho.ExecutionValid := ⟨hr, (not_or.1 hb).1⟩
      refine ⟨fun c g hc hg hs' => ?_, fun c g hc hg i hs' hl => ?_, fun g hg T b₀ b₁ ho' => ?_⟩
      · exact ((safe_iff hr).1 (h.goesOn _ (svc_ne hc) _ (read_svc hg) rho hr rho.horizon (whole hb
          ((hs _ _).2 (cs rho _ hv hr.horizon_nonneg le_rfl hs')))).1).1
      · have := (h.goesOn _ (svc_ne hc) _ (read_svc hg) rho hr rho.horizon (whole hb
          ((hs _ _).2 (cs rho _ hv hr.horizon_nonneg le_rfl hs')))).2 i
        rw [cap_svc] at this
        exact fun x t t' hx ht hh => live_iff.1 this x t t' hx ht hh
          ((slots L K c).part hl le_rfl hh)
      · have := h.lasts _ (read_svc (c := .stable) hg) rho hr T b₀ b₁ rho.horizon (whole hb
          ((ho _ T b₀ b₁).2 (co rho T b₀ b₁ hv ho').2))
        erw [getD_read] at this
        exact kept_iff.1 this
    · have hv : rho.ExecutionValid := ⟨hr, (not_or.1 hb).1⟩
      refine ⟨fun c g hg i gst hh' hl => ?_, fun c g hc hg i gst hh' hl => ?_⟩
      · have := h.liveAgain _ _ (read_svc hg) rho hr i gst rho.horizon (whole hb
          ((hh _ _ gst).2 (ch rho _ gst hv hr.horizon_nonneg le_rfl hh')))
        rw [cap_svc] at this
        exact fun x t t' hx ht hh => live_iff.1 this x t t' hx ht hh
          ((slots L K c).part hl le_rfl hh)
      · have := h.safeAgain _ (svc_ne hc) _ (read_svc hg) rho hr i gst rho.horizon (whole hb
          ((hh _ _ gst).2 (ch rho _ gst hv hr.horizon_nonneg le_rfl hh')))
        rw [cap_svc] at this
        exact ((safe_iff hr).1 (this hl)).1
  · intro h
    refine ⟨fun s hs' f hf (rho : Run F E) hr => ?_, fun s hs' f hf (rho : Run F E) hr => ?_,
      fun s f hf (rho : Run F E) hr => ?_, fun f hf (rho : Run F E) hr => ?_,
      fun f hf rho hr => ?_, ⟨fun c c' f g hc' hf hg rho hr v i hi hv => ?_,
      fun c f hf rho hr v i hi hv => ?_⟩, fun rho hr => (h rho hr).1.noneInvented.imp_left
        fun h s g hg => h (cap s) g hg, fun rho hr => (h rho hr).1.nonFraming⟩ <;>
      obtain ⟨g₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 hf
    · rintro t ⟨⟨h0, ht, hx⟩, hb⟩
      have hr' := upTo_structural hr h0 ht
      have hv' : (rho.upTo t).ExecutionValid := ⟨hr', (not_or.1 hb).1⟩
      have h' := (h _ hr').2.1.resolve_right hb
      refine ⟨safe_of_upTo hr ((safe_iff hr').2 ⟨h'.sleepySafe _ _ (ne_final hs') h₁
        ((hs _ _).1 hx), fun v i hi hv => (h _ hr').1.noRepeats _ _ h₁ v i hi.1 hv.1⟩),
        fun i => live_iff.2 fun x a t' hxt ha hh hl v hv => ?_⟩
      have h0' := deadline_nonneg hxt ha
      have hle := hh.trans ht
      have hb' := upTo_clean hr' (not_or.1 hb) h0' hh
      rw [upTo_upTo hh] at hb'
      have h'' := (h _ (upTo_structural hr h0' hle)).2.1.resolve_right hb'
      exact read_upTo hr h0' hle le_rfl ▸ h''.sleepyLive _ _ (ne_final hs') h₁ i
        (upTo_upTo (rho := rho) hh ▸ cs _ t' hv' h0' hh ((hs _ _).1 hx)) (ledOn_upTo hle hl)
          x a t' hxt ha le_rfl v hv
    · rintro i gst t ⟨⟨h0, ht, hx⟩, hb⟩ hl
      have hr' := upTo_structural hr h0 ht
      exact safe_of_upTo hr ((safe_iff hr').2 ⟨((h _ hr').2.2.resolve_right hb).healedSafe _ _
        (ne_final hs') h₁ i gst ((hh _ _ gst).1 hx) (ledOn_upTo ht hl),
          fun v i hi hv => (h _ hr').1.noRepeats _ _ h₁ v i hi.1 hv.1⟩)
    · rintro i gst t ⟨⟨h0, ht, hx⟩, hb⟩
      refine live_iff.2 fun x a t' hxt ha hh' hl v hv => ?_
      have hr' := upTo_structural hr h0 ht
      have hv' : (rho.upTo t).ExecutionValid := ⟨hr', (not_or.1 hb).1⟩
      have h0' := deadline_nonneg hxt ha
      have hle := hh'.trans ht
      have hb' := upTo_clean hr' (not_or.1 hb) h0' hh'
      rw [upTo_upTo hh'] at hb'
      have h'' := (h _ (upTo_structural hr h0' hle)).2.2.resolve_right hb'
      exact read_upTo hr h0' hle le_rfl ▸ h''.healthyLive _ _ h₁ i gst
        (upTo_upTo (rho := rho) hh' ▸ ch _ t' gst hv' h0' hh' ((hh _ _ gst).1 hx))
          (ledOn_upTo hle hl) x a t' hxt ha le_rfl v hv
    · rintro T b₀ b₁ t ⟨⟨h0, ht, hx⟩, hb⟩
      erw [getD_read]
      intro v hv t' h1 h2 u hu
      have hr' := upTo_structural hr h0 ht
      have hx := (ho _ T b₀ b₁).1 hx
      have hT := (co _ T b₀ b₁ ⟨hr', (not_or.1 hb).1⟩ hx).1
      have hrec : b₁ ≤ b₁ + (system F E K.params.catchUp).delays rho K.params.recovery :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le)
      have := ((h _ hr').2.1.resolve_right hb).persists _ h₁ T b₀ b₁ hx v hv t' h1 h2 u hu
      rw [read_upTo hr h0 ht (hT.trans (hrec.trans (h1.trans h2))), read_upTo hr h0 ht h2] at this
      exact this
    · refine ⟨fun t v i j hi hij hj => (h rho hr).1.finalMonotone _ h₁ v i j ⟨hi.1, hi.2.1⟩ hij
        ⟨hj.1, hj.2.1⟩, fun u v i j hi hj hu hv => ?_,
        fun v i hi hv => Or.inl ((h rho hr).1.noRepeats _ _ h₁ v i hi hv)⟩
      exact (hc rho g₁ hr).2 ((h rho hr).1.finalAccountable _ h₁) u v i j hi hj hu hv
    · obtain ⟨g₂, h₂, rfl⟩ := Option.map_eq_some_iff.1 hg
      exact (h rho hr).1.nested (cap c) (cap c') g₁ g₂ (by cases c <;> cases c' <;> simp_all
        [cap, Capability.rank]) h₁ h₂ v i hi hv
    · exact (h rho hr).1.noRepeats (cap c) g₁ h₁ v i hi hv

/-- What convicts for a fixed set is today's accountability. -/
theorem convict_fixed {α : ℚ} (rho : Run F E) (g : O.Id) (hr : rho.StructuralValid) :
    (∀ u v i j, i ≤ rho.events.length → j ≤ rho.events.length →
      rho.point.HonestAt u (rho.cutTime i) → rho.point.HonestAt v (rho.cutTime j) →
      Compatible (rho.readIdx g u i) (rho.readIdx g v j) ∨ Convict α rho u i v j) ↔
    (Accountable α rho g ∨ rho.HashCollision) := by
  constructor
  · intro h
    by_cases hc : rho.HashCollision
    · exact Or.inr hc
    · exact Or.inl fun u v i j hi hj hu hv => (h u v i j hi.1 hj.1 hu hv).imp_right fun h =>
        (convict_iff.1 h).resolve_right hc
  · rintro (h | h) u v i j hi hj hu hv
    · exact (h u v i j ⟨hi, cutTime_nonneg hr i⟩ ⟨hj, cutTime_nonneg hr j⟩ hu hv).imp_right
        fun h => convict_iff.2 (Or.inl h)
    · exact Or.inr (Or.inr h)

end Keeps

/-- **The new definition says exactly what the certified one says**, if the share of the sleepy
situation is not negative. A negative one would mean nothing. -/
theorem same (hθ : 0 ≤ K.params.θ) (list : ∀ pub, (F pub).Object → List Tx) (α : ℚ) :
    AllCorrect L K list α ↔
    AlwaysCorrect F list α ∧ SleepyCorrect L K ∧ HealthyCorrect L K := by
  have key : ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V),
      Correct F (fun s => slots L K (cap s)) (fun s => pace K (cap s)) (numbers K α) list E ↔
      ∀ rho : Run F E, rho.StructuralValid → AlwaysRun rho (list _) (Accountable α rho) ∧
        (SleepyRun L K rho (Consensus.Sleepy L K rho) (Consensus.Outage L K rho) ∨ rho.Forgery ∨
          rho.HashCollision) ∧
        (HealthyRun L K rho (Consensus.Healthy L K rho) ∨ rho.Forgery ∨ rho.HashCollision) :=
    fun V _ _ E => keeps_iff (fun _ _ hv _ hh h => sleepy_upTo hθ hv hh h)
      (fun _ _ _ hv _ hh h => healthy_upTo hv hh h)
      (fun _ _ _ _ hv h => ⟨outage_order h, outage_end hv h⟩) (fun _ _ => sleepy_iff)
      (fun _ _ _ => healthy_iff)
      (fun _ _ _ _ => outage_iff) convict_fixed
  exact ⟨fun h => ⟨fun V _ _ E rho hr => ((key V E).1 (h V E) rho hr).1,
      fun V _ _ E rho hr => ((key V E).1 (h V E) rho hr).2.1,
      fun V _ _ E rho hr => ((key V E).1 (h V E) rho hr).2.2⟩,
    fun ⟨hA, hS, hH⟩ V _ _ E => (key V E).2 fun rho hr =>
      ⟨hA V E rho hr, hS V E rho hr, hH V E rho hr⟩⟩

/-! ## The situations occur, as today -/

theorem forall_cap {P : Capability → Prop} : (∀ s : Service, P (cap s)) ↔ ∀ c, P c :=
  ⟨fun h c => cap_svc c ▸ h (svc c), fun h s => h (cap s)⟩

/-- **The situations occur exactly as the certified statement says.** -/
theorem occurs_same (V : Type) [Fintype V] [DecidableEq V] (α : ℚ) :
    Occurs F (fun s => slots L K (cap s)) (fun s => pace K (cap s)) (numbers K α) V ↔
      Consensus.Occurs L K (regimes L K) V := by
  constructor
  · intro h
    refine ⟨forall_cap.1 fun s i Δ hΔ => ?_, forall_cap.1 fun s i Δ hΔ => ?_,
      forall_cap.1 fun s hs ho k hk hθ => ?_, forall_cap.1 fun s i Δ g hΔ hg => ?_,
      forall_cap.1 fun s i Δ g hΔ hg => ?_, fun Δ k hΔ => ?_, fun Δ k hΔ => ?_⟩
    · obtain ⟨E, rho, hc, hst, hs, hl, hx⟩ := h.sleepy s i Δ hΔ
      exact ⟨E, rho, hc, hst, ⟨sleepy_iff.1 hs, hl⟩, hx⟩
    · obtain ⟨E, rho, hc, hs, hl, hx⟩ := h.sleepyGrowth s i Δ hΔ
      exact ⟨E, rho, hc, ⟨sleepy_iff.1 hs, hl⟩, hx⟩
    · obtain ⟨i, hi⟩ := h.fewAwake s (fun e => hs (e ▸ rfl)) ho k hk hθ
      refine ⟨i, fun Δ hΔ => ?_⟩
      obtain ⟨E, rho, hc, hst, hs, hl, hx⟩ := hi Δ hΔ
      exact ⟨E, rho, hc, hst, ⟨sleepy_iff.1 hs, hl⟩, hx⟩
    · obtain ⟨E, rho, hc, hst, he, hh, hl, hx⟩ := h.healthy s i Δ g hΔ hg
      exact ⟨E, rho, hc, hst, ⟨he, healthy_iff.1 hh, hl⟩, hx⟩
    · obtain ⟨E, rho, hc, he, hh, hl, hx⟩ := h.healthyGrowth s i Δ g hΔ hg
      exact ⟨E, rho, hc, ⟨he, healthy_iff.1 hh, hl⟩, hx⟩
    · obtain ⟨E, rho, T, b₀, b₁, hc, hst, ho, hx⟩ := h.outage Δ k hΔ
      exact ⟨E, rho, T, b₀, b₁, hc, hst, outage_iff.1 ho, hx⟩
    · obtain ⟨E, rho, T, b₀, b₁, u, κ, hc, ho, hx⟩ := h.outageGrowth Δ k hΔ
      exact ⟨E, rho, T, b₀, b₁, u, κ, hc, outage_iff.1 ho, hx⟩
  · intro h
    refine ⟨fun s i Δ hΔ => ?_, fun s i Δ hΔ => ?_, fun s hs ho k hk hθ => ?_,
      fun s i Δ g hΔ hg => ?_, fun s i Δ g hΔ hg => ?_, fun Δ k hΔ => ?_, fun Δ k hΔ => ?_⟩
    · obtain ⟨E, rho, hc, hst, ⟨hs, hl⟩, hx⟩ := h.sleepy (cap s) i Δ hΔ
      exact ⟨E, rho, hc, hst, sleepy_iff.2 hs, hl, hx⟩
    · obtain ⟨E, rho, hc, ⟨hs, hl⟩, hx⟩ := h.sleepyGrowth (cap s) i Δ hΔ
      exact ⟨E, rho, hc, sleepy_iff.2 hs, hl, hx⟩
    · obtain ⟨i, hi⟩ := h.fewAwake (cap s) (ne_final hs) ho k hk hθ
      refine ⟨i, fun Δ hΔ => ?_⟩
      obtain ⟨E, rho, hc, hst, ⟨hs, hl⟩, hx⟩ := hi Δ hΔ
      exact ⟨E, rho, hc, hst, sleepy_iff.2 hs, hl, hx⟩
    · obtain ⟨E, rho, hc, hst, ⟨he, hh, hl⟩, hx⟩ := h.healthy (cap s) i Δ g hΔ hg
      exact ⟨E, rho, hc, hst, he, healthy_iff.2 hh, hl, hx⟩
    · obtain ⟨E, rho, hc, ⟨he, hh, hl⟩, hx⟩ := h.healthyGrowth (cap s) i Δ g hΔ hg
      exact ⟨E, rho, hc, he, healthy_iff.2 hh, hl, hx⟩
    · obtain ⟨E, rho, T, b₀, b₁, hc, hst, ho, hx⟩ := h.outage Δ k hΔ
      exact ⟨E, rho, T, b₀, b₁, hc, hst, outage_iff.2 ho, hx⟩
    · obtain ⟨E, rho, T, b₀, b₁, u, κ, hc, ho, hx⟩ := h.outageGrowth Δ k hΔ
      exact ⟨E, rho, T, b₀, b₁, u, κ, hc, outage_iff.2 ho, hx⟩

end Consensus.Layers.Model
end
