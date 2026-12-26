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
* **How long luck has to hold.** Today a transaction gets in if the leaders are good until the run
  ends. Here they have to be good only until it is due. That is no more, since a run cut short when
  the transaction is due is a run too (`keeps_iff`). For this the share in the sleepy situation must
  not be negative.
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
  ⟨fun _ _ _ h => h.1, fun _ t h0 _ _ => ⟨Nat.findGreatest_le _,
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

theorem live_iff {c : Nat} {g : O.Id} {t₀ : Int} {D : Nat} {well : Int → Prop} :
    ((system F E c).shown rho).Live (rho.readIdx g) t₀ ((system F E c).delays rho (D + 1)) well ↔
      ∀ x t t', rho.point.SubmittedToSome x t → max t t₀ + E.ΔAC + delays rho D ≤ t' →
        t' ≤ rho.horizon → well t' → ∀ v, rho.point.Ready (c * E.ΔAC) v t' →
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

theorem safe_iff {c : Nat} {g : O.Id} {t₀ : Int} :
    ((system F E c).shown rho).Safe (rho.readIdx g) t₀ ↔
      (reads rho).ReadySafe (c * E.ΔAC) g t₀ ∧
        ((system F E c).shown rho).ProperAmong ((system F E c).shown rho).ready
          (rho.readIdx g) t₀ :=
  ⟨fun h => ⟨⟨fun u v i j hi hj hu hv => h.1 u v i j hi.1 hi.2 hj.1 hj.2 hu hv,
      fun v i j hi hij hj hu hv => h.2 v i j hi.1 hi.2 hij hj.1 hj.2 hu hv⟩, h.3⟩,
    fun ⟨h, h'⟩ => ⟨fun u v i j h1 h2 h3 h4 hu hv => h.1 u v i j ⟨h1, h2⟩ ⟨h3, h4⟩ hu hv,
      fun v i j h1 h2 hij h3 h4 hu hv => h.2 v i j ⟨h1, h2⟩ hij ⟨h3, h4⟩ hu hv, h'⟩⟩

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
    ((system F E n).shown rho).Kept (rho.readIdx f) (rho.readIdx g) T t₀ ↔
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
    {v : V} : (reads (rho.upTo b)).readAt g v b = (reads rho).readAt g v b :=
  (Consensus.cutShort F V E rho hr b h0 hh).2 g v b le_rfl

theorem endCut_upTo (hv : rho.ExecutionValid) :
    (reads (rho.upTo b)).endCut b = (reads rho).endCut b := by
  rw [upTo_eq]
  exact (rho.truncate_prefix hv b).1.endCut_eq le_rfl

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

theorem ledOn_upTo {c : Capability} {i : K.Idx} {a : Int} (hh : b ≤ rho.horizon)
    (h : LedOn L K rho c i a b) : LedOn L K (rho.upTo b) c i a b :=
  fun t h1 h2 _ =>
    let ⟨s, h3, h4, h5⟩ := h t h1 h2 (h2.trans hh)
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

end Cut

section Keeps

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {L : Leaders F} {K : Advert}
  {X : Situations F E} {sl : Run F E → Prop} {out : Run F E → Time → Time → Time → Prop}
  {he : Run F E → Time → Prop} {acc : Run F E → O.Id → Prop}
  {list : (protoOf F E).Object → List Tx}

/-- **The guarantees in given situations are today's**, once the situations are today's regimes and
what convicts is today's accountability. For a fixed and for a changing set.

Today an item is owed in a run that is lucky until its end. Here luck is needed only until the item
is due. Both say the same of all runs, since a run can be cut short when the item is due, and the
situations hold in the shorter run (`cs`, `ch`). -/
theorem keeps_iff
    (cs : ∀ (rho : Run F E) b, rho.ExecutionValid → 0 ≤ b → b ≤ rho.horizon → sl rho →
      sl (rho.upTo b))
    (ch : ∀ (rho : Run F E) b g, rho.ExecutionValid → 0 ≤ b → b ≤ rho.horizon → he rho g →
      he (rho.upTo b) g)
    (hs : ∀ s rho, X.sleepy s rho ↔ sl rho)
    (hh : ∀ s rho g, X.healthy s rho g ↔ he rho g)
    (ho : ∀ rho T b₀ b₁, X.outage rho T b₀ b₁ ↔ out rho T b₀ b₁)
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
    refine ⟨?_, or_iff_not_imp_right.2 fun hb => ?_, or_iff_not_imp_right.2 fun hb => ?_⟩
    · refine ⟨fun c₁ c₂ g₁ g₂ hc h₁ h₂ v i hi hv => ?_, fun g hg v i j hi hij hj hu hv => ?_,
        fun c g hg v i hi hv => ?_, (h.noneInvented rho hr).imp_left fun h c g hg => ?_,
        fun g hg => ?_, h.nobodyFramed rho hr⟩
      · exact h.fit.nested (svc c₁) (svc c₂) _ _ (by cases c₁ <;> cases c₂ <;> simp_all
          [svc, Capability.rank]) (read_svc h₁) (read_svc h₂) rho hr v i hi hv
      · exact (h.neverBack _ (read_svc hg) rho hr).grows v i j hi.1 hi.2 hij hj.1 hj.2 hu hv
      · exact h.fit.proper (svc c) _ (read_svc hg) rho hr v i hi hv
      · exact h (svc c) g (by rwa [cap_svc])
      · exact (hc rho g hr).1 fun u v i j hi hj hu hv =>
          (h.neverBack _ (read_svc hg) rho hr).accountable u v i j hi hj hu hv
    · refine ⟨fun c g hc hg hs' => ?_, fun c g hc hg i hs' hl => ?_, fun g hg T b₀ b₁ ho' => ?_⟩
      · exact (safe_iff.1 (((h.goesOn _ (svc_ne hc) _ (read_svc hg) rho hr).resolve_left hb).safe
          ((hs _ rho).2 hs'))).1
      · have := ((h.goesOn _ (svc_ne hc) _ (read_svc hg) rho hr).resolve_left hb).live i
          ((hs _ rho).2 hs')
        rw [cap_svc] at this
        exact fun x t t' hx ht hh => live_iff.1 this x t t' hx ht hh
          ((slots L K c).part hl le_rfl hh)
      · have := (h.lasts _ (read_svc (c := .stable) hg) rho hr).resolve_left hb T b₀ b₁
          ((ho rho T b₀ b₁).2 ho')
        erw [getD_read] at this
        exact kept_iff.1 this
    · refine ⟨fun c g hg i gst hh' hl => ?_, fun c g hc hg i gst hh' hl => ?_⟩
      · have := (h.liveAgain _ _ (read_svc hg) rho hr).resolve_left hb i gst ((hh _ rho gst).2 hh')
        rw [cap_svc] at this
        exact fun x t t' hx ht hh => live_iff.1 this x t t' hx ht hh
          ((slots L K c).part hl le_rfl hh)
      · have := (h.safeAgain _ (svc_ne hc) _ (read_svc hg) rho hr).resolve_left hb i gst
          ((hh _ rho gst).2 hh')
        rw [cap_svc] at this
        exact (safe_iff.1 (this hl)).1
  · intro h
    refine ⟨fun s hs' f hf rho hr => ?_, fun s hs' f hf rho hr => ?_, fun s f hf rho hr => ?_,
      fun f hf rho hr => ?_, fun f hf rho hr => ?_, ⟨fun c c' f g hc' hf hg rho hr v i hi hv => ?_,
      fun c f hf rho hr v i hi hv => ?_⟩, fun rho hr => (h rho hr).1.noneInvented.imp_left
        fun h s g hg => h (cap s) g hg, fun rho hr => (h rho hr).1.nonFraming⟩ <;>
      obtain ⟨g₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 hf
    · refine or_iff_not_imp_left.2 fun hb => ?_
      have h' := (h rho hr).2.1.resolve_right hb
      refine ⟨fun hx => safe_iff.2 ⟨h'.sleepySafe _ _ (ne_final hs') h₁ ((hs _ rho).1 hx),
        fun v i hi _ hv => (h rho hr).1.noRepeats _ _ h₁ v i hi hv.1⟩, fun i hx => live_iff.2
          fun x t t' hxt ht hh hl v hv => ?_⟩
      have hb' := not_or.1 hb
      have h0 := deadline_nonneg hxt ht
      have h'' := (h _ (upTo_structural hr h0 hh)).2.1.resolve_right (upTo_clean hr hb' h0 hh)
      exact read_upTo hr h0 hh ▸ h''.sleepyLive _ _ (ne_final hs') h₁ i
        (cs rho t' ⟨hr, hb'.1⟩ h0 hh ((hs _ rho).1 hx)) (ledOn_upTo hh hl) x t t' hxt ht le_rfl v hv
    · exact or_iff_not_imp_left.2 fun hb i gst hx hl => safe_iff.2
        ⟨((h rho hr).2.2.resolve_right hb).healedSafe _ _ (ne_final hs') h₁ i gst
          ((hh _ rho gst).1 hx) hl, fun v i hi _ hv => (h rho hr).1.noRepeats _ _ h₁ v i hi hv.1⟩
    · refine or_iff_not_imp_left.2 fun hb i gst hx => live_iff.2
        fun x t t' hxt ht hle hl v hv => ?_
      have hb' := not_or.1 hb
      have h0 := deadline_nonneg hxt ht
      have h'' := (h _ (upTo_structural hr h0 hle)).2.2.resolve_right (upTo_clean hr hb' h0 hle)
      exact read_upTo hr h0 hle ▸ h''.healthyLive _ _ h₁ i gst
        (ch rho t' gst ⟨hr, hb'.1⟩ h0 hle ((hh _ rho gst).1 hx)) (ledOn_upTo hle hl)
          x t t' hxt ht le_rfl v hv
    · refine or_iff_not_imp_left.2 fun hb T b₀ b₁ hx => ?_
      erw [getD_read]
      exact kept_iff.2 (((h rho hr).2.1.resolve_right hb).persists _ h₁ T b₀ b₁
        ((ho rho T b₀ b₁).1 hx))
    · refine ⟨fun v i j h1 h2 hij h3 h4 => (h rho hr).1.finalMonotone _ h₁ v i j ⟨h1, h2⟩ hij
        ⟨h3, h4⟩, fun u v i j hi hj hu hv => ?_,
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
      (fun _ _ _ hv _ hh h => healthy_upTo hv hh h) (fun _ _ => sleepy_iff)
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

section Generic

variable {Idx : Type} {V : Type} [Fintype V] [DecidableEq V] {D : Service → Draw F Idx}
  {p : Service → Pace Idx} {n : Numbers}

/-- **A run cut short is a run**, as today's `CutShort` says. Today's statement names the shorter
run (`Run.upTo`); the generic one says that there is one. So this is not an equivalence. -/
theorem cutShort_of (h : Consensus.CutShort) (E : Env V) (c : Nat) :
    (system F E c).CutShort := by
  intro rho hr b hb hl
  obtain ⟨h1, h2⟩ := h F V E rho hr b hb hl
  refine ⟨rho.upTo b, h1, fun t => Iff.rfl, fun s f hf v t ht => ?_⟩
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 hf
  exact h2 g v t ht

/-- **In the execution model a run cut short is a run**, for every protocol. -/
theorem cutShort (E : Env V) (c : Nat) : (system F E c).CutShort :=
  cutShort_of Consensus.cutShort E c

end Generic

end Consensus.Layers.Model
end
