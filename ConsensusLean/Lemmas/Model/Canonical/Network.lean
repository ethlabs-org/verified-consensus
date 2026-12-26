module
public import ConsensusLean.Lemmas.Model.Canonical.Schedule
public import ConsensusLean.Lemmas.Model.Canonical.Unforgeable

public section

/-! The canonical network is causal, eager from its GST `g` and quiet before
it. Prefix invariance identifies
the release that supplied each delivery; event uniqueness identifies every
release in the prefix through the delivery start time. -/
namespace Consensus.Model

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    {E : Env V}
namespace Run
variable (rho : Run F E)

private theorem stages_prefix (g : Time) {m n : Nat} (hmn : m ≤ n) :
    ∃ tail, rho.stages g n = rho.stages g m ++ tail := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact ⟨[], (List.append_nil _).symm⟩
  | succ n ih =>
    by_cases hm : m ≤ n
    · obtain ⟨tail, ht⟩ := ih hm
      refine ⟨tail ++ rho.layer g (rho.stages g n) (n : Time), ?_⟩
      rw [stages_succ, ht, List.append_assoc]
    · have : m = n + 1 := by omega
      subst m
      exact ⟨[], (List.append_nil _).symm⟩

private theorem front_prefix (g : Time) {k n : Nat} (hk : k < n) :
    ∃ tail, rho.stages g n = rho.front (rho.stages g k) (k : Time) ++ tail := by
  obtain ⟨tail, ht⟩ := rho.stages_prefix g (show k + 1 ≤ n by omega)
  refine ⟨rho.deliveryEvents g (rho.front (rho.stages g k) (k : Time)) (k : Time) ++ tail, ?_⟩
  rw [ht, stages_succ, layer_eq, front_eq]
  simp only [List.append_assoc]

theorem canonical_causal (g : Time) : (rho.withEvents (rho.canonicalEvents g)).Causal := by
  rw [causal_iff]
  intro i w o t hi
  rw [canonicalEvents_events] at hi
  have hm := List.mem_of_getElem? hi
  rw [canonicalEvents_eq] at hm
  obtain ⟨k, hk, he⟩ := (rho.mem_stages g _ _).mp hm
  have htk : t = (k : Time) := rho.layer_time g _ _ he
  subst t
  have hp : o ∈ rho.pool (rho.front (rho.stages g k) (k : Time)) := by
    simp only [layer_eq, List.mem_append, mem_wakeEvents, mem_tickEvents,
      mem_deliveryEvents] at he
    rcases he with (⟨v, _, _, _, h⟩ | ⟨v, _, _, h⟩) | ⟨_, v, _, _, p, hp, h⟩
    · cases h
    · cases h
    · cases h; exact hp
  obtain ⟨tail, htail⟩ := rho.front_prefix g hk
  obtain ⟨v, t', j, hj, ho⟩ := (rho.mem_pool _ _).mp hp
  obtain ⟨e, hje, _, _⟩ := hj.exists_event
  have hfr := rho.withEvents_events (rho.front_accepted (rho.stages_accepted g k) (k : Time))
  rw [hfr] at hje
  have hjl : j < (rho.front (rho.stages g k) (k : Time)).length :=
    (List.getElem?_eq_some_iff.mp hje).1
  have hni : ¬ Event.deliver w o (k : Time) ∈ rho.front (rho.stages g k) (k : Time) := by
    intro h
    simp only [front_eq, List.mem_append] at h
    rcases h with (h | h) | h
    · have hb := (rho.stages_time g k h).2
      exact lt_irrefl _ hb
    · simp at h
    · simp at h
  have hile : (rho.front (rho.stages g k) (k : Time)).length ≤ i := by
    by_contra h
    have hil : i < (rho.front (rho.stages g k) (k : Time)).length := by omega
    apply hni
    apply List.mem_of_getElem?
    rw [show (rho.front (rho.stages g k) (k : Time))[i]? =
      (rho.canonicalEvents g)[i]? by rw [(rho.canonicalEvents_eq g).trans htail,
        List.getElem?_append_left hil]]
    exact hi
  refine ⟨j, v, t', lt_of_lt_of_le hjl hile, ?_, ?_⟩
  · rw [(rho.canonicalEvents_eq g).trans htail]
    exact rho.sendsAt_append _ tail hj
  · change (rho.withEvents (rho.canonicalEvents g)).releasesAt j |> fun l => o ∈ l
    rw [(rho.canonicalEvents_eq g).trans htail, rho.releasesAt_append _ _ (hfr.symm ▸ hjl)]
    exact ho

/-- A canonical event whose time is below `a` lies in the stages before `a`. -/
private theorem mem_stages_of_time_lt (g : Time) {n : Nat} {e : Event V (protoOf F E).Object}
    (he : e ∈ rho.stages g n) {a : Time} (ha : e.time < a) : e ∈ rho.stages g a.toNat := by
  obtain ⟨k, _, hk⟩ := (rho.mem_stages g n e).mp he
  have htk : e.time = (k : Time) := rho.layer_time g _ _ hk
  refine (rho.mem_stages g _ e).mpr ⟨k, ?_, hk⟩
  rw [htk] at ha
  have h := (Int.toNat_lt_toNat (lt_of_le_of_lt (Int.natCast_nonneg k) ha)).mpr ha
  simpa using h

/-- From GST `g` on, every honest release at `t` is received by every awake
honest node at every time `a` with `max t g < a ≤ horizon`. The bound is strict
because a delivery at `a` can release at `a`, after the schedule's deliveries
at `a` were fixed; such a release is served from `a + 1` on. -/
theorem canonical_eagerFrom (g : Time) (h0 : 0 ≤ rho.horizon) :
    ∀ v o t, (rho.withEvents (rho.canonicalEvents g)).releases v o t → v ∉ rho.faultyAt t →
      ∀ w a, max t g < a → a ≤ rho.horizon → w ∉ rho.faultyAt a →
        E.awake w a = true → (rho.withEvents (rho.canonicalEvents g)).receives w o a := by
  intro v o t hr _ w a hmax hah hw haa
  have hta : t < a := lt_of_le_of_lt (le_max_left t g) hmax
  have hga : g ≤ a := le_of_lt (lt_of_le_of_lt (le_max_right t g) hmax)
  change a ≤ rho.horizon at hah
  have hr0 := hr
  rw [canonicalEvents_eq] at hr0
  obtain ⟨i, hi, _⟩ := hr
  obtain ⟨e, hie, _, het⟩ := hi.exists_event
  have htm := List.mem_of_getElem? hie
  rw [canonicalEvents_events] at htm
  have ht0 : 0 ≤ t := het ▸ (rho.canonical_in_horizon g h0 htm).1
  have ha0 : 0 ≤ a := le_trans ht0 (le_of_lt hta)
  have han : a.toNat < rho.horizon.toNat + 1 := by
    have := Int.toNat_le_toNat hah
    omega
  obtain ⟨tail, htail⟩ := rho.front_prefix g han
  have hr' :
      (rho.withEvents (rho.front (rho.stages g a.toNat) (a.toNat : Time))).releases v o t := by
    apply rho.releases_restrict _ tail (by rw [← htail]; exact rho.stages_accepted g _)
    · rw [← htail]; exact rho.stages_nodup g _
    · intro e' he' _ het'
      rw [← htail] at he'
      rw [front_eq]
      apply List.mem_append_left
      apply List.mem_append_left
      exact rho.mem_stages_of_time_lt g he' (het' ▸ hta)
    · rw [← htail]
      exact hr0
  have hpool := (rho.mem_pool _ o).mpr ⟨v, t, hr'⟩
  have hdel : Event.deliver w o a ∈ (rho.canonicalEvents g) := by
    apply rho.canonical_layer g a ha0 hah
    simp only [layer_eq, List.mem_append]
    apply Or.inr
    apply (rho.mem_deliveryEvents g _ a _).mpr
    exact ⟨hga, w, hw, haa, o, by simpa only [Int.toNat_of_nonneg ha0] using hpool, rfl⟩
  rw [← rho.canonicalEvents_events g] at hdel
  exact List.mem_iff_getElem?.mp hdel

/-- From GST `g` on, what a tick sends arrives within the time of the tick: the deliveries of a time
come after its ticks. -/
theorem canonical_ticksServed (h0 : 0 ≤ rho.horizon) :
    (rho.withEvents (rho.canonicalEvents 0)).TicksServed := by
  rw [ticksServed_iff]
  intro i v t hi o ho w hw ha
  have hm := List.mem_of_getElem? hi
  rw [canonicalEvents_events] at hi hm
  obtain ⟨ht0, hth⟩ := rho.canonical_in_horizon 0 h0 hm
  change 0 ≤ t at ht0
  change t ≤ rho.horizon at hth
  have hn : t.toNat < rho.horizon.toNat + 1 := by
    have := Int.toNat_le_toNat hth
    omega
  have htn : ((t.toNat : Nat) : Time) = t := Int.toNat_of_nonneg ht0
  obtain ⟨tail, htail⟩ := rho.front_prefix 0 hn
  have hfull := (rho.canonicalEvents_eq 0).trans htail
  -- the tick is in the front of its time
  have hfr : Event.tick v t ∈ rho.front (rho.stages 0 t.toNat) (t.toNat : Time) := by
    obtain ⟨k, _, hk⟩ := (rho.mem_stages 0 _ _).mp (rho.canonicalEvents_eq 0 ▸ hm)
    obtain rfl : t = (k : Time) := rho.layer_time 0 _ _ hk
    simp only [layer_eq, List.mem_append, mem_wakeEvents, mem_tickEvents,
      mem_deliveryEvents] at hk
    simp only [front_eq, List.mem_append]
    refine Or.inr ?_
    rcases hk with (⟨u, _, _, _, h⟩ | ⟨u, hu, ha, h⟩) | ⟨_, u, _, _, p, _, h⟩
    · cases h
    · cases h
      exact (rho.mem_tickEvents _ _).mpr ⟨v, by simpa using hu, by simpa using ha, by simp⟩
    · cases h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hfr
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  obtain rfl : j = i := by
    have hnd : (rho.canonicalEvents 0).Nodup := rho.canonicalEvents_eq 0 ▸ rho.stages_nodup 0 _
    refine (hnd.getElem?_inj (by rw [hfull, List.length_append]; omega)).mp ?_
    rw [hi, hfull, List.getElem?_append_left hjl, hj]
  have hfa := rho.withEvents_events (rho.front_accepted (rho.stages_accepted 0 t.toNat)
    (t.toNat : Time))
  have hpool : o ∈ rho.pool (rho.front (rho.stages 0 t.toNat) (t.toNat : Time)) := by
    refine (rho.mem_pool _ o).mpr ⟨v, t, j, Or.inl (by rw [hfa]; exact hj), ?_⟩
    rw [hfull, rho.releasesAt_append _ _ (hfa.symm ▸ hjl)] at ho
    exact ho
  have hdel : Event.deliver w o t ∈ rho.canonicalEvents 0 := by
    apply rho.canonical_layer 0 t ht0 hth
    simp only [layer_eq, List.mem_append]
    exact Or.inr ((rho.mem_deliveryEvents 0 _ t _).mpr ⟨ht0, w, by simpa using hw, ha, o,
      by simpa only [htn] using hpool, rfl⟩)
  rw [← rho.canonicalEvents_events 0] at hdel
  exact List.mem_iff_getElem?.mp hdel

/-- No delivery before GST `g`. -/
theorem canonical_quiet (g : Time) :
    ∀ w o t, (rho.withEvents (rho.canonicalEvents g)).receives w o t → g ≤ t := by
  intro w o t ⟨i, hi⟩
  rw [canonicalEvents_events, canonicalEvents_eq] at hi
  obtain ⟨k, _, he⟩ := (rho.mem_stages g _ _).mp (List.mem_of_getElem? hi)
  simp only [layer_eq, List.mem_append, mem_wakeEvents, mem_tickEvents,
    mem_deliveryEvents] at he
  rcases he with (⟨v, _, _, _, h⟩ | ⟨v, _, _, h⟩) | ⟨hg, v, _, _, p, _, h⟩
  · cases h
  · cases h
  · cases h; exact hg

end Run
end Consensus.Model
end
