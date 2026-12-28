module
public import ConsensusLean.Lemmas.Model.View
public import ConsensusLean.Lemmas.Model.Accepted
public import ConsensusLean.Lemmas.Model.Canonical.Unforgeable
public import ConsensusLean.Milestones.SysOf

public section

/-! # Truncation: valid runs are closed under prefixes (L1)

`Run.truncate rho b` keeps the events at times `≤ b` and sets the horizon to
`b`. Events of a valid run are sorted by time, so the kept events are a prefix
of the event list, and everything the engine computes on that prefix (states,
releases, views) is what it computes in the full run. Hence
(`Run.truncate_valid`) the truncation of a valid run at `b ∈ [0, horizon]` is a
valid run, and (`Run.truncate_prefix`) its L0 trace is the prefix of the full
trace up to `b` (`Trace.PrefixOf`), its views agree with the full run's on its
cuts, its log agrees with the full log at times `≤ b`, and a hash collision in
the truncation is one in the full run. -/

namespace Consensus.Model

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    {E : Env V}

namespace Run

variable (rho : Run F E)

/-- The prefix of a run up to `b`: events with time `≤ b`, horizon `b`. -/
def truncate (b : Time) : Run F E :=
  { rho with horizon := b, schedule := rho.schedule.filter (fun e => decide (e.time ≤ b)) }

omit [DecidableEq V] in
theorem truncate_eq (b : Time) : rho.truncate b =
    { rho with
      horizon := b, schedule := rho.schedule.filter (fun e => decide (e.time ≤ b)) } := by rfl

omit [DecidableEq V] in
theorem truncate_events (b : Time) :
    (rho.truncate b).events = rho.events.filter (fun e => decide (e.time ≤ b)) := by
  change (rho.schedule.filter _).filter rho.accepts = (rho.schedule.filter rho.accepts).filter _
  rw [List.filter_filter, List.filter_filter]
  exact List.filter_congr fun e _ => Bool.and_comm _ _

omit [DecidableEq V] in
theorem truncate_faultyAt (b : Time) : (rho.truncate b).faultyAt = rho.faultyAt := by rfl

omit [DecidableEq V] in
theorem truncate_horizon (b : Time) : (rho.truncate b).horizon = b := by rfl

omit [DecidableEq V] in
theorem truncate_key (b : Time) : (rho.truncate b).key = rho.key := by rfl

omit [DecidableEq V] in
theorem truncate_submittedToSome {b : Time} {x : Tx} {t : Time} :
    (rho.truncate b).point.SubmittedToSome x t ↔ rho.point.SubmittedToSome x t := by rfl

omit [DecidableEq V] in
/-- On a time-sorted list, the events at times `≤ b` form a prefix, and every
later event is after `b`. -/
private theorem filter_time_split (b : Time) :
    ∀ (l : List (Event V (protoOf F E).Object)), l.Pairwise Event.keyLe →
      ∃ ys, l = l.filter (fun e => decide (e.time ≤ b)) ++ ys ∧ ∀ e ∈ ys, b < e.time
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: xs, h => by
    rw [List.pairwise_cons] at h
    by_cases hx : x.time ≤ b
    · obtain ⟨ys, hys, hlt⟩ := filter_time_split b xs h.2
      refine ⟨ys, ?_, hlt⟩
      rw [List.filter_cons_of_pos (by simpa using hx), List.cons_append, ← hys]
    · have hall : ∀ e ∈ xs, b < e.time := by
        intro e he
        have hle : x.time ≤ e.time := by
          rcases h.1 e he with h' | ⟨h', _⟩
          · exact h'.le
          · exact h'.le
        exact lt_of_lt_of_le (lt_of_not_ge hx) hle
      refine ⟨x :: xs, ?_, ?_⟩
      · rw [List.filter_cons_of_neg (by simpa using hx)]
        have : xs.filter (fun e => decide (e.time ≤ b)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he
          simpa using hall e he
        rw [this, List.nil_append]
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact lt_of_not_ge hx
        · exact hall e he

variable {rho}

section Prefix

variable {b : Time} {ys : List (Event V (protoOf F E).Object)}
  (hsplit : rho.events = (rho.truncate b).events ++ ys)
include hsplit

omit [DecidableEq V] in
theorem truncate_getElem? {i : Nat} (hi : i < (rho.truncate b).events.length) :
    (rho.truncate b).events[i]? = rho.events[i]? := by
  rw [hsplit, List.getElem?_append_left hi]

theorem truncate_stateBefore {i : Nat} (hi : i ≤ (rho.truncate b).events.length) :
    (rho.truncate b).stateBefore i = rho.stateBefore i := by
  change ((rho.truncate b).events.take i).foldl rho.step rho.initWorld =
    (rho.events.take i).foldl rho.step rho.initWorld
  conv_rhs => rw [hsplit, List.take_append_of_le_length hi]

theorem truncate_releasesAt {i : Nat} (hi : i < (rho.truncate b).events.length) :
    (rho.truncate b).releasesAt i = rho.releasesAt i := by
  unfold releasesAt
  rw [truncate_getElem? hsplit hi, truncate_stateBefore hsplit hi.le]
  rfl

private theorem truncate_viewIdx (v : V) {i : Nat} (hi : i ≤ (rho.truncate b).events.length) :
    (rho.truncate b).ViewIdx v i = rho.ViewIdx v i := by
  unfold ViewIdx
  rw [truncate_stateBefore hsplit hi]

omit [DecidableEq V] in
/-- An event of the full run at a time `≤ b` lies in the kept prefix. -/
theorem truncate_index_lt (hys : ∀ e ∈ ys, b < e.time) {i : Nat}
    {e : Event V (protoOf F E).Object} (h : rho.events[i]? = some e) (he : e.time ≤ b) :
    i < (rho.truncate b).events.length := by
  by_contra hn
  rw [hsplit, List.getElem?_append_right (by omega)] at h
  exact absurd (hys e (List.mem_of_getElem? h)) (not_lt.mpr he)

omit [DecidableEq V] in
/-- At a kept index, the truncation has the same sending events. -/
theorem truncate_sendsAt_iff {v : V} {i : Nat} {t : Time}
    (hi : i < (rho.truncate b).events.length) :
    (rho.truncate b).SendsAt v i t ↔ rho.SendsAt v i t := by
  unfold SendsAt
  rw [truncate_getElem? hsplit hi]

theorem truncate_releases_iff (hys : ∀ e ∈ ys, b < e.time) {v : V}
    {o : (protoOf F E).Object} {t : Time} (ht : t ≤ b) :
    (rho.truncate b).releases v o t ↔ rho.releases v o t := by
  constructor
  · rintro ⟨i, hi, ho⟩
    have hil : i < (rho.truncate b).events.length := by
      rcases hi with hi | ⟨_, hi⟩ <;> exact (List.getElem?_eq_some_iff.mp hi).1
    rw [truncate_sendsAt_iff hsplit hil] at hi
    rw [truncate_releasesAt hsplit hil] at ho
    exact ⟨i, hi, ho⟩
  · rintro ⟨i, hi, ho⟩
    have hil : i < (rho.truncate b).events.length := by
      rcases hi with hi | ⟨_, hi⟩ <;> exact truncate_index_lt hsplit hys hi ht
    rw [← truncate_sendsAt_iff hsplit hil] at hi
    rw [← truncate_releasesAt hsplit hil] at ho
    exact ⟨i, hi, ho⟩

omit [DecidableEq V] in
theorem truncate_receives_iff (hys : ∀ e ∈ ys, b < e.time) {v : V}
    {o : (protoOf F E).Object} {t : Time} (ht : t ≤ b) :
    (rho.truncate b).receives v o t ↔ rho.receives v o t := by
  constructor
  · rintro ⟨i, hi⟩
    have hil : i < (rho.truncate b).events.length := (List.getElem?_eq_some_iff.mp hi).1
    rw [truncate_getElem? hsplit hil] at hi
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    have hil := truncate_index_lt hsplit hys hi ht
    rw [← truncate_getElem? hsplit hil] at hi
    exact ⟨i, hi⟩

omit [DecidableEq V] in
theorem truncate_cutTime {i : Nat} (hi : i ≤ (rho.truncate b).events.length) :
    (rho.truncate b).cutTime i = rho.cutTime i := by
  cases i with
  | zero => rfl
  | succ k =>
    simp only [cutTime]
    rw [truncate_getElem? hsplit (by omega)]

end Prefix

omit [DecidableEq V] in
theorem truncate_split (hs : rho.events.Pairwise Event.keyLe) (b : Time) :
    ∃ ys, rho.events = (rho.truncate b).events ++ ys ∧ ∀ e ∈ ys, b < e.time := by
  rw [truncate_events]
  exact filter_time_split b rho.events hs

omit [DecidableEq V] in
theorem mem_truncate_events {b : Time} {e : Event V (protoOf F E).Object} :
    e ∈ (rho.truncate b).events ↔ e ∈ rho.events ∧ e.time ≤ b := by
  simp [truncate_events, List.mem_filter]

/-- The truncation of a valid run at `b ∈ [0, horizon]` is a valid run. -/
theorem truncate_valid (hv : rho.ExecutionValid) {b : Time} (hb : 0 ≤ b)
    (hbh : b ≤ rho.horizon) : (rho.truncate b).ExecutionValid := by
  obtain ⟨ys, hsplit, hys⟩ := rho.truncate_split hv.sorted b
  have hsub : ∀ e, e ∈ (rho.truncate b).events → e ∈ rho.events := fun e he =>
    (mem_truncate_events.mp he).1
  have hev := truncate_events rho b
  refine StructuralValid.valid_of_unforgeable ⟨hb, hev ▸ hv.sorted.sublist List.filter_sublist,
    hev ▸ hv.nodup.filter _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hv.selValid⟩ ?_
  · intro e he
    exact ⟨(hv.in_horizon e (hsub e he)).1, (mem_truncate_events.mp he).2⟩
  · intro e he
    exact hv.honest_only e (hsub e he)
  · intro v t ht0 htb hvh haw
    exact mem_truncate_events.mpr ⟨hv.tick_total v t ht0 (le_trans htb hbh) hvh haw, htb⟩
  · intro v t he
    exact hv.tick_awake v t (hsub _ he)
  · intro v o t he
    exact hv.deliver_awake v o t (hsub _ he)
  · intro v t he
    exact hv.restart_at_wake v t (hsub _ he)
  · intro v t ht0 htb hvh hw
    exact mem_truncate_events.mpr ⟨hv.wake_restart v t ht0 (le_trans htb hbh) hvh hw, htb⟩
  · rw [unforgeable_iff]
    intro i w o t hi o' hc u hu hsg
    have hil : i < (rho.truncate b).events.length := (List.getElem?_eq_some_iff.mp hi).1
    rw [truncate_getElem? hsplit hil] at hi
    obtain ⟨j, t', hj, hjt, hjo⟩ := hv.unforgeable i w o t hi o' hc u hu hsg
    have hjl : j < (rho.truncate b).events.length := lt_trans hj hil
    refine ⟨j, t', hj, ?_, ?_⟩
    · exact (truncate_sendsAt_iff hsplit hjl).mpr hjt
    · rw [truncate_releasesAt hsplit hjl]; exact hjo

/-- The truncation at `b` of a valid run is its L0 prefix up to `b` in the
system `sysOf`: the trace is `Trace.PrefixOf` the full trace at `b`, views
agree on the prefix's cuts, the log agrees at times `≤ b`, and a hash
collision in the truncation is one in the full run (`Excuse` transfers). -/
theorem truncate_prefix (hv : rho.ExecutionValid) (b : Time) :
    let r : (sysOf O F V).Run := ⟨E, rho⟩
    let r' : (sysOf O F V).Run := ⟨E, rho.truncate b⟩
    ((sysOf O F V).trace r').PrefixOf ((sysOf O F V).trace r) b ∧
      (∀ v i, i ≤ ((sysOf O F V).trace r').cuts →
        (sysOf O F V).view r' v i = (sysOf O F V).view r v i) ∧
      ((sysOf O F V).log r').AgreesUpTo ((sysOf O F V).log r) b ∧
      ((sysOf O F V).Excuse r' → (sysOf O F V).Excuse r) := by
  obtain ⟨ys, hsplit, hys⟩ := rho.truncate_split hv.sorted b
  have hlen : rho.events.length = (rho.truncate b).events.length + ys.length := by
    rw [hsplit, List.length_append]
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_, ⟨?_, fun _ _ _ => rfl, rfl⟩, ?_⟩
  · -- the prefix's cuts end at `endCut b`
    change (rho.truncate b).events.length =
      Nat.findGreatest (fun i => rho.cutTime i ≤ b) rho.events.length
    symm
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by omega, ?_, ?_⟩
    · intro hn
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hkl : k < (rho.truncate b).events.length := by omega
      rw [← truncate_cutTime hsplit le_rfl, hk]
      simp only [cutTime]
      rw [List.getElem?_eq_getElem hkl]
      exact (mem_truncate_events.mp (List.getElem_mem hkl)).2
    · intro m hm hml hc
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      have hkl : k < rho.events.length := by omega
      simp only [cutTime] at hc
      rw [List.getElem?_eq_getElem hkl] at hc
      have := truncate_index_lt hsplit hys (List.getElem?_eq_getElem hkl) hc
      omega
  · intro i hi
    exact truncate_cutTime hsplit hi
  · intro g v i hi
    change (protoOf F E).out g ((rho.truncate b).stateBefore i v).st =
      (protoOf F E).out g (rho.stateBefore i v).st
    rw [truncate_stateBefore hsplit hi]
  · intro v i hi
    have hi' : i ≤ (rho.truncate b).events.length := hi
    simp only [sysOf, truncate_viewIdx hsplit v hi']
  · intro v m t ht
    constructor
    · simp only [sysOf, tagLog, log, truncate_releases_iff hsplit hys ht]
    · simp only [sysOf, tagLog, log, truncate_receives_iff hsplit hys ht]
  · rintro ⟨x, y, hxy, ⟨ox, ⟨vx, ix, hix, hvx, hox⟩, hx⟩,
      ⟨oy, ⟨vy, iy, hiy, hvy, hoy⟩, hy⟩, hh⟩
    change ix ≤ (rho.truncate b).events.length at hix
    change iy ≤ (rho.truncate b).events.length at hiy
    rw [truncate_cutTime hsplit hix] at hvx
    rw [truncate_cutTime hsplit hiy] at hvy
    rw [truncate_viewIdx hsplit vx hix] at hox
    rw [truncate_viewIdx hsplit vy hiy] at hoy
    have hix' : ix ≤ rho.events.length := by omega
    have hiy' : iy ≤ rho.events.length := by omega
    exact ⟨x, y, hxy, ⟨ox, ⟨vx, ix, hix', hvx, hox⟩, hx⟩,
      ⟨oy, ⟨vy, iy, hiy', hvy, hoy⟩, hy⟩, hh⟩

/-- The beginning of a run is causal, if what arrives in it was sent before. -/
theorem truncate_causal (hv : rho.ExecutionValid) {b : Time}
    (hc : ∀ i w o t, t ≤ b → rho.events[i]? = some (.deliver w o t) →
      ∃ j v t', j < i ∧ rho.SendsAt v j t' ∧ o ∈ rho.releasesAt j) : (rho.truncate b).Causal := by
  obtain ⟨ys, hs, -⟩ := rho.truncate_split hv.sorted b
  rw [causal_iff]
  intro i w o t hi
  have hl := (List.getElem?_eq_some_iff.1 hi).1
  have ht : t ≤ b := (mem_truncate_events.1 (List.mem_of_getElem? hi)).2
  rw [truncate_getElem? hs hl] at hi
  obtain ⟨j, v, t', hj, hse, ho⟩ := hc i w o t ht hi
  exact ⟨j, v, t', hj, (truncate_sendsAt_iff hs (hj.trans hl)).2 hse,
    by rwa [truncate_releasesAt hs (hj.trans hl)]⟩

/-- What a tick sends still arrives within the time of the tick. -/
theorem truncate_ticksServed (hv : rho.ExecutionValid) (h : rho.TicksServed) (b : Time) :
    (rho.truncate b).TicksServed := by
  obtain ⟨ys, hs, hys⟩ := rho.truncate_split hv.sorted b
  rw [ticksServed_iff] at h ⊢
  intro i v t hi o ho w hw ha
  have hil := (List.getElem?_eq_some_iff.mp hi).1
  have htb : t ≤ b := (mem_truncate_events.1 (List.mem_of_getElem? hi)).2
  rw [truncate_getElem? hs hil] at hi
  rw [truncate_releasesAt hs hil] at ho
  exact (truncate_receives_iff hs hys htb).2 (h i v t hi o ho w hw ha)

/-- Before a time after the horizon of the truncation, an eager log stays eager. -/
theorem truncate_eagerFrom (hv : rho.ExecutionValid) {b g : Time} (hb : b ≤ rho.horizon)
    (h : rho.log.EagerFrom rho.point g) :
    (rho.truncate b).log.EagerFrom (rho.truncate b).point g := by
  obtain ⟨ys, hsplit, hys⟩ := rho.truncate_split hv.sorted b
  have late : ∀ {w o t}, (rho.truncate b).receives w o t → t ≤ b := by
    rintro w o t ⟨i, hi⟩
    exact (mem_truncate_events.mp (List.mem_of_getElem? hi)).2
  refine ⟨fun v m t hs hh w a ha hab hw haw => ?_, fun w m t hr => ?_, h.txs⟩
  · have ha' : a ≤ b := hab
    have ht : t ≤ b := ((le_max_left t g).trans_lt ha).le.trans ha'
    exact (truncate_receives_iff hsplit hys ha').2
      (h.recv v m t ((truncate_releases_iff hsplit hys ht).1 hs) hh w a ha (ha'.trans hb) hw haw)
  · exact h.quiet w m t ((truncate_receives_iff hsplit hys (late hr)).1 hr)

end Run

end Consensus.Model

end
