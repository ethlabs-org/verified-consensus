module
public import ConsensusLean.Lemmas.Model.Canonical.Delivery
public import ConsensusLean.Lemmas.Model.Accepted

public section

/-! Structural closure facts, prefix invariance of execution, and the finite
pool of released objects used by the canonical scheduler. -/

namespace Consensus.Model

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    {E : Env V}

/-- A closure consists exactly of the descendants of its roots. -/
theorem mem_closure_iff {pub : Public} {Out : Type} {P : Protocol pub Out} (l : List P.Object)
    (o : P.Object) : o ∈ closure l ↔ ∃ r ∈ l, Obj.Contains r o := by
  simp only [closure, List.mem_flatMap, Obj.Contains]

namespace Run
variable (rho : Run F E)

/-- Changing the schedule leaves the engine transition unchanged. -/
def withEvents (es : List (Event V (protoOf F E).Object)) : Run F E :=
  { rho with schedule := es }

omit [DecidableEq V] in
theorem withEvents_eq (es : List (Event V (protoOf F E).Object)) :
    rho.withEvents es = { rho with schedule := es } := by rfl

omit [DecidableEq V] in
theorem withEvents_accepts (es : List (Event V (protoOf F E).Object)) :
    (rho.withEvents es).accepts = rho.accepts := by rfl

omit [DecidableEq V] in
/-- Nodes act on every event of a schedule of accepted events. -/
theorem withEvents_events {es : List (Event V (protoOf F E).Object)}
    (h : ∀ e ∈ es, rho.accepts e = true) : (rho.withEvents es).events = es :=
  (rho.withEvents es).events_of_accepted h

omit [DecidableEq V] in
theorem withEvents_events_append (xs ys : List (Event V (protoOf F E).Object)) :
    (rho.withEvents (xs ++ ys)).events =
      (rho.withEvents xs).events ++ (rho.withEvents ys).events :=
  List.filter_append ..

omit [DecidableEq V] in
@[simp] theorem withEvents_faultyAt (es : List (Event V (protoOf F E).Object)) :
    (rho.withEvents es).faultyAt = rho.faultyAt := by rfl

omit [DecidableEq V] in
@[simp] theorem withEvents_horizon (es : List (Event V (protoOf F E).Object)) :
    (rho.withEvents es).horizon = rho.horizon := by rfl

omit [DecidableEq V] in
@[simp] theorem withEvents_point (es : List (Event V (protoOf F E).Object)) :
    (rho.withEvents es).point = rho.point := by rfl

omit [DecidableEq V] in
@[simp] theorem withEvents_key (es : List (Event V (protoOf F E).Object)) :
    (rho.withEvents es).key = rho.key := by rfl

omit [DecidableEq V] in
@[simp] theorem withEvents_sel (es : List (Event V (protoOf F E).Object)) :
    (rho.withEvents es).sel = rho.sel := by rfl

theorem stateBefore_append (xs ys : List (Event V (protoOf F E).Object))
    {i : Nat} (hi : i ≤ (rho.withEvents xs).events.length) :
    (rho.withEvents (xs ++ ys)).stateBefore i = (rho.withEvents xs).stateBefore i := by
  change (List.take i (rho.withEvents (xs ++ ys)).events).foldl rho.step rho.initWorld =
    (List.take i (rho.withEvents xs).events).foldl rho.step rho.initWorld
  rw [withEvents_events_append, List.take_append_of_le_length hi]

theorem releasesAt_append (xs ys : List (Event V (protoOf F E).Object))
    {i : Nat} (hi : i < (rho.withEvents xs).events.length) :
    (rho.withEvents (xs ++ ys)).releasesAt i = (rho.withEvents xs).releasesAt i := by
  unfold releasesAt
  rw [show (rho.withEvents (xs ++ ys)).events[i]? = (rho.withEvents xs).events[i]? by
    rw [withEvents_events_append, List.getElem?_append_left hi], rho.stateBefore_append xs ys hi.le]
  rfl

omit [DecidableEq V] in
/-- The event of a sending event: its index holds a tick or a delivery of the
node at the time. -/
theorem SendsAt.exists_event {v : V} {i : Nat} {t : Time} (hs : rho.SendsAt v i t) :
    ∃ e, rho.events[i]? = some e ∧ e.node = v ∧ e.time = t := by
  rcases hs with he | ⟨o, he⟩
  · exact ⟨_, he, rfl, rfl⟩
  · exact ⟨_, he, rfl, rfl⟩

omit [DecidableEq V] in
/-- A sending event in a prefix is one in the longer list. -/
theorem sendsAt_append (xs ys : List (Event V (protoOf F E).Object)) {v : V} {i : Nat}
    {t : Time} (hs : (rho.withEvents xs).SendsAt v i t) :
    (rho.withEvents (xs ++ ys)).SendsAt v i t := by
  unfold SendsAt
  rw [withEvents_events_append]
  rcases hs with he | ⟨o, he⟩
  · exact Or.inl ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1).trans he)
  · exact Or.inr
      ⟨o, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1).trans he⟩

/-- Restrict a release to a prefix containing every event of the node at the
release time (so its sending event). Uniqueness of events ensures that both
runs refer to the same index. -/
theorem releases_restrict (xs ys : List (Event V (protoOf F E).Object))
    (ha : ∀ e ∈ xs ++ ys, rho.accepts e = true) (hn : (xs ++ ys).Nodup) {v : V}
    {o : (protoOf F E).Object} {t : Time}
    (hin : ∀ e ∈ xs ++ ys, e.node = v → e.time = t → e ∈ xs)
    (hr : (rho.withEvents (xs ++ ys)).releases v o t) :
    (rho.withEvents xs).releases v o t := by
  have hx := rho.withEvents_events fun e he => ha e (List.mem_append_left ys he)
  obtain ⟨i, hi, ho⟩ := hr
  obtain ⟨e, he, hev, het⟩ := hi.exists_event
  rw [rho.withEvents_events ha] at he
  have hex : e ∈ xs := hin e (List.mem_of_getElem? he) hev het
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hex
  have hjl : j < xs.length := (List.getElem?_eq_some_iff.mp hj).1
  have hji : j = i := (hn.getElem?_inj (by simp; omega)).mp
    ((List.getElem?_append_left hjl).trans (hj.trans he.symm))
  subst i
  refine ⟨j, ?_, by rwa [rho.releasesAt_append xs ys (hx.symm ▸ hjl)] at ho⟩
  unfold SendsAt at hi ⊢
  rw [rho.withEvents_events ha] at hi
  rw [hx]
  rcases hi with hi | ⟨p, hi⟩
  · exact Or.inl ((List.getElem?_append_left hjl).symm.trans hi)
  · exact Or.inr ⟨p, (List.getElem?_append_left hjl).symm.trans hi⟩

/-- The finite pool of objects released in a prefix, retaining first release order. -/
def pool (es : List (Event V (protoOf F E).Object)) : List (protoOf F E).Object :=
  ((List.range es.length).flatMap (rho.withEvents es).releasesAt).reverse.dedup.reverse

theorem pool_eq (es : List (Event V (protoOf F E).Object)) :
    rho.pool es =
      ((List.range es.length).flatMap (rho.withEvents es).releasesAt).reverse.dedup.reverse := by
  rfl

theorem nodup_pool (es : List (Event V (protoOf F E).Object)) : (rho.pool es).Nodup := by
  rw [pool_eq, List.nodup_reverse]
  exact List.nodup_dedup _

theorem mem_pool (es : List (Event V (protoOf F E).Object)) (o : (protoOf F E).Object) :
    o ∈ rho.pool es ↔ ∃ v t, (rho.withEvents es).releases v o t := by
  simp only [pool_eq, List.mem_reverse, List.mem_dedup, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, -, ho⟩
    cases he : (rho.withEvents es).events[i]? with
    | none => simp [releasesAt, he] at ho
    | some e =>
      cases e with
      | tick v t => exact ⟨v, t, i, Or.inl he, ho⟩
      | deliver v p t => exact ⟨v, t, i, Or.inr ⟨p, he⟩, ho⟩
      | restart v t => simp [releasesAt, he] at ho
  · rintro ⟨v, t, i, hi, ho⟩
    obtain ⟨e, he, -, -⟩ := hi.exists_event
    exact ⟨i, (List.getElem?_eq_some_iff.mp he).1.trans_le (List.length_filter_le _ _), ho⟩

end Run
end Consensus.Model
end
