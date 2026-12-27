module
public import ConsensusLean.Milestones.SysOf
public import ConsensusLean.Lemmas.Model.Objects

public section

/-! # What nodes accept

`Run.events` is the schedule without the arrivals that carry a signature by an unselected key. So
every signature in a delivered object is by a selected key, on every run (`Run.credentials`). The
file also gives the working form of "no signature was forged" (`Run.Unforgeable`), which the proofs
use on the runs `Run.ExecutionValid`. -/

namespace Consensus.Model

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    {E : Env V}

namespace Run

variable (rho : Run F E)

/-- Every signed object inside `o` is signed by a key selected for its role. -/
def Authorized (o : (protoOf F E).Object) : Prop :=
  ∀ d, Obj.Contains o d → ∀ k r, d.auth = .signed k r → k ∈ rho.sel r

omit [DecidableEq V] in
theorem authorized_iff {o : (protoOf F E).Object} : rho.Authorized o ↔
    ∀ d, Obj.Contains o d → ∀ k r, d.auth = .signed k r → k ∈ rho.sel r := Iff.rfl

omit [DecidableEq V] in
@[simp] theorem accepts_tick (v : V) (t : Time) : rho.accepts (.tick v t) = true := by rfl

omit [DecidableEq V] in
@[simp] theorem accepts_restart (v : V) (t : Time) : rho.accepts (.restart v t) = true := by rfl

omit [DecidableEq V] in
theorem accepts_deliver_iff {v : V} {o : (protoOf F E).Object} {t : Time} :
    rho.accepts (.deliver v o t) = true ↔ rho.Authorized o := by
  simp only [accepts, List.all_eq_true]
  refine forall_congr' fun d => forall_congr' fun _ => ?_
  cases d.auth with
  | none => simp
  | signed k r =>
    simp only [decide_eq_true_eq]
    exact ⟨fun h k' r' he => by cases he; exact h, fun h => h k r rfl⟩

omit [DecidableEq V] in
theorem events_eq : rho.events = rho.schedule.filter rho.accepts := by rfl

omit [DecidableEq V] in
theorem mem_events {e : Event V (protoOf F E).Object} :
    e ∈ rho.events ↔ e ∈ rho.schedule ∧ rho.accepts e = true := by
  rw [events_eq, List.mem_filter]

omit [DecidableEq V] in
/-- A schedule of accepted events loses nothing. -/
theorem events_of_accepted (h : ∀ e ∈ rho.schedule, rho.accepts e = true) :
    rho.events = rho.schedule := by
  rw [events_eq, List.filter_eq_self]
  exact h

omit [DecidableEq V] in
theorem authorized_of_delivered {i : Nat} {w : V} {o : (protoOf F E).Object} {t : Time}
    (he : rho.events[i]? = some (.deliver w o t)) : rho.Authorized o :=
  rho.accepts_deliver_iff.mp (rho.mem_events.mp (List.mem_of_getElem? he)).2

omit [DecidableEq V] in
/-- **Every signature in a delivered object is by a key selected for its role**, on every run. -/
theorem credentials (i : Nat) (w : V) (o : (protoOf F E).Object) (t : Time)
    (he : rho.events[i]? = some (.deliver w o t)) :
    ∀ o', Obj.Contains o o' → ∀ k r, o'.auth = .signed k r → k ∈ rho.sel r :=
  rho.authorized_of_delivered he

/-- Every signed object inside an object delivered at time `t` whose signer is honest at `t` was
released by that signer at an earlier event. -/
def Unforgeable : Prop :=
  ∀ (i : Nat) (w : V) (o : (protoOf F E).Object) (t : Time),
    rho.events[i]? = some (Event.deliver w o t) →
    ∀ o', Obj.Contains o o' → ∀ u, rho.signerOf o' = some u → u ∉ rho.faultyAt t →
      ∃ (j : Nat) (t' : Time), j < i ∧ rho.SendsAt u j t' ∧ o' ∈ rho.releasesAt j

theorem unforgeable_iff : rho.Unforgeable ↔
    ∀ (i : Nat) (w : V) (o : (protoOf F E).Object) (t : Time),
      rho.events[i]? = some (Event.deliver w o t) →
      ∀ o', Obj.Contains o o' → ∀ u, rho.signerOf o' = some u → u ∉ rho.faultyAt t →
        ∃ (j : Nat) (t' : Time), j < i ∧ rho.SendsAt u j t' ∧ o' ∈ rho.releasesAt j := Iff.rfl

theorem unforgeable_iff_forged : rho.Unforgeable ↔ ∀ u d, ¬ rho.Forged u d := by
  constructor
  · rintro h u d ⟨i, w, o, o', t, he, -, hc, hs, hu, hn⟩
    exact hn (h i w o t he o' hc u hs hu)
  · intro h i w o t he o' hc u hs hu
    by_contra hn
    exact h u t ⟨i, w, o, o', t, he, le_rfl, hc, hs, hu, hn⟩

theorem Unforgeable.not_forgery {rho : Run F E} (h : rho.Unforgeable) : ¬ rho.Forgery :=
  fun ⟨u, hu⟩ => rho.unforgeable_iff_forged.mp h u _ hu

variable {rho}

/-- On a run that follows the rules, no signature is forged exactly when every honest signature has
its release: every event is by the horizon. -/
theorem StructuralValid.unforgeable_iff (hs : rho.StructuralValid) :
    rho.Unforgeable ↔ ¬ rho.Forgery := by
  refine ⟨Unforgeable.not_forgery, fun h => rho.unforgeable_iff_forged.mpr ?_⟩
  rintro u d ⟨i, w, o, o', t, he, -, hc, hsg, hu, hn⟩
  exact h ⟨u, i, w, o, o', t, he, (hs.in_horizon _ (List.mem_of_getElem? he)).2, hc, hsg, hu, hn⟩

theorem ExecutionValid.unforgeable (hv : rho.ExecutionValid) (i : Nat) (w : V)
    (o : (protoOf F E).Object) (t : Time) (he : rho.events[i]? = some (Event.deliver w o t)) :
    ∀ o', Obj.Contains o o' → ∀ u, rho.signerOf o' = some u → u ∉ rho.faultyAt t →
      ∃ (j : Nat) (t' : Time), j < i ∧ rho.SendsAt u j t' ∧ o' ∈ rho.releasesAt j :=
  hv.toStructuralValid.unforgeable_iff.mpr hv.unforged i w o t he

/-- A valid execution follows the rules of a run, wherever a proof needs only those. -/
instance : CoeOut rho.ExecutionValid rho.StructuralValid := ⟨fun h => h.toStructuralValid⟩

theorem StructuralValid.valid_of_unforgeable (hs : rho.StructuralValid) (hu : rho.Unforgeable) :
    rho.ExecutionValid :=
  ⟨hs, hu.not_forgery⟩

end Run

end Consensus.Model

end
