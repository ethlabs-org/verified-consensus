module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

/-! # What a node holds

Protocol-generic run provenance for ePBS (used by the FG projection and the ePBS lemmas).
`Held ok L`: every part of every object the node holds (seen, relayed, queued, or carried by a
queued output) satisfies `ok`. Every family step keeps it when every object it admits has `ok`
parts; an engine step keeps it, with `ok` parts for every object of the engine's `seen`, when in
addition every object it releases satisfies `ok` (`held_tick`, `held_deliver`). A released
candidate carries only objects in the closure of `seen` (`releasable`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Wire Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public} {ok : Object p.n → Prop}

/-- Every part of `x` satisfies `ok`. -/
def AllParts (ok : Object p.n → Prop) (x : Object p.n) : Prop := ∀ w ∈ x.parts, ok w

/-- Every part of every object the node holds satisfies `ok`. -/
def Held (ok : Object p.n → Prop) (L : Local ep p) : Prop :=
  (∀ z ∈ L.seen, AllParts ok z) ∧ (∀ z ∈ L.relay, AllParts ok z) ∧
    (∀ e ∈ L.pending ++ L.inbox, AllParts ok e.1) ∧ ∀ c ∈ L.outbox, ∀ z ∈ c.2, AllParts ok z

theorem allParts_iff {x : Object p.n} : AllParts ok x ↔ ∀ w ∈ x.parts, ok w := Iff.rfl

theorem held_iff {L : Local ep p} : Held ok L ↔
    (∀ z ∈ L.seen, AllParts ok z) ∧ (∀ z ∈ L.relay, AllParts ok z) ∧
      (∀ e ∈ L.pending ++ L.inbox, AllParts ok e.1) ∧
      ∀ c ∈ L.outbox, ∀ z ∈ c.2, AllParts ok z := Iff.rfl

theorem AllParts.self {x : Object p.n} (h : AllParts ok x) : ok x := h x (Model.Obj.Contains.refl x)

theorem AllParts.part {x w : Object p.n} (h : AllParts ok x) (hw : w ∈ x.parts) :
    AllParts ok w := fun u hu => h u (Model.Obj.Contains.trans hw hu)

theorem AllParts.mono {ok' : Object p.n → Prop} {x : Object p.n} (h : AllParts ok x)
    (hok : ∀ w, ok w → ok' w) : AllParts ok' x := fun w hw => hok w (h w hw)

theorem AllParts.mk {a : Model.Auth p.n Role} {m : Model.Msg (Item p.n) (Body p.n)}
    {cs : List (Object p.n)} (hm : ok (.mk a m cs)) (hcs : ∀ z ∈ cs, AllParts ok z) :
    AllParts ok (.mk a m cs) := by
  intro w hw
  rw [Model.Obj.parts_eq, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact hm
  · obtain ⟨z, hz, hwz⟩ := List.mem_flatMap.mp hw
    exact hcs z hz w hwz

theorem Held.mono {ok' : Object p.n → Prop} {L : Local ep p} (h : Held ok L)
    (hok : ∀ w, ok w → ok' w) : Held ok' L :=
  ⟨fun z hz => (h.1 z hz).mono hok, fun z hz => (h.2.1 z hz).mono hok,
    fun e he => (h.2.2.1 e he).mono hok, fun c hc z hz => (h.2.2.2 c hc z hz).mono hok⟩

theorem Held.of {L U : Local ep p} (h : Held ok L) (hs : ∀ z ∈ U.seen, z ∈ L.seen)
    (hr : ∀ z ∈ U.relay, z ∈ L.relay)
    (hq : ∀ e ∈ U.pending ++ U.inbox, e ∈ L.pending ++ L.inbox)
    (ho : ∀ c ∈ U.outbox, c ∈ L.outbox) : Held ok U :=
  ⟨fun z hz => h.1 z (hs z hz), fun z hz => h.2.1 z (hr z hz), fun e he => h.2.2.1 e (hq e he),
    fun c hc => h.2.2.2 c (ho c hc)⟩

theorem held_noteProposals {L : Local ep p} (h : Held ok L) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) : Held ok (noteProposals L os ds) := h

private theorem held_publish {L : Local ep p} (h : Held ok L) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    Held ok (publish L origin r) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun c hc => ?_⟩
  change c ∈ L.outbox ++ _ at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h.2.2.2 c hc
  · obtain ⟨cut, -, hc⟩ := List.mem_flatMap.mp hc
    cases cut with
    | fg _ => cases hc
    | ac l =>
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
      exact List.forall_mem_nil _

/-- Every step of the node keeps `Held` if the objects it handles have `ok` parts. -/
private theorem held_inv : DutyInv (ep := ep) (fun o _ => AllParts ok o) (Held ok) := by
  classical
  have sub {L : Local ep p} {pd} (hs : pd ⊆ L.pending) : ∀ e ∈ pd ++ L.inbox,
      e ∈ L.pending ++ L.inbox := fun e he =>
    (List.mem_append.mp he).elim (List.mem_append_left _ <| hs ·) (List.mem_append_right _)
  refine .of_queues (fun _ _ _ _ _ _ h => h)
    (fun ho _ hpd h => ⟨h.1, h.2.1, fun e he => ?_, h.2.2.2⟩)
    (fun _ _ h => h.of (fun _ h => h) (fun _ h => h) (sub List.erase_subset) fun _ h => h)
    (fun ho hpd _ h => ⟨List.forall_mem_cons.mpr ⟨ho, h.1⟩, h.2.1,
      fun e he => h.2.2.1 e (sub hpd e he), h.2.2.2⟩)
    (fun r ho h => ⟨h.1, fun z hz => (List.mem_cons.mp (r.2 hz)).elim (· ▸ h.1 _ ho) (h.2.1 z),
      h.2.2⟩)
    (fun origin r _ h => held_publish h origin r)
    (fun _ h => ⟨h.1, h.2.1, h.2.2.1, List.forall_mem_append.mpr
      ⟨h.2.2.2, List.forall_mem_singleton.mpr (List.forall_mem_nil _)⟩⟩)
    fun h e he => h.2.2.1 e (List.mem_append_left _ he)
  rcases List.mem_append.mp he with he | he
  · rcases (hpd e).mp he with he | rfl
    · exact h.2.2.1 e (List.mem_append_left _ he)
    · exact ho
  · exact h.2.2.1 e (List.mem_append_right _ he)

theorem held_ingest {L : Local ep p} (h : Held ok L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (ho : AllParts ok o) : Held ok (ingest L o ds) :=
  held_inv.ingest h ho

theorem held_release {L : Local ep p} (h : Held ok L) : Held ok (release L) := held_inv.release h

theorem held_recordOwn {L : Local ep p} (h : Held ok L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (ho : AllParts ok o) : Held ok (recordOwn L o ds) :=
  held_inv.recordOwn h ho

/-- A duty keeps `Held`. What its candidates carry is checked at release (`held_releaseAll`). -/
theorem held_act {L : Local ep p} (h : Held ok L) (d : Duty) : Held ok (act L d).1 :=
  held_inv.act_state (fun _ hU => ⟨hU.1, hU.2.1, hU.2.2.1, List.forall_mem_nil _⟩) h d fun _ _ =>
    ⟨h.of (fun _ h => h) (fun _ h => h) (fun e he => List.mem_append_left _ (by simpa using he))
      fun _ h => h, fun e he _ hx => (h.2.2.1 e (List.mem_append_right _ he)).part hx⟩

/-! ## Engine steps -/

section Engine

open Goldilocks Model

variable {V : Type} [Fintype V] {E : Env V} (rho : Model.Run (epbsFamily ep) E)

/-- The protocol of the run. -/
noncomputable abbrev Pr (ep : EpbsParams) (E : Env V) := protoOf (epbsFamily ep) E

/-! ### What a node holds, along engine steps

An engine step keeps `Held ok` and `ok` parts for the engine's `seen` when every object it
releases satisfies `ok`, and then every object it releases has `ok` parts: what a released
candidate carries is in the closure of `seen` (`releasable`). -/

section HeldSteps

variable {ok : Wire.Object (pubOf E).n → Prop}

/-- What a released candidate carries is in the closure of `seen` (`releasable`), so it has `ok`
parts when every object of `seen` does. -/
theorem allParts_carried_of_releasable {seen : List (Pr ep E).Object}
    (hs : ∀ x ∈ seen, AllParts ok x) {c : (Pr ep E).Object} (hb : releasable seen c = true) :
    ∀ z ∈ c.carried, AllParts ok z := by
  intro z hz
  have hz' : z ∈ closure seen := of_decide_eq_true (List.all_eq_true.mp hb z hz)
  obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz'
  exact (hs x hx).part hzx

/-- What an engine step leaves and releases (`z`), if it releases only `ok` objects: the node keeps
`Held` and `ok` parts for its `seen`, and what it releases has `ok` parts. -/
private abbrev HeldAfter (ok : Wire.Object (pubOf E).n → Prop)
    (z : Model.Node (Pr ep E) × List (Pr ep E).Object) : Prop :=
  (∀ c ∈ z.2, ok c) → Held ok z.1.st ∧ (∀ x ∈ z.1.seen, AllParts ok x) ∧ ∀ c ∈ z.2, AllParts ok c

/-- Two steps in sequence. -/
private theorem HeldAfter.append {z z' : Model.Node (Pr ep E) × List (Pr ep E).Object}
    (h : HeldAfter ok z)
    (h' : Held ok z.1.st → (∀ x ∈ z.1.seen, AllParts ok x) → HeldAfter ok z') :
    HeldAfter ok (z'.1, z.2 ++ z'.2) := by
  intro hrel
  obtain ⟨hr, hr'⟩ := List.forall_mem_append.mp hrel
  obtain ⟨h1, h2, h3⟩ := h hr
  obtain ⟨h4, h5, h6⟩ := h' h1 h2 hr'
  exact ⟨h4, h5, List.forall_mem_append.mpr ⟨h3, h6⟩⟩

private theorem held_releaseAll (k : Key (pubOf E)) (cs : List (Pr ep E).Object)
    (nd : Model.Node (Pr ep E)) (h : Held ok nd.st) (hseen : ∀ x ∈ nd.seen, AllParts ok x) :
    HeldAfter ok (releaseAll (Pr ep E) rho.hash k nd cs) := by
  induction cs generalizing nd with
  | nil => exact fun _ => ⟨h, hseen, List.forall_mem_nil _⟩
  | cons c cs ih =>
    unfold releaseAll
    split
    · rename_i hb
      refine HeldAfter.append (z := (⟨(Pr ep E).recordOwn nd.st c (digests rho.hash c),
        nd.seen ++ [c]⟩, [c])) (fun hrel => ?_) (ih _)
      have hc : AllParts ok c := by
        have hcar := allParts_carried_of_releasable hseen hb
        obtain ⟨a, m, zs⟩ := c
        exact AllParts.mk (hrel _ List.mem_cons_self) hcar
      have hc' := List.forall_mem_singleton.mpr hc
      exact ⟨held_recordOwn h c _ hc, List.forall_mem_append.mpr ⟨hseen, hc'⟩, hc'⟩
    · exact ih nd h hseen

theorem held_dutyStep (v : V) (d : (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (h : Held ok nd.st) (hseen : ∀ x ∈ nd.seen, AllParts ok x)
    (hrel : ∀ c ∈ (rho.dutyStep v nd d).2, ok c) :
    Held ok (rho.dutyStep v nd d).1.st ∧ (∀ x ∈ (rho.dutyStep v nd d).1.seen, AllParts ok x) ∧
      ∀ c ∈ (rho.dutyStep v nd d).2, AllParts ok c := by
  revert hrel
  rw [Run.dutyStep_eq]
  split
  · exact held_releaseAll rho _ _ ⟨_, nd.seen⟩ (held_act h d) hseen
  · exact fun _ => ⟨h, hseen, List.forall_mem_nil _⟩

/-- An event of an awake node: its duties, then gossip. -/
private theorem held_run (v : V) (ds : List (Pr ep E).Duty) (nd : Model.Node (Pr ep E)) (t : Time)
    (h : Held ok nd.st) (hseen : ∀ x ∈ nd.seen, AllParts ok x) :
    let a := rho.runDuties v nd ds
    let g := releaseAll (Pr ep E) rho.hash (rho.ownKey v) a.1 (gossipCandidates (Pr ep E) a.1.st t)
    HeldAfter ok (g.1, a.2 ++ g.2) := by
  refine HeldAfter.append ?_ (held_releaseAll rho _ _ _)
  induction ds generalizing nd with
  | nil => exact fun _ => ⟨h, hseen, List.forall_mem_nil _⟩
  | cons d ds ih =>
    rw [Run.runDuties_cons]
    exact HeldAfter.append (held_dutyStep rho v d nd h hseen) (ih _)

theorem held_tick (nd : Model.Node (Pr ep E)) (v : V) (t : Time) (h : Held ok nd.st)
    (hseen : ∀ x ∈ nd.seen, AllParts ok x) (hrel : ∀ c ∈ (rho.tick nd v t).2, ok c) :
    Held ok (rho.tick nd v t).1.st ∧ (∀ x ∈ (rho.tick nd v t).1.seen, AllParts ok x) ∧
      ∀ c ∈ (rho.tick nd v t).2, AllParts ok c := by
  have h₁ : Held ok ((Pr ep E).clock nd.st t (mempool rho.inbox v t)) :=
    ⟨h.1, List.forall_mem_nil _, h.2.2⟩
  revert hrel
  cases hw : E.awake v t
  · rw [Run.tick_of_asleep rho nd v t hw]
    exact fun _ => ⟨h₁, hseen, List.forall_mem_nil _⟩
  · rw [Run.tick_of_awake rho nd v t hw]
    exact held_run rho v _ ⟨_, nd.seen⟩ t h₁ hseen

theorem held_deliver (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object) (t : Time)
    (h : Held ok nd.st) (hseen : ∀ x ∈ nd.seen, AllParts ok x) (ho : AllParts ok o)
    (hrel : ∀ c ∈ (rho.deliver nd v o t).2, ok c) :
    Held ok (rho.deliver nd v o t).1.st ∧ (∀ x ∈ (rho.deliver nd v o t).1.seen, AllParts ok x) ∧
      ∀ c ∈ (rho.deliver nd v o t).2, AllParts ok c := by
  have ho' := List.forall_mem_singleton.mpr ho
  have h₁ : Held ok ((Pr ep E).process nd.st o (digests rho.hash o)) := by
    refine ⟨h.1, List.forall_mem_nil _, ?_, h.2.2.2⟩
    obtain ⟨hp, hi⟩ := List.forall_mem_append.mp h.2.2.1
    exact List.forall_mem_append.mpr ⟨hp, List.forall_mem_append.mpr
      ⟨hi, List.forall_mem_singleton.mpr ho⟩⟩
  revert hrel
  rw [Run.deliver_eq]
  exact held_run rho v _ ⟨_, nd.seen ++ [o]⟩ t h₁ (List.forall_mem_append.mpr ⟨hseen, ho'⟩)

theorem held_restore (k : Key (pubOf E)) (L : Local ep (pubOf E)) (t : Time) (h : Held ok L) :
    Held ok ((Pr ep E).restart k L t) :=
  ⟨h.1, h.2.1, List.forall_mem_nil _, List.forall_mem_nil _⟩

end HeldSteps

/-- An event leaves every other node unchanged. -/
theorem step_other [DecidableEq V] (w : V → Model.Node (Pr ep E))
    (e : Event V (Pr ep E).Object) {y : V} (hy : y ≠ e.node) : rho.step w e y = w y := by
  cases e <;> exact Function.update_of_ne hy _ _

end Engine

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
