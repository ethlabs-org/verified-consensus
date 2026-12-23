module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Canonical.Events
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

/-! # The local log only holds objects the engine has seen

Every object in a node's `seen` log, deferred queue or inbox is in the closure of the
objects the engine released or delivered to it. So a candidate carrying part of `seen`
is always releasable. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

namespace Family

variable {ep : EpbsParams} {p : Model.Public}

/-- The objects of the local log, of the deferred queue and of the inbox satisfy `S`. -/
def KnownFrom (S : Wire.Object p.n → Prop) (L : Local ep p) : Prop :=
  (∀ x ∈ L.seen, S x) ∧ (∀ e ∈ L.pending, S e.1) ∧ ∀ e ∈ L.inbox, S e.1

variable {S : Wire.Object p.n → Prop}

/-- Every step of the node keeps the log known if the objects it handles are. -/
private theorem known_inv : DutyInv (ep := ep) (fun o _ => S o) (KnownFrom S) := by
  classical
  exact .of_queues (fun _ _ _ _ _ _ h => h)
    (fun ho _ hpd h => ⟨h.1, fun e he => ((hpd e).mp he).elim (h.2.1 e) (· ▸ ho), h.2.2⟩)
    (fun e _ h => ⟨h.1, fun x hx => h.2.1 x (List.mem_of_mem_erase hx), h.2.2⟩)
    (fun ho hpd _ h => ⟨List.forall_mem_cons.mpr ⟨ho, h.1⟩, fun e he => h.2.1 e (hpd he), h.2.2⟩)
    (fun _ _ h => h) (fun _ _ _ h => h) (fun _ h => h) fun h => h.2.1

theorem known_recordOwn {L : Local ep p} (h : KnownFrom S L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (ho : S o) : KnownFrom S (recordOwn L o ds) :=
  known_inv.recordOwn h ho

/-- Every duty keeps the log known, once the inbox objects' parts are known. -/
theorem known_act {L : Local ep p} (h : KnownFrom S L) (d : Duty)
    (hi : ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, S x) : KnownFrom S (act L d).1 :=
  known_inv.act_state (fun _ h => h) h d
    fun _ _ => ⟨⟨h.1, h.2.1, List.forall_mem_nil _⟩, hi⟩

end Family

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- Every object of a node's local log, deferred queue or inbox, with its parts, is in the
closure of what the engine released at it or delivered to it. -/
def SeenKnown (nd : Model.Node (protoOf (epbsFamily ep) r.1)) : Prop :=
  Family.KnownFrom (fun x => ∀ y ∈ x.parts, y ∈ closure nd.seen) nd.st

set_option linter.unusedSectionVars false in
private theorem parts_closed {seen : List (protoOf (epbsFamily ep) r.1).Object}
    {o : (protoOf (epbsFamily ep) r.1).Object} (ho : o ∈ closure seen) :
    ∀ y ∈ o.parts, y ∈ closure seen := by
  intro y hy
  obtain ⟨q, hq, hqo⟩ := (mem_closure_iff _ _).mp ho
  exact (mem_closure_iff _ _).mpr ⟨q, hq, Obj.Contains.trans hqo hy⟩

private theorem seenKnown_mono {nd nd' : Model.Node (protoOf (epbsFamily ep) r.1)}
    (h : SeenKnown r nd) (hs : nd'.st = nd.st) (hsub : ∀ o ∈ nd.seen, o ∈ nd'.seen) :
    SeenKnown r nd' := by
  have incl : ∀ o ∈ closure nd.seen, o ∈ closure nd'.seen := fun _ ho => closure_mono hsub ho
  unfold SeenKnown at *
  rw [hs]
  exact ⟨fun x hx y hy => incl _ (h.1 x hx y hy), fun e he y hy => incl _ (h.2.1 e he y hy),
    fun e he y hy => incl _ (h.2.2 e he y hy)⟩

private theorem seenKnown_releaseAll (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (cs : List (protoOf (epbsFamily ep) r.1).Object) (h : SeenKnown r nd) :
    SeenKnown r (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1 := by
  induction cs generalizing nd with
  | nil => exact h
  | cons c cs ih =>
    simp only [releaseAll]
    split
    · apply ih
      have h' : SeenKnown r ⟨nd.st, nd.seen ++ [c]⟩ :=
        seenKnown_mono r h rfl (fun _ ho => List.mem_append_left _ ho)
      exact Family.known_recordOwn h' c _
        (parts_closed r (mem_closure_of_mem (by simp)))
    · exact ih nd h

theorem seenKnown_runDuties (v : V) (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (ds : List Duty) (h : SeenKnown r nd) : SeenKnown r (r.2.runDuties v nd ds).1 := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    apply ih
    rw (config := {transparency := .default}) [r.2.dutyStep_eq]
    split
    · apply seenKnown_releaseAll r
      exact Family.known_act h d (fun e he x hx y hy => h.2.2 e he y (Obj.Contains.trans hx hy))
    · exact h

/-- A local log entry is in the closure of what the engine released or delivered. -/
theorem SeenKnown.seen_closure {nd : Model.Node (protoOf (epbsFamily ep) r.1)}
    (h : SeenKnown r nd) {x : Wire.Object (Fintype.card V)} (hx : x ∈ nd.st.seen) :
    x ∈ closure nd.seen :=
  h.1 x hx x (by rw [Obj.parts_eq]; exact List.mem_cons_self)

/-- The clock leaves the log, the deferred queue and the inbox alone. -/
theorem SeenKnown.clock {nd : Model.Node (protoOf (epbsFamily ep) r.1)} (h : SeenKnown r nd)
    (t : Time) (tx : List Tx) :
    SeenKnown r ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t tx, nd.seen⟩ := h

theorem seenKnown_atCut (v : V) (i : Nat) : SeenKnown r (r.2.stateBefore i v) := by
  induction i with
  | zero =>
    refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> cases h
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none,
        List.append_nil] using ih
    | some e =>
      rw (config := {transparency := .default}) [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          let nd := r.2.stateBefore i v
          let U : Model.Node (protoOf (epbsFamily ep) r.1) :=
            ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
          have hU : SeenKnown r U := ih
          cases h : r.1.awake v t
          · rw (config := {transparency := .default}) [r.2.tick_of_asleep nd v t h]
            exact hU
          · rw (config := {transparency := .default}) [r.2.tick_of_awake nd v t h]
            exact seenKnown_releaseAll r v _ _ (seenKnown_runDuties r v U _ hU)
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          let nd := r.2.stateBefore i v
          let U : Model.Node (protoOf (epbsFamily ep) r.1) :=
            ⟨(protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
          have h' : SeenKnown r ⟨nd.st, nd.seen ++ [o]⟩ :=
            seenKnown_mono r ih rfl (fun _ ho => List.mem_append_left _ ho)
          have hU : SeenKnown r U := by
            unfold SeenKnown Family.KnownFrom at h' ⊢
            refine ⟨h'.1, h'.2.1, ?_⟩
            intro e he
            rcases List.mem_append.mp he with he | he
            · exact h'.2.2 e he
            · obtain rfl := List.mem_singleton.mp he
              exact parts_closed r (mem_closure_of_mem
                (List.mem_append_right nd.seen (List.mem_singleton_self o)))
          rw (config := {transparency := .default}) [r.2.deliver_eq nd v o t]
          exact seenKnown_releaseAll r v _ _ (seenKnown_runDuties r v U _ hU)
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          refine ⟨ih.1, fun _ h => ?_, fun _ h => ?_⟩ <;> cases h
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih

end Consensus.EpbsGoldilocks

end
