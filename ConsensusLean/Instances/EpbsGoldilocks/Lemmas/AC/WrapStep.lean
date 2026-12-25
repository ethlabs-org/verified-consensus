module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

/-! # Block wrappers along the node's own steps

A node queues the forward of a block it accepts together with the wrapper it records in its map:
the same signed object, carrying its own wrapper of the parent and the processed object. Along
the protocol's steps, with the node's engine `seen` log `S` fixed, every object the node holds is
a part of an object of `S` (`InCl`), and every new wrapper is paired with a queued block forward
whose carried objects are parts of `S` or the wrappers of earlier block forwards (`WQ`). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-- `z` is a part of an object of `S`. -/
def InCl (S : List (Object p.n)) (z : Object p.n) : Prop := ∃ y ∈ S, Obj.Contains y z

theorem inCl_iff {S : List (Object p.n)} {z : Object p.n} :
    InCl S z ↔ ∃ y ∈ S, Obj.Contains y z := Iff.rfl

theorem InCl.of_mem {S : List (Object p.n)} {z : Object p.n} (h : z ∈ S) : InCl S z :=
  ⟨z, h, Obj.Contains.refl z⟩

theorem InCl.mono {S S' : List (Object p.n)} {z : Object p.n} (h : InCl S z) (hs : S ⊆ S') :
    InCl S' z := let ⟨y, hy, hc⟩ := h; ⟨y, hs hy, hc⟩

theorem InCl.part {S : List (Object p.n)} {z w : Object p.n} (h : InCl S z)
    (hw : Obj.Contains z w) : InCl S w := let ⟨y, hy, hc⟩ := h; ⟨y, hy, hc.trans hw⟩

/-- The signed wrapper of a block forward. -/
def wobj (k : Fin p.n) (f : Forward p.n) : Object p.n :=
  .mk (.signed k .localDuty) (.data (.forward f.1)) f.2.2

theorem wobj_eq (k : Fin p.n) (f : Forward p.n) :
    wobj k f = .mk (.signed k .localDuty) (.data (.forward f.1)) f.2.2 := by rfl

/-- Every block forward carries parts of `S` or the wrappers of earlier block forwards. -/
def FwdOrd (k : Fin p.n) (S : List (Object p.n)) (Fs : List (Forward p.n)) : Prop :=
  ∀ pre f post, Fs = pre ++ f :: post → f.2.1 = none →
    ∀ z ∈ f.2.2, InCl S z ∨ ∃ g ∈ pre, g.2.1 = none ∧ z = wobj k g

theorem fwdOrd_iff {k : Fin p.n} {S : List (Object p.n)} {Fs : List (Forward p.n)} :
    FwdOrd k S Fs ↔ ∀ pre f post, Fs = pre ++ f :: post → f.2.1 = none →
      ∀ z ∈ f.2.2, InCl S z ∨ ∃ g ∈ pre, g.2.1 = none ∧ z = wobj k g := Iff.rfl

theorem FwdOrd.mono {k : Fin p.n} {S S' : List (Object p.n)} {Fs : List (Forward p.n)}
    (h : FwdOrd k S Fs) (hs : S ⊆ S') : FwdOrd k S' Fs := fun pre f post he hf z hz =>
  (h pre f post he hf z hz).imp_left fun h => h.mono hs

theorem FwdOrd.snoc {k : Fin p.n} {S : List (Object p.n)} {Fs : List (Forward p.n)}
    (h : FwdOrd k S Fs) (x : Forward p.n)
    (hx : x.2.1 = none → ∀ z ∈ x.2.2, InCl S z ∨ ∃ g ∈ Fs, g.2.1 = none ∧ z = wobj k g) :
    FwdOrd k S (Fs ++ [x]) := by
  intro pre f post he hf z hz
  rcases List.eq_nil_or_concat post with rfl | ⟨post', y, rfl⟩
  · obtain ⟨rfl, hxf⟩ := List.append_inj' he rfl
    obtain rfl := List.singleton_inj.mp hxf
    exact hx hf z hz
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at he
    exact h pre f post' (List.append_inj' he rfl).1 hf z hz

theorem FwdOrd.append_some {k : Fin p.n} {S : List (Object p.n)} {Fs : List (Forward p.n)}
    (h : FwdOrd k S Fs) (G : List (Forward p.n)) (hG : ∀ g ∈ G, g.2.1 ≠ none) :
    FwdOrd k S (Fs ++ G) := by
  induction G using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton G x ih =>
    rw [← List.append_assoc]
    exact (ih fun g hg => hG g (List.mem_append_left _ hg)).snoc x fun hx =>
      absurd hx (hG x (List.mem_append_right _ List.mem_cons_self))

/-- **The wrapper invariant.** With engine log `S`, released list `R`, in-flight forwards `F`
and the wrapper map `W0` at the start of the event. -/
structure WQ (k : Fin p.n) (W0 : List (Nat × Object p.n)) (R S : List (Object p.n))
    (F : List (Forward p.n)) (L : Local ep p) : Prop where
  key : L.key = k
  seen : ∀ z ∈ L.seen, InCl S z
  queue : ∀ e ∈ L.pending ++ L.inbox, InCl S e.1
  base : ∀ e ∈ W0, InCl S e.2
  rel : ∀ c ∈ R, InCl S c
  wrap : ∀ e ∈ L.wrappers, e ∈ W0 ∨ e.2 ∈ R ∨
    ∃ f ∈ F ++ L.forwards, f.2.1 = none ∧ e.2 = wobj k f
  ord : FwdOrd k S (F ++ L.forwards)

variable {k : Fin p.n} {W0 : List (Nat × Object p.n)} {R S : List (Object p.n)}
  {F : List (Forward p.n)}

/-- Steps that keep the key, the wrappers and the forwards, and take seen and queued objects
from the node or from parts of `S`. -/
theorem WQ.keep {L U : Local ep p} (h : WQ k W0 R S F L) (hk : U.key = L.key)
    (hs : ∀ z ∈ U.seen, z ∈ L.seen ∨ InCl S z)
    (hq : ∀ e ∈ U.pending ++ U.inbox, e ∈ L.pending ++ L.inbox ∨ InCl S e.1)
    (hw : U.wrappers = L.wrappers) (hf : U.forwards = L.forwards) : WQ k W0 R S F U where
  key := hk.trans h.key
  seen z hz := (hs z hz).elim (h.seen z) id
  queue e he := (hq e he).elim (h.queue e) id
  base := h.base
  rel := h.rel
  wrap e he := by rw [hf]; exact h.wrap e (hw ▸ he)
  ord := by rw [hf]; exact h.ord

theorem WQ.same {L U : Local ep p} (h : WQ k W0 R S F L) (hk : U.key = L.key)
    (hs : U.seen = L.seen) (hp : U.pending = L.pending) (hi : U.inbox = L.inbox)
    (hw : U.wrappers = L.wrappers) (hf : U.forwards = L.forwards) : WQ k W0 R S F U :=
  h.keep hk (fun z hz => Or.inl (hs ▸ hz)) (fun e he => Or.inl (by rw [hp, hi] at he; exact he))
    hw hf

/-- The engine log and the released list grow. -/
theorem WQ.grow {L : Local ep p} {R' S' : List (Object p.n)} (h : WQ k W0 R S F L)
    (hs : S ⊆ S') (hr : R ⊆ R') (hr' : ∀ c ∈ R', InCl S' c) : WQ k W0 R' S' F L where
  key := h.key
  seen z hz := (h.seen z hz).mono hs
  queue e he := (h.queue e he).mono hs
  base e he := (h.base e he).mono hs
  rel := hr'
  wrap e he := (h.wrap e he).imp_right (Or.imp_left fun h => hr h)
  ord := h.ord.mono hs

/-- The wrapper and forward queues inside `publish`. -/
private def WPair (k : Fin p.n) (W0 : List (Nat × Object p.n)) (R S : List (Object p.n))
    (F : List (Forward p.n)) (W : List (Nat × Object p.n) × List (Forward p.n)) : Prop :=
  (∀ e ∈ W.1, e ∈ W0 ∨ e.2 ∈ R ∨ ∃ f ∈ F ++ W.2, f.2.1 = none ∧ e.2 = wobj k f) ∧
    FwdOrd k S (F ++ W.2)

private theorem wpair_queueAccepted {L : Local ep p} (hk : L.key = k) {o : Object p.n}
    (ho : InCl S o) (hb : ∀ e ∈ W0, InCl S e.2) (hr : ∀ c ∈ R, InCl S c)
    {W : List (Nat × Object p.n) × List (Forward p.n)} (h : WPair k W0 R S F W)
    (B : Beacon p.n) : WPair k W0 R S F (queueAccepted L o W B) := by
  classical
  obtain ⟨hw, hord⟩ := h
  -- the new entry carries `parts`, each a part of `S` or the wrapper of an earlier forward
  have add : ∀ parts : List (Object p.n), (∀ z ∈ parts, InCl S z ∨
      ∃ g ∈ F ++ W.2, g.2.1 = none ∧ z = wobj k g) →
      WPair k W0 R S F ((B.root, .mk (.signed L.key .localDuty) (.data (.forward L.time)) parts)
        :: W.1, W.2 ++ [(L.time, none, parts)]) := by
    intro parts hp
    refine ⟨fun e he => ?_, ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · refine Or.inr (Or.inr ⟨(L.time, none, parts), ?_, rfl, ?_⟩)
        · rw [← List.append_assoc]; exact List.mem_append_right _ List.mem_cons_self
        · rw [hk]; rfl
      · rcases hw e he with h | h | ⟨f, hf, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨f, ?_, h⟩)
          rw [← List.append_assoc]; exact List.mem_append_left _ hf
    · rw [← List.append_assoc]
      exact hord.snoc _ fun _ => hp
  -- a wrapper of the map is a part of `S` or the wrapper of a forward
  have wrapIn : ∀ e ∈ W.1, InCl S e.2 ∨ ∃ g ∈ F ++ W.2, g.2.1 = none ∧ e.2 = wobj k g :=
    fun e he => (hw e he).elim (fun h => Or.inl (hb e h))
      (Or.imp_left fun h => hr _ h)
  unfold queueAccepted
  dsimp only
  split
  · exact ⟨hw, hord⟩
  · rename_i q hq
    refine add _ fun z hz => ?_
    rcases List.mem_append.mp hz with hz | hz
    · -- the parent wrapper
      split at hq
      · cases hq
      · rename_i root _
        split at hq
        · cases hq; cases hz
        · obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.mp hq
          obtain ⟨x, hx⟩ := lookup_mem _ _ _ hw'
          obtain rfl := List.mem_singleton.mp hz
          exact wrapIn _ hx
    · rw [List.mem_singleton.mp hz]
      exact Or.inl ho

private theorem wpair_foldl {L : Local ep p} (hk : L.key = k) {o : Object p.n}
    (ho : InCl S o) (hb : ∀ e ∈ W0, InCl S e.2) (hr : ∀ c ∈ R, InCl S c)
    (l : List (Beacon p.n)) {W : List (Nat × Object p.n) × List (Forward p.n)}
    (h : WPair k W0 R S F W) : WPair k W0 R S F (l.foldl (queueAccepted L o) W) := by
  induction l generalizing W with
  | nil => exact h
  | cons B l ih => exact ih (wpair_queueAccepted hk ho hb hr h B)

/-- **A publication** pairs every new wrapper with a new block forward. -/
theorem WQ.publish {L : Local ep p} (h : WQ k W0 R S F L) (origin : Option (Object p.n))
    (ho : ∀ o, origin = some o → InCl S o)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    WQ k W0 R S F (publish L origin r) := by
  classical
  have hW : WPair k W0 R S F (origin.elim (L.wrappers, L.forwards) fun o =>
      (r.2.filterMap fun c => match c with
        | .fg (.block B true) => some B
        | _ => none).foldl (queueAccepted L o) (L.wrappers, L.forwards)) := by
    cases origin with
    | none => exact ⟨h.wrap, h.ord⟩
    | some o => exact wpair_foldl h.key (ho o rfl) h.base h.rel _ ⟨h.wrap, h.ord⟩
  obtain ⟨hw, hord⟩ := hW
  refine ⟨h.key, h.seen, h.queue, h.base, h.rel, fun e he => ?_, ?_⟩
  · rcases hw e he with h1 | h1 | ⟨f, hf, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · refine Or.inr (Or.inr ⟨f, ?_, h2⟩)
      change f ∈ F ++ (_ ++ _)
      rw [← List.append_assoc]; exact List.mem_append_left _ hf
  · change FwdOrd k S (F ++ (_ ++ _))
    rw [← List.append_assoc]
    refine hord.append_some _ fun g hg => ?_
    obtain ⟨m, -, hm⟩ := List.mem_filterMap.mp hg
    obtain ⟨o', -, rfl⟩ := Option.map_eq_some_iff.mp hm
    simp

/-- Every step of the node keeps the invariant if the objects it handles are parts of `S`. -/
private theorem wq_inv : DutyInv (ep := ep) (fun o _ => InCl S o) (WQ k W0 R S F) := by
  classical
  have sub {L : Local ep p} {pd} (hs : pd ⊆ L.pending) :
      ∀ e ∈ pd ++ L.inbox, e ∈ L.pending ++ L.inbox ∨ InCl S e.1 :=
    fun e he => .inl ((List.mem_append.mp he).elim (List.mem_append_left _ <| hs ·)
      (List.mem_append_right _))
  refine .of_queues (fun _ _ _ _ _ _ h => h.same rfl rfl rfl rfl rfl rfl)
    (fun ho _ hpd h => h.keep rfl (fun _ => .inl) (fun e he => ?_) rfl rfl)
    (fun _ _ h => h.keep rfl (fun _ => .inl) (sub List.erase_subset) rfl rfl)
    (fun ho hpd _ h => h.keep rfl (fun _ hz => (List.mem_cons.mp hz).elim (fun e => .inr (e ▸ ho))
      .inl) (sub hpd) rfl rfl) (fun _ _ h => h.same rfl rfl rfl rfl rfl rfl)
    (fun origin r ho h => h.publish origin (fun o hs => h.seen o (ho o hs)) r)
    (fun _ h => h.same rfl rfl rfl rfl rfl rfl)
    (fun h e he => h.queue e (List.mem_append_left _ he))
  rcases List.mem_append.mp he with he | he
  · exact ((hpd e).mp he).imp (List.mem_append_left _) fun he => by cases he; exact ho
  · exact .inl (List.mem_append_right _ he)

/-- Recording a released object adds it to the engine log and to the released list. -/
theorem WQ.record {L : Local ep p} (h : WQ k W0 R S F L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    WQ k W0 (R ++ [o]) (S ++ [o]) F (Family.recordOwn L o ds) := by
  have ho : InCl (S ++ [o]) o := .of_mem (List.mem_append_right _ List.mem_cons_self)
  exact wq_inv.recordOwn (h.grow (List.subset_append_left _ _) (List.subset_append_left _ _)
    (List.forall_mem_append.mpr ⟨fun x hx => (h.rel x hx).mono (List.subset_append_left _ _),
      List.forall_mem_singleton.mpr ho⟩)) ho

/-- The output of a draining act: the forwards move in flight. -/
theorem WQ.drain {U : Local ep p} (h : WQ k W0 R S [] U) :
    WQ k W0 R S U.forwards {U with outbox := [], forwards := []} where
  key := h.key
  seen := h.seen
  queue := h.queue
  base := h.base
  rel := h.rel
  wrap e he := by simpa using h.wrap e he
  ord := by simpa using h.ord

/-- The state whose outbox and forwards the duty sends, if the duty drains them. -/
noncomputable abbrev drainedState (L : Local ep p) : Duty → Option (Local ep p)
  | .receive t => some (L.inbox.foldl (fun u e => Family.process u e.1 e.2)
      { L with time := t, inbox := [] })
  | .tick t => some (Family.publish L none ((Goldilocks.Node.acCall L.key L.node t .tick).1,
      [(Goldilocks.Node.acCall L.key L.node t .tick).2]))
  | .release => some (Family.release L)
  | .retry => some (Family.retry L.pending.length L)
  | _ => none

theorem act_of_drained {L U : Local ep p} {d : Duty} (h : drainedState L d = some U) :
    act L d = ({ U with outbox := [], forwards := [] },
      U.outbox ++ U.forwards.map forwardCandidate) := by
  cases d <;> first | (cases h; done) | (obtain rfl := Option.some.inj h; rfl)

/-- **An act** drains a state with the invariant, or keeps the invariant. -/
theorem WQ.act {L : Local ep p} (h : WQ k W0 R S [] L) (d : Duty) :
    (∀ U, drainedState L d = some U → WQ k W0 R S [] U) ∧
      (drainedState L d = none → WQ k W0 R S [] (act L d).1) := by
  refine ⟨fun U hU => ?_, fun hd => wq_inv.ownDuty h ?_⟩
  · cases d with
    | tick t => exact Option.some.inj hU ▸ h.publish none nofun _
    | release => exact Option.some.inj hU ▸ wq_inv.release h
    | retry => exact Option.some.inj hU ▸ wq_inv.retry _ h
    | receive t =>
      exact Option.some.inj hU ▸ wq_inv.receive (h.keep rfl (fun _ => .inl)
        (fun e he => .inl (List.mem_append_left _ (by simpa using he))) rfl rfl) fun e he x hx =>
          (h.queue e (List.mem_append_right _ he)).part hx
    | _ => cases hU
  · cases d <;> first | (cases hd; done) | simp [OwnDuty]

end Consensus.EpbsGoldilocks.Family

end
