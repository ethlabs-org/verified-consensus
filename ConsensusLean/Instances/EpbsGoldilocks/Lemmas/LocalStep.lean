module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Pending

public section

/-! # What handling can do to the queues of an ePBS node

Whatever a node handles, and in whatever order, its seen objects, its relay list, its wrappers and
its three queues (deferred objects, outbox, forwards) change only by the steps of `LocalStep`. An
invariant that every step keeps (`LocalInv`) is kept by the handlers and by the duties.

A proof that uses `LocalInv` does not mention when an object is relayed, deferred, retried or
published. `NodeStep` says the same of the node's stores and `LogStep` of its call log. -/

namespace Consensus.EpbsGoldilocks

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

open Classical in
/-- **One step of the local state.** `Ok` holds of every object that a step defers or takes. -/
inductive LocalStep (Ok : Object p.n → Prop) : Local ep p → Local ep p → Prop
  /-- A change outside `seen`, the relay list, the wrappers and the queues. -/
  | quiet (L) (node certificates reservations released offered releaseChecks) :
      LocalStep Ok L {L with node, certificates, reservations, released, offered, releaseChecks}
  /-- An object with a missing dependency is deferred. -/
  | defer (L) (o ds pd) (ho : Ok o) (h : ¬ Dropped L o)
      (hpd : ∀ e, e ∈ pd ↔ e ∈ L.pending ∨ e = (o, ds)) : LocalStep Ok L {L with pending := pd}
  /-- A deferred object leaves its queue unhandled: it is known, a wrapper, or of a future slot. -/
  | drop (L) (e) (h : Dropped L e.1) : LocalStep Ok L {L with pending := L.pending.erase e}
  /-- An object is marked seen. It may come from the queue. -/
  | take (L) (o pd) (ho : Ok o) (h : ¬ Dropped L o) (hpd : pd ⊆ L.pending)
      (keep : ∀ e ∈ L.pending, e ∈ pd ∨ e.1 = o) :
      LocalStep Ok L {L with seen := o :: L.seen, pending := pd}
  /-- A seen object may be relayed. -/
  | relay (L) (o) (r : Relayed L o) (ho : o ∈ L.seen) : LocalStep Ok L {L with relay := r}
  /-- A call's emissions are queued, and wrappers of the seen object that caused it. -/
  | publish (L) (origin r) (h : ∀ o, origin = some o → o ∈ L.seen) :
      LocalStep Ok L (publish L origin r)
  /-- An own envelope is queued. -/
  | envelope (L) (e : Envelope p.n) :
      LocalStep Ok L {L with outbox := L.outbox ++ [(.data (.ac (.envelope e)), [])]}

/-- Every step keeps `I`, and `I` gives `Ok` for the deferred objects. -/
structure LocalInv (Ok : Object p.n → Prop) (I : Local ep p → Prop) : Prop where
  step : ∀ {L U}, LocalStep Ok L U → I L → I U
  pending : ∀ {L}, I L → ∀ e ∈ L.pending, Ok e.1

namespace LocalInv

variable {Ok : Object p.n → Prop} {I : Local ep p → Prop}

theorem and {I' : Local ep p → Prop} (h : LocalInv Ok I) (h' : LocalInv Ok I') :
    LocalInv Ok fun L => I L ∧ I' L :=
  ⟨fun s hL => ⟨h.step s hL.1, h'.step s hL.2⟩, fun hL => h.pending hL.1⟩

/-- `o` is handled at `L`, or at `L` without the entry of `o` that a retry takes. -/
private theorem handle (h : LocalInv Ok I) {L : Local ep p} (hL : I L) {o : Object p.n} (ho : Ok o)
    (ds : List (Item p.n × Nat)) (pd : List (Object p.n × List (Item p.n × Nat)))
    (hpd : pd ⊆ L.pending) (keep : ∀ e ∈ L.pending, e ∈ pd ∨ e.1 = o)
    (drop : Dropped L o → I {L with pending := pd})
    (defer : ¬ Dropped L o → missingDependency {L with pending := pd} o → ∀ pd',
      (∀ e, e ∈ pd' ↔ e ∈ pd ∨ e = (o, ds)) → I {L with pending := pd'}) :
    I (Family.ingest {L with pending := pd} o ds) := by
  have hN (hp : Passed {L with pending := pd} o) : ¬ Dropped L o :=
    fun hd => hd.elim hp.wrapper (·.elim hp.fresh hp.slot)
  have hS (hp : Passed {L with pending := pd} o) : I {L with seen := o :: L.seen, pending := pd} :=
    h.step (.take L o pd ho (hN hp) hpd keep) hL
  have hR (hp : Passed {L with pending := pd} o) (r : Relayed L o) :
      I {L with seen := o :: L.seen, pending := pd, relay := r} :=
    h.step (.relay {L with seen := o :: L.seen, pending := pd} o r List.mem_cons_self) (hS hp)
  have mem : ∀ x, some o = some x → x ∈ o :: L.seen := fun _ hx => by
    cases hx; exact List.mem_cons_self
  rw [← CallLog.ingestLog_state _ o ds .restart]
  refine CallLog.ingestLog_cases (Q := fun U _ => I U) drop defer (fun hp => hR hp.toPassed)
    (fun hp m _ _ _ r => h.step (.publish _ (some o) _ mem) (hR hp r))
    (fun hp a _ _ _ _ r => h.step (.quiet _ _ _ _ _ _ _) (hR hp r)) (fun hp B d _ _ r c v => ?_)
  let S : Local ep p := declared {L with seen := o :: L.seen, pending := pd} d
  let U := Family.publish S (some o) (Goldilocks.Node.onBlock S.key S.node S.time B)
  have hU : I U := h.step (.publish S (some o) _ mem) (h.step (.quiet _ _ _ _ _ _ _) (hS hp))
  exact h.step (.quiet {U with relay := r} U.node c v U.released U.offered U.releaseChecks)
    (h.step (.relay U o r List.mem_cons_self) hU)

theorem ingest (h : LocalInv Ok I) {L : Local ep p} (hL : I L) {o : Object p.n} (ho : Ok o)
    (ds : List (Item p.n × Nat)) : I (Family.ingest L o ds) :=
  h.handle hL ho ds L.pending (List.Subset.refl _) (fun _ he => .inl he) (fun _ => hL)
    fun hd _ pd hpd => h.step (.defer L o ds pd ho hd hpd) hL

theorem release (h : LocalInv Ok I) {L : Local ep p} (hL : I L) : I (Family.release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h.step (.quiet _ _ _ _ _ _ _) hL
  · exact h.step (.quiet {L with outbox := _} _ _ _ _ _ _) (h.step (.envelope L _) hL)

theorem retry (h : LocalInv Ok I) (n : Nat) {L : Local ep p} (hL : I L) :
    I (Family.retry n L) := by
  classical
  induction n generalizing L with
  | zero => exact hL
  | succ n ih =>
    unfold Family.retry
    split
    · exact hL
    · rename_i e he
      have hm : ¬ missingDependency L e.1 := by simpa using List.find?_some he
      refine ih (h.release (h.handle hL (h.pending hL e (List.mem_of_find?_eq_some he)) e.2 _
        List.erase_subset (fun x hx => ?_) (fun hd => h.step (.drop L e hd) hL)
        fun _ hm' => (hm ((missingDependency_pending L _ e.1).mp hm')).elim))
      by_cases hxe : x = e
      · exact .inr (hxe ▸ rfl)
      · exact .inl ((List.mem_erase_of_ne hxe).mpr hx)

theorem note (h : LocalInv Ok I) {L : Local ep p} (hL : I L) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) : I (noteProposals L os ds) :=
  h.step (.quiet L _ _ _ _ _ _) hL

theorem process (h : LocalInv Ok I) {L : Local ep p} (hL : I L) {o : Object p.n}
    (ho : ∀ x ∈ o.parts, Ok x) (ds : List (Item p.n × Nat)) : I (Family.process L o ds) := by
  unfold Family.process
  exact List.foldlRecOn (motive := I) _ _ (h.note hL o.parts ds)
    fun _ hU x hx => h.retry _ (h.release (h.ingest hU (ho x (List.mem_reverse.mp hx)) ds))

/-- **Recording an own object keeps the invariant.** -/
theorem recordOwn (h : LocalInv Ok I) {L : Local ep p} (hL : I L) {o : Object p.n} (ho : Ok o)
    (ds : List (Item p.n × Nat)) : I (Family.recordOwn L o ds) :=
  recordOwn_ind (h.ingest (h.note hL [o] ds) ho ds) (fun _ => h.release) fun n _ => h.retry n

/-- The objects of the inbox are processed at the clock of the receive duty. -/
theorem receive (h : LocalInv Ok I) {L : Local ep p}
    {inbox : List (Object p.n × List (Item p.n × Nat))} (hL : I L)
    (ho : ∀ e ∈ inbox, ∀ x ∈ e.1.parts, Ok x) :
    I (inbox.foldl (fun u e => Family.process u e.1 e.2) L) :=
  List.foldlRecOn (motive := I) _ _ hL fun _ hU e he => h.process hU (ho e he) e.2

/-- The duties that handle no object and drain no queue. -/
abbrev OwnDuty (d : Duty) : Prop := (∃ s, d = .propose s) ∨ (∃ s, d = .offer s) ∨ d = .attest

theorem own (h : LocalInv Ok I) {L : Local ep p} (hL : I L) {d : Duty} (hd : OwnDuty d) :
    I (Family.act L d).1 := by
  classical
  rcases hd with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl <;> unfold Family.act <;> dsimp only <;> repeat' split
  all_goals first | exact hL | exact h.step (.quiet L _ _ _ _ _ _) hL

/-- What an offer or an attestation duty sends carries nothing. -/
theorem own_carried {L : Local ep p} {d : Duty} (hd : (∃ s, d = .offer s) ∨ d = .attest) :
    ∀ c ∈ (Family.act L d).2, c.2 = [] := by
  classical
  rcases hd with ⟨s, rfl⟩ | rfl <;> unfold Family.act <;> dsimp only <;> repeat' split
  all_goals simp

/-- **A duty** drains the outbox and the forwards of a state with the invariant, or it handles no
object and keeps the invariant. A receive duty first sets the clock and takes the inbox. -/
theorem act (h : LocalInv Ok I) {L : Local ep p} (hL : I L) (d : Duty)
    (start : ∀ t, d = .receive t →
      I {L with time := t, inbox := []} ∧ ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, Ok x) :
    (∃ U, I U ∧ Family.act L d =
      ({U with outbox := [], forwards := []}, U.outbox ++ U.forwards.map forwardCandidate)) ∨
      OwnDuty d ∧ I (Family.act L d).1 := by
  cases d with
  | retry => exact .inl ⟨_, h.retry _ hL, rfl⟩
  | receive t =>
    obtain ⟨h₀, ho⟩ := start t rfl
    exact .inl ⟨_, h.receive h₀ ho, rfl⟩
  | tick t => exact .inl ⟨_, h.step (.publish L none _ nofun) hL, rfl⟩
  | release => exact .inl ⟨_, h.release hL, rfl⟩
  | propose s => exact .inr ⟨.inl ⟨s, rfl⟩, h.own hL (.inl ⟨s, rfl⟩)⟩
  | offer s => exact .inr ⟨.inr (.inl ⟨s, rfl⟩), h.own hL (.inr (.inl ⟨s, rfl⟩))⟩
  | attest => exact .inr ⟨.inr (.inr rfl), h.own hL (.inr (.inr rfl))⟩

/-- The same for an invariant that draining keeps. -/
theorem act_state (h : LocalInv Ok I) (drain : ∀ U, I U → I {U with outbox := [], forwards := []})
    {L : Local ep p} (hL : I L) (d : Duty) (start : ∀ t, d = .receive t →
      I {L with time := t, inbox := []} ∧ ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, Ok x) :
    I (Family.act L d).1 := by
  rcases h.act hL d start with ⟨U, hU, he⟩ | ⟨_, hU⟩
  · rw [he]; exact drain U hU
  · exact hU

end LocalInv

end Consensus.EpbsGoldilocks

end
