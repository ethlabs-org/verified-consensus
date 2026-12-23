module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Pending

public section

/-! # The steps of an ePBS node

Whatever a node handles, and in whatever order, its local state changes only by the steps of
`LocalStep` (handling) and `OwnStep` (its own duties). An invariant that every step keeps
(`LocalInv`, `DutyInv`) is kept by the handlers and by the duties, and with a few updates of the
engine (`RunInv`) it holds at every cut of a run (`RunInv.stateBefore`).

A proof that uses these steps does not mention when an object is relayed, deferred, retried or
recorded. `NodeStep` projects the steps to the node's stores, and `LogStep` to its call log. -/

namespace Consensus.EpbsGoldilocks

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

open Classical in
/-- **One step of handling objects.** `Ok` holds of every object that a step defers or takes, with
the digests it comes with. -/
inductive LocalStep (Ok : Object p.n → List (Item p.n × Nat) → Prop) :
    Local ep p → Local ep p → Prop
  /-- A change of the payment and release records only. -/
  | quiet (L) (certificates reservations released offered releaseChecks) :
      LocalStep Ok L {L with certificates, reservations, released, offered, releaseChecks}
  /-- Proposal receipts are noted without a call. -/
  | receipts (L) (r : List (Nat × Nat)) :
      LocalStep Ok L {L with node := {L.node with ac := {L.node.ac with proposalReceipts := r}}}
  /-- An object with a missing dependency is deferred. -/
  | defer (L) (o ds pd) (ho : Ok o ds) (h : ¬ Dropped L o)
      (hpd : ∀ e, e ∈ pd ↔ e ∈ L.pending ∨ e = (o, ds)) : LocalStep Ok L {L with pending := pd}
  /-- A deferred object leaves its queue unhandled: it is known, a wrapper, or of a future slot. -/
  | drop (L) (e) (h : Dropped L e.1) : LocalStep Ok L {L with pending := L.pending.erase e}
  /-- An object is marked seen. It may come from the queue. -/
  | take (L) (o ds pd) (ho : Ok o ds) (h : ¬ Dropped L o) (hpd : pd ⊆ L.pending)
      (keep : ∀ e ∈ L.pending, e ∈ pd ∨ e.1 = o) :
      LocalStep Ok L {L with seen := o :: L.seen, pending := pd}
  /-- A seen object may be relayed. -/
  | relay (L) (o) (r : Relayed L o) (ho : o ∈ L.seen) : LocalStep Ok L {L with relay := r}
  /-- The call of a message, which a seen object carries unless it has no origin. -/
  | message (L) (origin : Option (Object p.n)) (m : Message p.n)
      (h : ∀ o, origin = some o →
        o ∈ L.seen ∧ o.msg = .data (.ac m) ∧ authentic o m ∧ o.carried = []) :
      LocalStep Ok L (publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m))
  /-- The call of the attestation of a seen object. -/
  | attestation (L) (o a) (ho : o ∈ L.seen) (hm : o.msg = .data (.fg a))
      (ha : o.auth = .signed a.val .fg) (hw : a.WellFormed) (hc : o.carried = []) :
      LocalStep Ok L {L with node := {L.node with fg := L.node.fg.onAttestation a}}
  /-- The call of the block of a seen object, whose declaration is installed first. -/
  | block (L) (o ds B d) (ho : o ∈ L.seen) (hds : Ok o ds) (hB : Carries L o ds B d)
      (hr : ¬ missingDependency L o) (hs : ¬ (params L).slot L.time < B.slot) :
      LocalStep Ok L (publish (declared L d) (some o)
        (Goldilocks.Node.onBlock L.key (declared L d).node L.time B))
  /-- An own envelope is queued. -/
  | envelope (L) (e : Envelope p.n) :
      LocalStep Ok L {L with outbox := L.outbox ++ [(.data (.ac (.envelope e)), [])]}

/-- **One step of an own duty.** -/
inductive OwnStep : Local ep p → Local ep p → Prop
  | tick (L) (t : Time) : OwnStep L (publish L none
      ((Goldilocks.Node.acCall L.key L.node t .tick).1,
        [(Goldilocks.Node.acCall L.key L.node t .tick).2]))
  | proposal (L) : OwnStep L {L with node := (Goldilocks.Node.acProposal L.node L.time).1}
  | toFG (L) : OwnStep L {L with node := (Goldilocks.Node.acToFG L.node L.time).1}
  | record (L) (r : Goldilocks.FG.Record) : OwnStep L {L with node := {L.node with record := r}}
  | offer (L) (l : List (Bid p.n × Nat)) : OwnStep L {L with offered := l}

/-- Every step of handling keeps `I`, and `I` gives `Ok` for the deferred objects. -/
structure LocalInv (Ok : Object p.n → List (Item p.n × Nat) → Prop) (I : Local ep p → Prop) :
    Prop where
  step : ∀ {L U}, LocalStep Ok L U → I L → I U
  pending : ∀ {L}, I L → ∀ e ∈ L.pending, Ok e.1 e.2

/-- No condition on the handled objects. -/
abbrev AnyObj (_ : Object p.n) (_ : List (Item p.n × Nat)) : Prop := True

namespace LocalInv

variable {Ok : Object p.n → List (Item p.n × Nat) → Prop} {I : Local ep p → Prop}

theorem and {I' : Local ep p → Prop} (h : LocalInv Ok I) (h' : LocalInv Ok I') :
    LocalInv Ok fun L => I L ∧ I' L :=
  ⟨fun s hL => ⟨h.step s hL.1, h'.step s hL.2⟩, fun hL => h.pending hL.1⟩

private theorem missingDependency_queues (L : Local ep p) (q q') (l) (o : Object p.n) :
    missingDependency {L with pending := q, seen := l} o ↔
      missingDependency {L with pending := q'} o := by
  unfold missingDependency
  constructor <;> rintro ⟨i, hi, hm⟩ <;> refine ⟨i, hi, ?_⟩ <;> revert hm <;>
    cases L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) <;> exact id

/-- `o` is handled at `L`, or at `L` without the entry of `o` that a retry takes. -/
private theorem handle (h : LocalInv Ok I) {L : Local ep p} (hL : I L) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (ho : Ok o ds) (pd : List (Object p.n × List (Item p.n × Nat)))
    (hpd : pd ⊆ L.pending) (keep : ∀ e ∈ L.pending, e ∈ pd ∨ e.1 = o)
    (drop : Dropped L o → I {L with pending := pd})
    (defer : ¬ Dropped L o → missingDependency {L with pending := pd} o → ∀ pd',
      (∀ e, e ∈ pd' ↔ e ∈ pd ∨ e = (o, ds)) → I {L with pending := pd'}) :
    I (Family.ingest {L with pending := pd} o ds) := by
  let S : Local ep p := {L with seen := o :: L.seen, pending := pd}
  have hS (hp : Passed {L with pending := pd} o) : I S :=
    h.step (.take L o ds pd ho (fun hd => hd.elim hp.wrapper (·.elim hp.fresh hp.slot)) hpd keep) hL
  have hR (hp : Passed {L with pending := pd} o) (r : Relayed L o) : I {S with relay := r} :=
    h.step (.relay S o r List.mem_cons_self) (hS hp)
  have ho' : o ∈ S.seen := List.mem_cons_self
  rw [← CallLog.ingestLog_state _ o ds .restart]
  refine CallLog.ingestLog_cases (Q := fun U _ => I U) drop defer (fun hp => hR hp.toPassed)
    (fun hp m hm ha hc r =>
      h.step (.message {S with relay := r} (some o) m fun _ he => ?_) (hR hp r))
    (fun hp a hm ha hw hc r =>
      h.step (.attestation {S with relay := r} o a ho' hm ha hw hc) (hR hp r))
    (fun hp B d hB hs r c v => ?_)
  · cases he; exact ⟨ho', hm, ha, hc⟩
  · let U := Family.publish (declared S d) (some o)
      (Goldilocks.Node.onBlock L.key (declared S d).node L.time B)
    have hU : I U := h.step (.block S o ds B d ho' ho hB
      (fun hm => hp.ready ((missingDependency_queues L _ _ _ o).mp hm)) hs) (hS hp)
    exact h.step (.quiet {U with relay := r} c v U.released U.offered U.releaseChecks)
      (h.step (.relay U o r ho') hU)

theorem ingest (h : LocalInv Ok I) {L : Local ep p} (hL : I L) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (ho : Ok o ds) : I (Family.ingest L o ds) :=
  h.handle hL ho L.pending (List.Subset.refl _) (fun _ he => .inl he) (fun _ => hL)
    fun hd _ pd hpd => h.step (.defer L o ds pd ho hd hpd) hL

theorem release (h : LocalInv Ok I) {L : Local ep p} (hL : I L) : I (Family.release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h.step (.quiet L _ _ _ _ _) hL
  · exact h.step (.quiet {L with outbox := _} _ _ _ _ _) (h.step (.envelope L _) hL)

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
      refine ih (h.release (h.handle hL (h.pending hL e (List.mem_of_find?_eq_some he)) _
        List.erase_subset (fun x hx => ?_) (fun hd => h.step (.drop L e hd) hL)
        fun _ hm' => (hm ((missingDependency_pending L _ e.1).mp hm')).elim))
      by_cases hxe : x = e
      · exact .inr (hxe ▸ rfl)
      · exact .inl ((List.mem_erase_of_ne hxe).mpr hx)

theorem note (h : LocalInv Ok I) {L : Local ep p} (hL : I L) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) : I (noteProposals L os ds) := h.step (.receipts L _) hL

theorem process (h : LocalInv Ok I) {L : Local ep p} (hL : I L) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (ho : ∀ x ∈ o.parts, Ok x ds) : I (Family.process L o ds) := by
  unfold Family.process
  exact List.foldlRecOn (motive := I) _ _ (h.note hL o.parts ds)
    fun _ hU x hx => h.retry _ (h.release (h.ingest hU (ho x (List.mem_reverse.mp hx))))

/-- **Recording an own object keeps the invariant.** -/
theorem recordOwn (h : LocalInv Ok I) {L : Local ep p} (hL : I L) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (ho : Ok o ds) : I (Family.recordOwn L o ds) :=
  recordOwn_ind (h.ingest (h.note hL [o] ds) ho) (fun _ => h.release) fun n _ => h.retry n

/-- The objects of the inbox are processed at the clock of the receive duty. -/
theorem receive (h : LocalInv Ok I) {L : Local ep p}
    {inbox : List (Object p.n × List (Item p.n × Nat))} (hL : I L)
    (ho : ∀ e ∈ inbox, ∀ x ∈ e.1.parts, Ok x e.2) :
    I (inbox.foldl (fun u e => Family.process u e.1 e.2) L) :=
  List.foldlRecOn (motive := I) _ _ hL fun _ hU e he => h.process hU (ho e he)

end LocalInv

/-- The duties that handle no object and drain no queue. -/
abbrev OwnDuty (d : Duty) : Prop := (∃ s, d = .propose s) ∨ (∃ s, d = .offer s) ∨ d = .attest

/-- What an offer or an attestation duty sends carries nothing. -/
theorem own_carried {L : Local ep p} {d : Duty} (hd : (∃ s, d = .offer s) ∨ d = .attest) :
    ∀ c ∈ (Family.act L d).2, c.2 = [] := by
  classical
  rcases hd with ⟨s, rfl⟩ | rfl <;> unfold Family.act <;> dsimp only <;> repeat' split
  all_goals simp

/-- An invariant that the steps of the own duties keep too. -/
structure DutyInv (Ok : Object p.n → List (Item p.n × Nat) → Prop) (I : Local ep p → Prop) : Prop
    extends LocalInv Ok I where
  own : ∀ {L U}, OwnStep L U → I L → I U

namespace DutyInv

variable {Ok : Object p.n → List (Item p.n × Nat) → Prop} {I : Local ep p → Prop}

theorem ownDuty (h : DutyInv Ok I) {L : Local ep p} (hL : I L) {d : Duty} (hd : OwnDuty d) :
    I (Family.act L d).1 := by
  classical
  have hP := h.own (.proposal L) hL
  have hF := h.own (.toFG L) hL
  rcases hd with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl <;> unfold Family.act <;> dsimp only <;> repeat' split
  all_goals first
    | exact hL | exact hP | exact hF | exact h.own (.offer L _) hL | exact h.own (.record _ _) hF

/-- **A duty** drains the outbox and the forwards of a state with the invariant, or it handles no
object and keeps the invariant. A receive duty first sets the clock and takes the inbox. -/
theorem act (h : DutyInv Ok I) {L : Local ep p} (hL : I L) (d : Duty)
    (start : ∀ t, d = .receive t →
      I {L with time := t, inbox := []} ∧ ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, Ok x e.2) :
    (∃ U, I U ∧ Family.act L d =
      ({U with outbox := [], forwards := []}, U.outbox ++ U.forwards.map forwardCandidate)) ∨
      OwnDuty d ∧ I (Family.act L d).1 := by
  cases d with
  | retry => exact .inl ⟨_, h.retry _ hL, rfl⟩
  | receive t =>
    obtain ⟨h₀, ho⟩ := start t rfl
    exact .inl ⟨_, h.receive h₀ ho, rfl⟩
  | tick t => exact .inl ⟨_, h.own (.tick L t) hL, rfl⟩
  | release => exact .inl ⟨_, h.release hL, rfl⟩
  | propose s => exact .inr ⟨.inl ⟨s, rfl⟩, h.ownDuty hL (.inl ⟨s, rfl⟩)⟩
  | offer s => exact .inr ⟨.inr (.inl ⟨s, rfl⟩), h.ownDuty hL (.inr (.inl ⟨s, rfl⟩))⟩
  | attest => exact .inr ⟨.inr (.inr rfl), h.ownDuty hL (.inr (.inr rfl))⟩

/-- The same for an invariant that draining keeps. -/
theorem act_state (h : DutyInv Ok I) (drain : ∀ U, I U → I {U with outbox := [], forwards := []})
    {L : Local ep p} (hL : I L) (d : Duty) (start : ∀ t, d = .receive t →
      I {L with time := t, inbox := []} ∧ ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, Ok x e.2) :
    I (Family.act L d).1 := by
  rcases h.act hL d start with ⟨U, hU, he⟩ | ⟨_, hU⟩
  · rw [he]; exact drain U hU
  · exact hU

end DutyInv

/-- **An invariant of the queues**, which ignores the stores and the payment and release records.
Only a publication couples them: it queues what the calls `r` emit, whatever they are. -/
theorem DutyInv.of_queues {Ok : Object p.n → List (Item p.n × Nat) → Prop} {I : Local ep p → Prop}
    (records : ∀ {L} node certificates reservations released offered releaseChecks, I L →
      I {L with node, certificates, reservations, released, offered, releaseChecks})
    (defer : ∀ {L o ds pd}, Ok o ds → ¬ Dropped L o →
      (∀ e, e ∈ pd ↔ e ∈ L.pending ∨ e = (o, ds)) → I L → I {L with pending := pd})
    (drop : ∀ {L} e, Dropped L e.1 → I L →
      I (open Classical in {L with pending := L.pending.erase e}))
    (take : ∀ {L o ds pd}, Ok o ds → pd ⊆ L.pending → (∀ e ∈ L.pending, e ∈ pd ∨ e.1 = o) → I L →
      I {L with seen := o :: L.seen, pending := pd})
    (relay : ∀ {L o} (r : Relayed L o), o ∈ L.seen → I L → I {L with relay := r})
    (publish : ∀ {L} origin r, (∀ o, origin = some o → o ∈ L.seen) → I L → I (publish L origin r))
    (envelope : ∀ {L} (e : Envelope p.n), I L →
      I {L with outbox := L.outbox ++ [(.data (.ac (.envelope e)), [])]})
    (pending : ∀ {L}, I L → ∀ e ∈ L.pending, Ok e.1 e.2) : DutyInv Ok I where
  step {L _} s hL := by
    have node (st) : I {L with node := st} := records st _ _ _ _ _ hL
    cases s with
    | quiet => exact records _ _ _ _ _ _ hL
    | receipts | attestation => exact node _
    | defer o ds pd ho h hpd => exact defer ho h hpd hL
    | drop e h => exact drop e h hL
    | take o ds pd ho h hpd keep => exact take ho hpd keep hL
    | relay o r ho => exact relay r ho hL
    | message origin m h => exact publish origin _ (fun o ho => (h o ho).1) hL
    | block o ds B d ho =>
      exact publish (L := declared L d) (some o) _ (fun _ he => by cases he; exact ho) (node _)
    | envelope e => exact envelope e hL
  pending := pending
  own {L _} s hL := by
    have node (st) : I {L with node := st} := records st _ _ _ _ _ hL
    cases s with
    | tick t => exact publish none _ nofun hL
    | proposal | toFG | record => exact node _
    | offer => exact records _ _ _ _ _ _ hL

/-- An invariant that the engine's updates keep too: draining the queues, starting a receive duty, a
tick or a delivery, and a restart. `Ok` holds of the parts of an object with its own digests. -/
structure RunInv {V : Type} [Fintype V] {E : Env V} (rho : Model.Run (epbsFamily ep) E) (v : V)
    (Ok : Object (Model.pubOf E).n → List (Item (Model.pubOf E).n × Nat) → Prop)
    (I : Local ep (Model.pubOf E) → Prop) : Prop extends DutyInv Ok I where
  digests : ∀ o : (Model.protoOf (epbsFamily ep) E).Object, ∀ x ∈ o.parts,
    Ok x (Model.digests rho.hash o)
  inbox : ∀ {L}, I L → ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, Ok x e.2
  drain : ∀ {L}, I L → I {L with outbox := [], forwards := []}
  receive_start : ∀ {L} t, I L → I {L with time := t, inbox := []}
  clock : ∀ {L} t tx, I L → I ((Model.protoOf (epbsFamily ep) E).clock L t tx)
  deliver : ∀ {L} o, I L →
    I ((Model.protoOf (epbsFamily ep) E).process L o (Model.digests rho.hash o))
  restart : ∀ {L} t, I L → I ((Model.protoOf (epbsFamily ep) E).restart (rho.ownKey v) L t)

namespace RunInv

variable {V : Type} [Fintype V] {E : Env V} {rho : Model.Run (epbsFamily ep) E} {v : V}
  {Ok : Object (Model.pubOf E).n → List (Item (Model.pubOf E).n × Nat) → Prop}
  {I : Local ep (Model.pubOf E) → Prop}

theorem releaseAll (h : RunInv rho v Ok I) (k) (cs : List (Model.protoOf (epbsFamily ep) E).Object)
    {nd : Model.Node (Model.protoOf (epbsFamily ep) E)} (hI : I nd.st) :
    I (Model.releaseAll _ rho.hash k nd cs).1.st := by
  induction cs generalizing nd with
  | nil => exact hI
  | cons c cs ih =>
    unfold Model.releaseAll
    split
    · exact ih (h.recordOwn hI (h.digests c c (by cases c; exact List.mem_cons_self)))
    · exact ih hI

theorem runDuties (h : RunInv rho v Ok I) (ds : List (Model.protoOf (epbsFamily ep) E).Duty)
    {nd : Model.Node (Model.protoOf (epbsFamily ep) E)} (hI : I nd.st) :
    I (rho.runDuties v nd ds).1.st := by
  induction ds generalizing nd with
  | nil => exact hI
  | cons d ds ih =>
    rw [Model.Run.runDuties_cons]
    refine ih ?_
    rw [Model.Run.dutyStep_eq]
    split
    · exact h.releaseAll _ _ (nd := ⟨_, nd.seen⟩) (h.act_state (fun _ => h.drain) hI d
        fun t _ => ⟨h.receive_start t hI, h.inbox hI⟩)
    · exact hI

theorem tick (h : RunInv rho v Ok I) (t : Time)
    {nd : Model.Node (Model.protoOf (epbsFamily ep) E)} (hI : I nd.st) :
    I (rho.tick nd v t).1.st := by
  have hc := h.clock t (Model.mempool rho.inbox v t) hI
  cases hw : E.awake v t
  · rw [rho.tick_of_asleep nd v t hw]
    exact hc
  · rw [rho.tick_of_awake nd v t hw]
    exact h.releaseAll _ _ (h.runDuties _ (nd := ⟨_, nd.seen⟩) hc)

theorem delivery (h : RunInv rho v Ok I) (o) (t : Time)
    {nd : Model.Node (Model.protoOf (epbsFamily ep) E)} (hI : I nd.st) :
    I (rho.deliver nd v o t).1.st := by
  rw [rho.deliver_eq nd v o t]
  exact h.releaseAll _ _ (h.runDuties _ (nd := ⟨_, nd.seen ++ [o]⟩) (h.deliver o hI))

/-- **From one cut to the next.** -/
theorem next [DecidableEq V] (h : RunInv rho v Ok I) {i : Nat}
    (hI : I (rho.stateBefore i v).st) : I (rho.stateBefore (i + 1) v).st := by
  cases he : rho.events[i]? with
  | none =>
    rwa [show rho.stateBefore (i + 1) = rho.stateBefore i by
      simp [Model.Run.stateBefore, List.take_add_one, he]]
  | some e =>
    rw [rho.stateBefore_succ he]
    by_cases hv : e.node = v
    · cases e <;> obtain rfl := hv <;>
        simp only [Model.Event.node, Model.Run.step, Function.update_self]
      exacts [h.tick _ hI, h.delivery _ _ hI, h.restart _ hI]
    · have ho : rho.step (rho.stateBefore i) e v = rho.stateBefore i v := by
        cases e <;> exact Function.update_of_ne (Ne.symm hv) _ _
      rwa [ho]

/-- **From a cut to every later cut.** -/
theorem later [DecidableEq V] (h : RunInv rho v Ok I) {i j : Nat} (hij : i ≤ j)
    (hI : I (rho.stateBefore i v).st) : I (rho.stateBefore j v).st :=
  Nat.le_induction (P := fun j _ => I (rho.stateBefore j v).st) hI (fun _ _ => h.next) j hij

/-- **An invariant that holds at the start of a node holds at every cut of a run.** -/
theorem stateBefore [DecidableEq V] (h : RunInv rho v Ok I) (init : I (rho.initWorld v).st)
    (i : Nat) : I (rho.stateBefore i v).st := h.later (Nat.zero_le i) init

end RunInv

end Consensus.EpbsGoldilocks

end
