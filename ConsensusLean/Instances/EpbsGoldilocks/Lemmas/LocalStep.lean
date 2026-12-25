module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.EventInd
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

public section

/-! # The steps of an ePBS node

Whatever a node handles, and in whatever order, its local state changes only by the steps of
`LocalStep` (handling) and `OwnStep` (its own duties). An invariant that every step keeps
(`LocalInv`, `DutyInv`) is kept by the handlers and by the duties, and with a few updates of the
engine (`RunInv`) it holds at every cut of a run (`RunInv.stateBefore`).

A proof that uses these steps does not mention when an object is relayed, deferred, retried or
recorded. `NodeStep` projects the steps to the node's stores, and `LogStep` to its call log. -/

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {p : Model.Public}

/-- Where the message `m` of a call comes from: `origin` is an object that the node has seen, and it
is a bare authentic object that says `m` and is not of a future slot. -/
structure Source (Ok : Object p.n → List (Item p.n × Nat) → Prop) (L : Local ep p)
    (origin : Option (Object p.n)) (m : Message p.n) : Prop where
  seen : ∀ o, origin = some o → o ∈ L.seen
  object : (∃ o ds, origin = some o ∧ o.msg = .data (.ac m) ∧ authentic o m ∧ o.carried = [] ∧
    ¬ futureSlot L o ∧ Ok o ds) ∨ ∃ x, m = .observation x

open Classical in
/-- **One step of handling objects**, with the calls it logs. `Ok` holds of every object that a
step defers or takes, with the digests it comes with. -/
inductive LocalStep (Ok : Object p.n → List (Item p.n × Nat) → Prop) :
    (L _U : Local ep p) → List (LogEntry (params L)) → Prop
  /-- A change of the payment and release records only. -/
  | quiet (L) (certificates reservations released offered releaseChecks) :
      LocalStep Ok L {L with certificates, reservations, released, offered, releaseChecks} []
  /-- Proposal receipts are noted without a call. -/
  | receipts (L) (r : List (Nat × Nat)) :
      LocalStep Ok L {L with node := {L.node with ac := {L.node.ac with proposalReceipts := r}}} []
  /-- An object with a missing dependency is deferred. -/
  | defer (L) (o ds pd) (ho : Ok o ds) (h : ¬ Dropped L o)
      (hpd : ∀ e, e ∈ pd ↔ e ∈ L.pending ∨ e = (o, ds)) (hm : missingDependency L o) :
      LocalStep Ok L {L with pending := pd} []
  /-- A deferred object leaves its queue unhandled: it is known, a wrapper, or of a future slot. -/
  | drop (L) (e) (h : Dropped L e.1) : LocalStep Ok L {L with pending := L.pending.erase e} []
  /-- An object is marked seen. It may come from the queue. -/
  | take (L) (o ds pd) (ho : Ok o ds) (h : ¬ Dropped L o) (hpd : pd ⊆ L.pending)
      (keep : ∀ e ∈ L.pending, e ∈ pd ∨ e.1 = o) :
      LocalStep Ok L {L with seen := o :: L.seen, pending := pd} []
  /-- A seen object may be relayed. -/
  | relay (L) (o) (r : Relayed L o) (ho : o ∈ L.seen) : LocalStep Ok L {L with relay := r} []
  /-- A message call, for what its `origin` says (`Source`). -/
  | message (L) (origin m) (h : Source Ok L origin m) (g) :
      LocalStep Ok L (publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m))
        (entries L g (Goldilocks.Node.onMessage L.key L.node L.time m))
  /-- The call of the attestation of a seen object. -/
  | attestation (L) (o a) (ho : o ∈ L.seen) (hm : o.msg = .data (.fg a))
      (ha : o.auth = .signed a.val .fg) (hw : a.WellFormed) (hc : o.carried = []) (g) :
      LocalStep Ok L {L with node := {L.node with fg := L.node.fg.onAttestation a}}
        (entries L g (Goldilocks.Node.onAttestation L.node a))
  /-- The call of the block of a seen object, whose declaration is installed first. -/
  | block (L) (o ds B d) (ho : o ∈ L.seen) (hds : Ok o ds) (hB : Carries L o ds B d)
      (hr : ¬ missingDependency L o) (hs : ¬ (params L).slot L.time < B.slot) (g) :
      LocalStep Ok L (publish (declared L d) (some o)
        (Goldilocks.Node.onBlock L.key (declared L d).node L.time B))
        (entries (declared L d) g (Goldilocks.Node.onBlock L.key (declared L d).node L.time B))
  /-- An own envelope is queued. -/
  | envelope (L) (e : Envelope p.n) :
      LocalStep Ok L {L with outbox := L.outbox ++ [(.data (.ac (.envelope e)), [])]} []

/-- **One step of an own duty**, with the call it logs. -/
inductive OwnStep : (L _U : Local ep p) → Duty → List (LogEntry (params L)) → Prop
  | tick (L) (t : Time) : OwnStep L (publish L none
      ((Goldilocks.Node.acCall L.key L.node t .tick).1,
        [(Goldilocks.Node.acCall L.key L.node t .tick).2])) (.tick t)
      (entries L (.duty (.tick t)) ((Goldilocks.Node.acCall L.key L.node t .tick).1,
        [(Goldilocks.Node.acCall L.key L.node t .tick).2]))
  | proposal (L) (s) : OwnStep L {L with node := (Goldilocks.Node.acProposal L.node L.time).1}
      (.propose s) (entries L (.duty (.propose s)) ((Goldilocks.Node.acProposal L.node L.time).1,
        [(Goldilocks.Node.acProposal L.node L.time).2.1]))
  | toFG (L) : OwnStep L {L with node := (Goldilocks.Node.acToFG L.node L.time).1} .attest
      (entries L (.duty .attest) ((Goldilocks.Node.acToFG L.node L.time).1,
        [(Goldilocks.Node.acToFG L.node L.time).2.1]))
  /-- The attestation for the reported block `B`, if the signing record allows one. -/
  | record (L) (r : Goldilocks.FG.Record) (B)
      (h : r = ((L.node.fg.attest L.node.record L.key B).map Prod.snd).getD L.node.record) :
      OwnStep L {L with node := {L.node with record := r}} .attest [⟨.duty .attest,
        .fg (.attest B ((L.node.fg.attest L.node.record L.key B).map Prod.fst)), L.node.ac,
        L.node.ac⟩]
  | offer (L) (l : List (Bid p.n × Nat)) (s) : OwnStep L {L with offered := l} (.offer s) []

/-- Every step of handling keeps `I`, a property of the local state and of the calls logged since
`L₀`, and `I` gives `Ok` for the deferred objects. -/
structure LogInv (L₀ : Local ep p) (Ok : Object p.n → List (Item p.n × Nat) → Prop)
    (I : Local ep p → List (LogEntry (params L₀)) → Prop) : Prop where
  step : ∀ {L U : Local ep p} {ℓ : List (LogEntry (params L₀))} {ℓ' : List (LogEntry (params L))},
    LocalStep Ok L U ℓ' → I L ℓ → I U (ℓ ++ ℓ')
  pending : ∀ {L : Local ep p} {ℓ}, I L ℓ → ∀ e ∈ L.pending, Ok e.1 e.2

/-- Every step of handling keeps `I`, and `I` gives `Ok` for the deferred objects. -/
structure LocalInv (Ok : Object p.n → List (Item p.n × Nat) → Prop) (I : Local ep p → Prop) :
    Prop where
  step : ∀ {L U ℓ}, LocalStep Ok L U ℓ → I L → I U
  pending : ∀ {L}, I L → ∀ e ∈ L.pending, Ok e.1 e.2

/-- No condition on the handled objects. -/
abbrev AnyObj (_ : Object p.n) (_ : List (Item p.n × Nat)) : Prop := True

theorem LocalStep.any {Ok : Object p.n → List (Item p.n × Nat) → Prop} {L U : Local ep p} {ℓ}
    (s : LocalStep Ok L U ℓ) : LocalStep AnyObj L U ℓ := by
  cases s with
  | quiet => exact .quiet ..
  | receipts => exact .receipts ..
  | defer o ds pd _ h hpd hm => exact .defer L o ds pd trivial h hpd hm
  | drop e h => exact .drop L e h
  | take o ds pd _ h hpd keep => exact .take L o ds pd trivial h hpd keep
  | relay o r ho => exact .relay L o r ho
  | message o m h g =>
    exact .message L o m ⟨h.seen, h.object.imp_left fun ⟨o', ds, h₁, h₂, h₃, h₄, h₅, _⟩ =>
      ⟨o', ds, h₁, h₂, h₃, h₄, h₅, trivial⟩⟩ g
  | attestation o a ho hm ha hw hc g => exact .attestation L o a ho hm ha hw hc g
  | block o ds B d ho _ hB hr hs g => exact .block L o ds B d ho trivial hB hr hs g
  | envelope e => exact .envelope L e

namespace LogInv

variable {L₀ : Local ep p} {Ok : Object p.n → List (Item p.n × Nat) → Prop}
  {I : Local ep p → List (LogEntry (params L₀)) → Prop}

/-- A step that logs nothing. -/
theorem quiet (h : LogInv L₀ Ok I) {L U : Local ep p} {ℓ} (s : LocalStep Ok L U [])
    (hL : I L ℓ) : I U ℓ := List.append_nil ℓ ▸ h.step (L := L) s hL

private theorem missingDependency_queues (L : Local ep p) (q q') (l) (o : Object p.n) :
    missingDependency {L with pending := q, seen := l} o ↔
      missingDependency {L with pending := q'} o := by
  unfold missingDependency
  constructor <;> rintro ⟨i, hi, hm⟩ <;> refine ⟨i, hi, ?_⟩ <;> revert hm <;>
    cases L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) <;> exact id

/-- `o` is handled at `L`, or at `L` without the entry of `o` that a retry takes. -/
private theorem handle (h : LogInv L₀ Ok I) {L : Local ep p} {ℓ} (hL : I L ℓ) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (g) (ho : Ok o ds)
    (pd : List (Object p.n × List (Item p.n × Nat)))
    (hpd : pd ⊆ L.pending) (keep : ∀ e ∈ L.pending, e ∈ pd ∨ e.1 = o)
    (drop : Dropped L o → I { L with pending := pd } ℓ)
    (defer : ¬ Dropped L o → missingDependency { L with pending := pd } o → ∀ pd',
      (∀ e, e ∈ pd' ↔ e ∈ pd ∨ e = (o, ds)) → I { L with pending := pd' } ℓ) :
    I (ingestLog {L with pending := pd} o ds g).1
      (ℓ ++ (ingestLog {L with pending := pd} o ds g).2) := by
  let S : Local ep p := {L with seen := o :: L.seen, pending := pd}
  have hS (hp : Passed {L with pending := pd} o) : I S ℓ :=
    h.quiet (.take L o ds pd ho (fun hd => hd.elim hp.wrapper (·.elim hp.fresh hp.slot)) hpd keep)
      hL
  have hR (hp : Passed {L with pending := pd} o) (r : Relayed L o) : I {S with relay := r} ℓ :=
    h.quiet (.relay S o r List.mem_cons_self) (hS hp)
  have ho' : o ∈ S.seen := List.mem_cons_self
  refine ingestLog_cases (Q := fun U ℓ' => I U (ℓ ++ ℓ'))
    (fun hd => (List.append_nil ℓ).symm ▸ drop hd)
    (fun hd hm pd' h' => (List.append_nil ℓ).symm ▸ defer hd hm pd' h')
    (fun hp r => (List.append_nil ℓ).symm ▸ hR hp.toPassed r)
    (fun hp m hm ha hc r =>
      h.step (.message {S with relay := r} (some o) m ⟨fun _ he => Option.some.inj he ▸ ho',
        .inl ⟨o, ds, rfl, hm, ha, hc, hp.slot, ho⟩⟩ g) (hR hp r))
    (fun hp a hm ha hw hc r =>
      h.step (L := {S with relay := r}) (.attestation {S with relay := r} o a ho' hm ha hw hc g)
        (hR hp r))
    (fun hp B d hB hs r c v => ?_)
  let U := Family.publish (declared S d) (some o)
    (Goldilocks.Node.onBlock L.key (declared S d).node L.time B)
  exact h.quiet (.quiet {U with relay := r} c v U.released U.offered U.releaseChecks)
    (h.quiet (.relay U o r ho') (h.step (L := S) (.block S o ds B d ho' ho hB
      (fun hm => hp.ready ((missingDependency_queues L _ _ _ o).mp hm)) hs g) (hS hp)))

theorem ingest (h : LogInv L₀ Ok I) {L : Local ep p} {ℓ} (hL : I L ℓ) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (g) (ho : Ok o ds) :
    I (ingestLog L o ds g).1 (ℓ ++ (ingestLog L o ds g).2) :=
  h.handle hL g ho L.pending (List.Subset.refl _) (fun _ he => .inl he) (fun _ => hL)
    fun hd hm pd hpd => h.quiet (.defer L o ds pd ho hd hpd hm) hL

theorem release (h : LogInv L₀ Ok I) {L : Local ep p} {ℓ} (hL : I L ℓ) :
    I (Family.release L) ℓ := by
  unfold Family.release
  dsimp only
  split
  · exact h.quiet (.quiet L _ _ _ _ _) hL
  · exact h.quiet (.quiet {L with outbox := _} _ _ _ _ _) (h.quiet (.envelope L _) hL)

open Classical in
/-- The first object that a retry can handle leaves the queue and is ingested. -/
theorem pop (h : LogInv L₀ Ok I) {L : Local ep p} {ℓ} (hL : I L ℓ) (g)
    {e : Object p.n × List (Item p.n × Nat)}
    (he : L.pending.find? (fun (o, _) => decide (¬ missingDependency L o)) = some e) :
    let U := ingestLog {L with pending := L.pending.erase e} e.1 e.2 g
    I U.1 (ℓ ++ U.2) := by
  have hm : ¬ missingDependency L e.1 := by simpa using List.find?_some he
  refine h.handle hL _ (h.pending hL e (List.mem_of_find?_eq_some he)) _
    List.erase_subset (fun x hx => ?_) (fun hd => h.quiet (.drop L e hd) hL)
    fun _ hm' => (hm ((missingDependency_queues L _ _ _ e.1).mp hm')).elim
  by_cases hxe : x = e
  · exact .inr (hxe ▸ rfl)
  · exact .inl ((List.mem_erase_of_ne hxe).mpr hx)

theorem retry (h : LogInv L₀ Ok I) (n : Nat) {L : Local ep p} {ℓ} (hL : I L ℓ) :
    I (retryLog n L).1 (ℓ ++ (retryLog n L).2) := by
  induction n generalizing L ℓ with
  | zero => exact (List.append_nil ℓ).symm ▸ hL
  | succ n ih =>
    unfold retryLog
    split
    · exact (List.append_nil ℓ).symm ▸ hL
    · rename_i e he
      simp only [← List.append_assoc]
      exact ih (h.release (h.pop hL _ he))

theorem note (h : LogInv L₀ Ok I) {L : Local ep p} {ℓ} (hL : I L ℓ) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) : I (noteProposals L os ds) ℓ := h.quiet (.receipts L _) hL

theorem process (h : LogInv L₀ Ok I) {L : Local ep p} {ℓ} (hL : I L ℓ) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (g) (ho : ∀ x ∈ o.parts, Ok x ds) :
    I (processLog L o ds g).1 (ℓ ++ (processLog L o ds g).2) := by
  unfold processLog
  refine foldLog_ind _ _ (fun U ℓ x hx hU => ?_) (h.note hL o.parts ds)
  simpa only [List.append_assoc] using
    h.retry _ (h.release (h.ingest hU g (ho x (List.mem_reverse.mp hx))))

/-- Recording an own object, from the state in which it is ingested. -/
theorem recordOwn_of_ingest (h : LogInv L₀ Ok I) {L : Local ep p} {ℓ} {o : Object p.n}
    {ds : List (Item p.n × Nat)} {d}
    (hi : let a := ingestLog (noteProposals L [o] ds) o ds (.own d o true); I a.1 (ℓ ++ a.2)) :
    I (recordOwnLog L o ds d).1 (ℓ ++ (recordOwnLog L o ds d).2) :=
  recordOwnLog_ind (Q := fun U ℓ' => I U (ℓ ++ ℓ')) hi
    (fun _ _ => h.release) (fun n _ _ hU => by
      simpa only [List.append_assoc] using h.retry n hU)
    fun U _ e _ _ hU => by
      simpa only [List.append_assoc] using
        h.step (L := U) (.message U none _ ⟨nofun, .inr ⟨_, rfl⟩⟩ _) hU

/-- **Recording an own object keeps the invariant.** -/
theorem recordOwn (h : LogInv L₀ Ok I) {L : Local ep p} {ℓ} (hL : I L ℓ) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (d) (ho : Ok o ds) :
    I (recordOwnLog L o ds d).1 (ℓ ++ (recordOwnLog L o ds d).2) :=
  h.recordOwn_of_ingest (h.ingest (h.note hL [o] ds) _ ho)

end LogInv

namespace LocalInv

variable {Ok : Object p.n → List (Item p.n × Nat) → Prop} {I : Local ep p → Prop}

theorem and {I' : Local ep p → Prop} (h : LocalInv Ok I) (h' : LocalInv Ok I') :
    LocalInv Ok fun L => I L ∧ I' L :=
  ⟨fun s hL => ⟨h.step s hL.1, h'.step s hL.2⟩, fun hL => h.pending hL.1⟩

private theorem toLog (h : LocalInv Ok I) (L₀ : Local ep p) : LogInv L₀ Ok fun L _ => I L :=
  ⟨h.step, h.pending⟩

variable {L : Local ep p}

theorem ingest (h : LocalInv Ok I) (hL : I L) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (ho : Ok o ds) : I (Family.ingest L o ds) :=
  ingestLog_state L o ds .restart ▸ (h.toLog L).ingest (ℓ := []) hL .restart ho

theorem release (h : LocalInv Ok I) (hL : I L) : I (Family.release L) :=
  (h.toLog L).release (ℓ := []) hL

theorem retry (h : LocalInv Ok I) (n : Nat) (hL : I L) : I (Family.retry n L) :=
  retryLog_state n L ▸ (h.toLog L).retry (ℓ := []) n hL

theorem note (h : LocalInv Ok I) (hL : I L) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) : I (noteProposals L os ds) := h.step (.receipts L _) hL

theorem process (h : LocalInv Ok I) (hL : I L) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (ho : ∀ x ∈ o.parts, Ok x ds) : I (Family.process L o ds) :=
  processLog_state L o ds .restart ▸ (h.toLog L).process (ℓ := []) hL .restart ho

/-- Recording an own object, from the state in which it is ingested. -/
theorem recordOwn_of_ingest (h : LocalInv Ok I) {o : Object p.n} {ds : List (Item p.n × Nat)}
    (hi : I (Family.ingest (noteProposals L [o] ds) o ds)) : I (Family.recordOwn L o ds) :=
  recordOwnLog_state L o ds none ▸ (h.toLog L).recordOwn_of_ingest (ℓ := [])
    (by dsimp only; rw [ingestLog_state]; exact hi)

/-- **Recording an own object keeps the invariant.** -/
theorem recordOwn (h : LocalInv Ok I) (hL : I L) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (ho : Ok o ds) : I (Family.recordOwn L o ds) :=
  recordOwnLog_state L o ds none ▸ (h.toLog L).recordOwn (ℓ := []) hL none ho

/-- Recording any own object, for an invariant that asks nothing of the handled objects. -/
theorem recordAny (h : LocalInv AnyObj I) (hL : I L) {o : Object p.n} {ds : List (Item p.n × Nat)} :
    I (Family.recordOwn L o ds) := h.recordOwn hL trivial

/-- Retries do nothing, or they end in a release check. -/
theorem retry_release (h : LocalInv Ok I) (n : Nat) (hL : I L) :
    Family.retry n L = L ∨ ∃ U, I U ∧ Family.retry n L = Family.release U := by
  classical
  induction n generalizing L with
  | zero => exact .inl rfl
  | succ n ih =>
    unfold Family.retry
    split
    · exact .inl rfl
    · rename_i e he
      have hU : I (Family.ingest {L with pending := L.pending.erase e} e.1 e.2) :=
        ingestLog_state _ e.1 e.2 .restart ▸ (h.toLog L).pop (ℓ := []) hL .restart he
      rcases ih (h.release hU) with ih | ih
      exacts [.inr ⟨_, hU, ih⟩, .inr ih]

/-- Recording an own object ends in a release check. -/
theorem recordOwn_release (h : LocalInv Ok I) (hL : I L) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (ho : Ok o ds) :
    ∃ U, I U ∧ Family.recordOwn L o ds = Family.release U := by
  have hU := h.ingest (h.note hL [o] ds) ho
  rcases h.retry_release _ (h.release hU) with he | he
  exacts [⟨_, hU, he⟩, he]

/-- The objects of the inbox are processed at the clock of the receive duty. -/
theorem receive (h : LocalInv Ok I) {inbox : List (Object p.n × List (Item p.n × Nat))} (hL : I L)
    (ho : ∀ e ∈ inbox, ∀ x ∈ e.1.parts, Ok x e.2) :
    I (inbox.foldl (fun u e => Family.process u e.1 e.2) L) :=
  List.foldlRecOn (motive := I) _ _ hL fun _ hU e he => h.process hU (ho e he)

end LocalInv

/-- **Recording an own object of a tick** retries nothing: it logs what its ingest logs. -/
theorem recordOwnLog_atTick {L : Local ep p} (h : L.atTick = true) (o : Object p.n) (ds)
    (d : Option Duty) : (recordOwnLog L o ds d).2 =
      (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).2 := by
  simp only [recordOwnLog, h, ite_true, retryLog, List.append_nil]

/-- What an ingest marks seen stays seen while the object is recorded. -/
theorem seen_recordOwn_of_ingest {L : Local ep p} {o x : Object p.n} {ds : List (Item p.n × Nat)}
    (h : x ∈ (Family.ingest (noteProposals L [o] ds) o ds).seen) :
    x ∈ (Family.recordOwn L o ds).seen :=
  LocalInv.recordOwn_of_ingest (Ok := AnyObj) (I := fun U => x ∈ U.seen)
    ⟨fun s h => by cases s <;> first | exact h | exact List.mem_cons_of_mem _ h,
      fun _ _ _ => trivial⟩ h

/-- Handling moves no clock. -/
theorem time_inv (t : Time) : LocalInv (ep := ep) (p := p) AnyObj fun U => U.time = t :=
  ⟨fun s h => by cases s <;> exact h, fun _ _ _ => trivial⟩

/-- The duties that handle no object and drain no queue. -/
abbrev OwnDuty (d : Duty) : Prop := (∃ s, d = .propose s) ∨ (∃ s, d = .offer s) ∨ d = .attest

/-- What an offer or an attestation duty sends carries nothing. -/
theorem own_carried {L : Local ep p} {d : Duty} (hd : (∃ s, d = .offer s) ∨ d = .attest) :
    ∀ c ∈ (Family.act L d).2, c.2 = [] := by
  classical
  rcases hd with ⟨s, rfl⟩ | rfl <;> unfold Family.act <;> dsimp only <;> repeat' split
  all_goals simp

private theorem ownDutyLog {L₀ : Local ep p} {I : Local ep p → List (LogEntry (params L₀)) → Prop}
    {d : Duty} (own : ∀ {L U : Local ep p} {ℓ : List (LogEntry (params L₀))}
      {ℓ' : List (LogEntry (params L))}, OwnStep L U d ℓ' → I L ℓ → I U (ℓ ++ ℓ'))
    {L : Local ep p} {ℓ} (hL : I L ℓ) (hd : OwnDuty d) :
    I (actLog L d).1.1 (ℓ ++ (actLog L d).2) := by
  classical
  have h₀ : I L (ℓ ++ []) := (List.append_nil ℓ).symm ▸ hL
  rcases hd with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl
  · have := own (.proposal L s) hL
    simp only [actLog]
    split <;> exact this
  · simp only [actLog, Family.act]
    split
    · exact own (.offer L _ s) hL
    · exact h₀
  · let M := {L with node := (Goldilocks.Node.acToFG L.node L.time).1}
    have hF := own (.toFG L) hL
    simp only [actLog]
    split
    · exact h₀
    split
    · exact hF
    rename_i B _
    split <;> rename_i ha <;> rw [← List.append_assoc]
    · exact own (L := M) (.record M M.node.record B (by erw [ha]; rfl)) hF
    · exact own (L := M) (.record M _ B (by erw [ha]; rfl)) hF

/-- An invariant that the steps of the own duties keep too. -/
structure DutyInv (Ok : Object p.n → List (Item p.n × Nat) → Prop) (I : Local ep p → Prop) : Prop
    extends LocalInv Ok I where
  own : ∀ {L U d ℓ}, OwnStep L U d ℓ → I L → I U

/-- **A duty** drains the outbox and the forwards of a state with the invariant, or it handles no
object and keeps the invariant. A receive duty first sets the clock and takes the inbox. The
invariant need only be kept by the own steps of this duty. -/
theorem LocalInv.act {Ok : Object p.n → List (Item p.n × Nat) → Prop} {I : Local ep p → Prop}
    (h : LocalInv Ok I) {L : Local ep p} (hL : I L) (d : Duty)
    (own : ∀ {L U ℓ}, OwnStep L U d ℓ → I L → I U) (start : ∀ t, d = .receive t →
      I { L with time := t, inbox := [] } ∧ ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, Ok x e.2) :
    (∃ U, I U ∧ Family.act L d =
      ({U with outbox := [], forwards := []}, U.outbox ++ U.forwards.map forwardCandidate)) ∨
      OwnDuty d ∧ I (Family.act L d).1 := by
  have ownDuty (hd : OwnDuty d) : I (Family.act L d).1 :=
    actLog_state L d ▸ ownDutyLog (L₀ := L) (I := fun L _ => I L) (ℓ := []) own hL hd
  cases d with
  | retry => exact .inl ⟨_, h.retry _ hL, rfl⟩
  | receive t =>
    obtain ⟨h₀, ho⟩ := start t rfl
    exact .inl ⟨_, h.receive h₀ ho, rfl⟩
  | tick t => exact .inl ⟨_, own (.tick L t) hL, rfl⟩
  | release => exact .inl ⟨_, h.release hL, rfl⟩
  | propose s => exact .inr ⟨.inl ⟨s, rfl⟩, ownDuty (.inl ⟨s, rfl⟩)⟩
  | offer s => exact .inr ⟨.inr (.inl ⟨s, rfl⟩), ownDuty (.inr (.inl ⟨s, rfl⟩))⟩
  | attest => exact .inr ⟨.inr (.inr rfl), ownDuty (.inr (.inr rfl))⟩

namespace DutyInv

variable {Ok : Object p.n → List (Item p.n × Nat) → Prop} {I : Local ep p → Prop}

theorem ownDuty (h : DutyInv Ok I) {L : Local ep p} (hL : I L) {d : Duty} (hd : OwnDuty d) :
    I (Family.act L d).1 :=
  actLog_state L d ▸ ownDutyLog (L₀ := L) (I := fun L _ => I L) (ℓ := []) h.own hL hd

/-- `LocalInv.act` for an invariant that every own step keeps. -/
theorem act (h : DutyInv Ok I) {L : Local ep p} (hL : I L) (d : Duty)
    (start : ∀ t, d = .receive t →
      I { L with time := t, inbox := [] } ∧ ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, Ok x e.2) :
    (∃ U, I U ∧ Family.act L d =
      ({U with outbox := [], forwards := []}, U.outbox ++ U.forwards.map forwardCandidate)) ∨
      OwnDuty d ∧ I (Family.act L d).1 := h.toLocalInv.act hL d h.own start

/-- The same for an invariant that draining keeps. -/
theorem act_state (h : DutyInv Ok I) (drain : ∀ U, I U → I { U with outbox := [], forwards := [] })
    {L : Local ep p} (hL : I L) (d : Duty) (start : ∀ t, d = .receive t →
      I { L with time := t, inbox := [] } ∧ ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, Ok x e.2) :
    I (Family.act L d).1 := by
  rcases h.act hL d start with ⟨U, hU, he⟩ | ⟨_, hU⟩
  · rw [he]; exact drain U hU
  · exact hU

end DutyInv

/-- A logged invariant that the duties of `D` keep too. -/
structure LogDutyInv (L₀ : Local ep p) (D : Duty → Prop)
    (Ok : Object p.n → List (Item p.n × Nat) → Prop)
    (I : Local ep p → List (LogEntry (params L₀)) → Prop) : Prop extends LogInv L₀ Ok I where
  own : ∀ {L U : Local ep p} {d} {ℓ : List (LogEntry (params L₀))}
    {ℓ' : List (LogEntry (params L))}, OwnStep L U d ℓ' → D d → I L ℓ → I U (ℓ ++ ℓ')
  start : ∀ {L : Local ep p} {ℓ} t, D (.receive t) → I L ℓ → I {L with time := t, inbox := []} ℓ
  drain : ∀ {L : Local ep p} {ℓ}, I L ℓ → I {L with outbox := [], forwards := []} ℓ
  inbox : ∀ {L : Local ep p} {ℓ}, I L ℓ → ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, Ok x e.2

/-- The duty `d` acts at time `t`, if it carries a time. -/
abbrev DutyAt (t : Time) (d : Duty) : Prop := ∀ u, d = .tick u ∨ d = .receive u → u = t

namespace LogDutyInv

variable {L₀ : Local ep p} {D : Duty → Prop} {Ok : Object p.n → List (Item p.n × Nat) → Prop}
  {I : Local ep p → List (LogEntry (params L₀)) → Prop}

/-- A receive duty, from the state that has its time and no inbox. -/
theorem receive (h : LogDutyInv L₀ D Ok I) {L : Local ep p} {ℓ} (t : Time)
    (hL : I { L with time := t, inbox := [] } ℓ) (ho : ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, Ok x e.2) :
    I (actLog L (.receive t)).1.1 (ℓ ++ (actLog L (.receive t)).2) :=
  h.drain (foldLog_ind (I := I) (fun (u : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
    processLog u x.1 x.2 (.duty (.receive t))) L.inbox
    (fun _ _ x hx hU => h.process hU _ (ho x hx)) hL)

/-- **Every duty of `D` keeps the invariant.** -/
theorem act (h : LogDutyInv L₀ D Ok I) {L : Local ep p} {ℓ} (hL : I L ℓ) {d : Duty} (hd : D d) :
    I (actLog L d).1.1 (ℓ ++ (actLog L d).2) := by
  have own (hd' : OwnDuty d) := ownDutyLog (fun s => h.own s hd) hL hd'
  cases d with
  | retry => exact h.drain (h.retry _ hL)
  | receive t => exact h.receive t (h.start t hd hL) (h.inbox hL)
  | tick t => exact h.drain (h.own (.tick L t) hd hL)
  | release => exact h.drain ((List.append_nil ℓ).symm ▸ h.release hL)
  | propose s => exact own (.inl ⟨s, rfl⟩)
  | offer s => exact own (.inr (.inl ⟨s, rfl⟩))
  | attest => exact own (.inr (.inr rfl))

section Engine

variable {V : Type} [Fintype V] {E : Env V} {ρ : Model.Run (epbsFamily ep) E} {y : V}
  {nd₀ : EngineNode ep E}
  {Ok : Object (Model.pubOf E).n → List (Item (Model.pubOf E).n × Nat) → Prop}
  {I : Local ep (Model.pubOf E) → List (LogEntry (params nd₀.st)) → Prop}

/-- Releasing candidates that satisfy `Ok`. -/
theorem _root_.Consensus.EpbsGoldilocks.LogInv.releaseAll (h : LogInv nd₀.st Ok I) (d)
    (cs : List (Model.protoOf (epbsFamily ep) E).Object)
    (hcs : ∀ c ∈ cs, Ok c (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c))
    {nd : EngineNode ep E} {ℓ} (hI : I nd.st ℓ) :
    I (releaseAllLog ρ y d nd cs).1.1.st (ℓ ++ (releaseAllLog ρ y d nd cs).2) := by
  induction cs generalizing nd ℓ with
  | nil => exact (List.append_nil ℓ).symm ▸ hI
  | cons c cs ih =>
    have hcs' := fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    unfold releaseAllLog
    dsimp only
    split
    · simpa only [List.append_assoc] using
        ih hcs' (nd := ⟨_, _⟩) (h.recordOwn hI d (hcs c List.mem_cons_self))
    · exact ih hcs' hI

theorem eventInd (h : LogDutyInv nd₀.st D Ok I) (hd : DigestsOk ρ Ok) :
    EventInd ρ y D nd₀ fun nd _ ℓ _ => I nd.st ℓ where
  record _ _ _ c _ d hI := h.recordOwn hI d
    ((digestsOk_iff ρ Ok).mp hd c c (by cases c; exact List.mem_cons_self))
  skip _ _ _ _ _ _ hI := hI
  act _ _ _ _ hd hI := h.act hI hd
  gossip _ _ _ _ hI := hI

/-- A delivery whose receive duty is selected, from the state with the time of the delivery. -/
theorem deliver (h : LogDutyInv nd₀.st D Ok I) (hd : DigestsOk ρ Ok) (hr : D .release)
    (o : (Model.protoOf (epbsFamily ep) E).Object) (t : Time)
    (hsel : ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).role (.receive t)))
    (hI : let U := (Model.protoOf (epbsFamily ep) E).process nd₀.st o (Model.digests ρ.hash o)
      I { U with time := t, inbox := [] } [] ∧ ∀ e ∈ U.inbox, ∀ x ∈ e.1.parts, Ok x e.2) :
    I (deliverLog ρ nd₀ y o t).1.1.st (deliverLog ρ nd₀ y o t).2 := by
  have he : EventInd ρ y D nd₀ fun nd _ ℓ _ => I nd.st ℓ := h.eventInd hd
  let start : EngineNode ep E := ⟨(Model.protoOf (epbsFamily ep) E).process nd₀.st o
    (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash o), nd₀.seen ++ [o]⟩
  have h₁ : I (dutyStepLog ρ y start (.receive t)).1.1.st
      (dutyStepLog ρ y start (.receive t)).2 := by
    unfold dutyStepLog
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)]
    exact he.releaseAll _ _ _ [] _ (h.receive (L := start.st) t hI.1 hI.2)
  unfold deliverLog
  exact he.releaseAll none _ _ [] _ (he.duties [.release] (by simpa using hr)
    ((_, _), _) h₁)

end Engine

end LogDutyInv

/-- The duties of an event at `t` carry no other time. -/
theorem duties_at {V : Type} [Fintype V] {E : Env V} {t : Time} {d : Duty}
    (hd : d ∈ (Model.protoOf (epbsFamily ep) E).duties t ∨
      d ∈ (Model.protoOf (epbsFamily ep) E).deliverDuties t) : DutyAt t d := by
  have hd' : d ∈ (List.append ([.tick t] ++
      (if t > 0 ∧ t % (4*E.ΔAC) = 0 then [.propose (t / (4*E.ΔAC)).toNat] else []) ++
      (if t % (4*E.ΔAC) = 2*E.ΔAC then [.offer ((t / (4*E.ΔAC)).toNat+1)] else []))
      [.receive t, .release, .attest, .retry] : List Duty) ∨
      d ∈ ([.receive t, .release] : List Duty) := hd
  rintro u (rfl | rfl) <;> rcases hd' with hd | hd <;> (try split_ifs at hd) <;> simp at hd <;>
    exact hd

section Cut

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} {y : V} {k : Nat}
  {Ok : Object (Model.pubOf r.1).n → List (Item (Model.pubOf r.1).n × Nat) → Prop}
  {I : Local ep (Model.pubOf r.1) → List (LogEntry (params (Reads.atCut r y k))) → Prop}

/-- **From cut to cut**, for an invariant that holds at the state that queued a delivery. -/
theorem LogDutyInv.next_cut (h : LogDutyInv (Reads.atCut r y k) (DutyAt (evtTime r k)) Ok I)
    (hd : DigestsOk r.2 Ok) (hI : I (Reads.atCut r y k) [])
    (clock : ∀ tx, I ((Model.protoOf (epbsFamily ep) r.1).clock (Reads.atCut r y k)
      (evtTime r k) tx) [])
    (deliver : ∀ o, I ((Model.protoOf (epbsFamily ep) r.1).process (Reads.atCut r y k) o
      (Model.digests (P := Model.protoOf (epbsFamily ep) r.1) r.2.hash o)) [])
    (restart : I (restartLog r.2 (r.2.stateBefore k y) y (evtTime r k)).1.st
      (restartLog r.2 (r.2.stateBefore k y) y (evtTime r k)).2) :
    I (Reads.atCut r y (k + 1)) (eventLog r y k) := by
  have hind : EventInd r.2 y _ (r.2.stateBefore k y) fun nd _ ℓ _ => I nd.st ℓ := h.eventInd hd
  refine next_cut_cases (r := r) (I := I) hI (fun t he => ?_) (fun o t he => ?_) fun t he => ?_ <;>
    obtain rfl : evtTime r k = t := evtTime_of_getElem he
  · by_cases hw : r.1.awake y (evtTime r k) = true
    · exact hind.tick hw (fun _ hd => duties_at (.inl hd)) (clock _)
    · rw [tickLog_of_asleep hw]
      exact clock _
  · exact hind.deliver (fun _ hd => duties_at (.inr hd)) (deliver o)
  · exact restart

/-- **From cut to cut in a valid run**, for an invariant that holds from the time of the event on:
the receive duty of a delivery sets it. `Q` is what is left when `y` has no event. -/
theorem LogDutyInv.next_cut_valid (hv : (epbsSystem ep V).Valid r)
    (h : LogDutyInv (Reads.atCut r y k) (DutyAt (evtTime r k)) Ok I) (hd : DigestsOk r.2 Ok)
    {Q : Local ep (Model.pubOf r.1) → List (LogEntry (params (Reads.atCut r y k))) → Prop}
    (weaken : ∀ {U ℓ}, I U ℓ → Q U ℓ) (same : Q (Reads.atCut r y k) [])
    (clock : ∀ tx, I ((Model.protoOf (epbsFamily ep) r.1).clock (Reads.atCut r y k)
      (evtTime r k) tx) [])
    (deliver : ∀ o, I { (Model.protoOf (epbsFamily ep) r.1).process (Reads.atCut r y k) o
      (Model.digests (P := Model.protoOf (epbsFamily ep) r.1) r.2.hash o) with
        time := evtTime r k, inbox := [] } [])
    (inbox : ∀ o, ∀ e ∈ ((Model.protoOf (epbsFamily ep) r.1).process (Reads.atCut r y k) o
      (Model.digests (P := Model.protoOf (epbsFamily ep) r.1) r.2.hash o)).inbox,
        ∀ x ∈ e.1.parts, Ok x e.2)
    (restart : Q (restartLog r.2 (r.2.stateBefore k y) y (evtTime r k)).1.st
      (restartLog r.2 (r.2.stateBefore k y) y (evtTime r k)).2) :
    Q (Reads.atCut r y (k + 1)) (eventLog r y k) := by
  have hind : EventInd r.2 y _ (r.2.stateBefore k y) fun nd _ ℓ _ => I nd.st ℓ := h.eventInd hd
  refine next_cut_cases (r := r) (I := Q) same (fun t he => ?_) (fun o t he => ?_)
    fun t he => ?_ <;> obtain rfl : evtTime r k = t := evtTime_of_getElem he
  · by_cases hw : r.1.awake y (evtTime r k) = true
    · exact weaken (hind.tick hw (fun _ hd => duties_at (.inl hd)) (clock _))
    · rw [tickLog_of_asleep hw]
      exact weaken (clock _)
  · refine weaken (h.deliver hd nofun o _ ?_ ⟨deliver o, inbox o⟩)
    change r.2.ownKey y ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from
      (show r.2.ExecutionValid from hv).selValid .localDuty]
    exact Finset.mem_univ _
  · exact restart

end Cut

/-- **An invariant of the queues**, which ignores the stores and the payment and release records.
Only a publication couples them: it queues what the calls `r` emit, whatever they are. -/
theorem DutyInv.of_queues {Ok : Object p.n → List (Item p.n × Nat) → Prop} {I : Local ep p → Prop}
    (records : ∀ {L} node certificates reservations released offered releaseChecks, I L →
      I { L with node, certificates, reservations, released, offered, releaseChecks })
    (defer : ∀ {L o ds pd}, Ok o ds → ¬ Dropped L o →
      (∀ e, e ∈ pd ↔ e ∈ L.pending ∨ e = (o, ds)) → I L → I { L with pending := pd })
    (drop : ∀ {L} e, Dropped L e.1 → I L →
      I (open Classical in { L with pending := L.pending.erase e }))
    (take : ∀ {L o ds pd}, Ok o ds → pd ⊆ L.pending → (∀ e ∈ L.pending, e ∈ pd ∨ e.1 = o) → I L →
      I { L with seen := o :: L.seen, pending := pd })
    (relay : ∀ {L o} (r : Relayed L o), o ∈ L.seen → I L → I { L with relay := r })
    (publish : ∀ {L} origin r, (∀ o, origin = some o → o ∈ L.seen) → I L → I (publish L origin r))
    (envelope : ∀ {L} (e : Envelope p.n), I L →
      I { L with outbox := L.outbox ++ [(.data (.ac (.envelope e)), [])] })
    (pending : ∀ {L}, I L → ∀ e ∈ L.pending, Ok e.1 e.2) : DutyInv Ok I where
  step {L _ _} s hL := by
    have node (st) : I {L with node := st} := records st _ _ _ _ _ hL
    cases s with
    | quiet => exact records _ _ _ _ _ _ hL
    | receipts | attestation => exact node _
    | defer o ds pd ho h hpd => exact defer ho h hpd hL
    | drop e h => exact drop e h hL
    | take o ds pd ho h hpd keep => exact take ho hpd keep hL
    | relay o r ho => exact relay r ho hL
    | message o m h => exact publish o _ h.seen hL
    | block o ds B d ho =>
      exact publish (L := declared L d) (some o) _ (fun _ he => by cases he; exact ho) (node _)
    | envelope e => exact envelope e hL
  pending := pending
  own {L _ _ _} s hL := by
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
