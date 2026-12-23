module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.CallLog

/-!
# What handling one received object can do

`Family.ingest` leaves the node unchanged, queues the object, marks it seen, or makes one message,
attestation or block call. A property that each of these steps keeps is kept by `ingest`
(`Family.ingest_ind`, and `CallLog.ingestLog_ind` for a property of the call log too), by the
retries (`Family.retry_ind`) and by the processing of an object with its parts
(`Family.process_ind`). The payment certificates, the reservations and, among the old entries and
the object, the relay list are arbitrary in every step: a proof that ignores them does not depend on
how `ingest` sets them.
-/

public section

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {p : Model.Public}

namespace Family

/-- `L` with the declarations `d`: `ingest` installs a block's declaration before the block call. -/
abbrev declared (L : Local ep p) (d : Nat → Declaration p.n Node) : Local ep p :=
  {L with node := {L.node with ac := {L.node.ac with declarations := d}}}

/-- A relay list after `o` is handled: it relays `o` or what was relayed before. -/
abbrev Relayed (L : Local ep p) (o : Object p.n) :=
  {r : List (Object p.n) // r ⊆ o :: L.relay}

/-- The object passes the checks before any handler: it is not a wrapper, not known, not of a
future slot, and waits for nothing. -/
structure Passed (L : Local ep p) (o : Object p.n) : Prop where
  wrapper : ¬ Forwarding o
  fresh : o ∉ L.seen
  slot : ¬ futureSlot L o
  ready : ¬ missingDependency L o

/-- The object is not handled at all: it is a wrapper, known, or of a future slot. -/
abbrev Dropped (L : Local ep p) (o : Object p.n) : Prop :=
  Forwarding o ∨ o ∈ L.seen ∨ futureSlot L o

/-- The object passes the checks, but no handler takes it if it is no block: it is not a bare
authentic message and not a bare, well-formed, signed attestation. -/
structure Ignored (L : Local ep p) (o : Object p.n) : Prop extends Passed L o where
  message : ∀ m, o.msg = .data (.ac m) → authentic o m → o.carried ≠ []
  attestation : ∀ a, o.msg = .data (.fg a) → o.auth = .signed a.val .fg → a.WellFormed →
    o.carried ≠ []

open Classical in
/-- `o` carries the new block `B` and passes the item checks at `L`; `d` is `L`'s declarations with
`B`'s installed. -/
abbrev Carries (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) (B : Beacon p.n)
    (d : Nat → Declaration p.n Node) : Prop :=
  ∃ i k s dg, o.msg = .item i ∧ o.auth = .signed k (.proposer s) ∧ ds.lookup i = some dg ∧
    B = i.beacon ep.genesisRoot dg k ∧ L.node.fg.blocks B.root = none ∧ i.slot = s ∧
    i.header.bid.slot = s ∧
    (∃ P env, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧
      (i.header.parentPayload = none ∨ i.header.parentPayload = some P.acPayload.bid.digest) ∧
      EnvelopeFor ep.genesisRoot i env ∧ o.carried = Wire.carried k i env ∧
      ∀ e ∈ env, e.Binds P id) ∧
    (∀ a ∈ i.atts, a.WellFormed) ∧
    d = Function.update L.node.ac.declarations B.root
      (let held := i.header.heads.held.filter fun v => v.slot + 1 = s
      ⟨held, i.header.heads.support ∩ held⟩)

end Family

namespace CallLog

/-- A block call at a time not before the block's slot: refused, with no AC call, or accepted, with
the AC call after the FG one. -/
theorem onBlock_cases {S : Local ep p} {B : Beacon p.n}
    (hs : ¬ (params S).slot S.time < B.slot) :
    (S.node.fg.onBlock B = none ∧
      Goldilocks.Node.onBlock S.key S.node S.time B = (S.node, [.fg (.block B false)])) ∨
    ∃ fg, S.node.fg.onBlock B = some fg ∧
      Goldilocks.Node.onBlock S.key S.node S.time B =
        ((Goldilocks.Node.acCall S.key {S.node with fg := fg} S.time (.block B)).1,
          [.fg (.block B true),
            (Goldilocks.Node.acCall S.key {S.node with fg := fg} S.time (.block B)).2]) := by
  unfold Goldilocks.Node.onBlock
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
  cases h : S.node.fg.onBlock B with
  | none => exact .inl ⟨rfl, rfl⟩
  | some fg => exact .inr ⟨fg, rfl, rfl⟩

/-- **What one received object does to the node and the call log**, with the reason when the node
leaves it alone (`same`, `mark`). The only proof that opens `ingestLog`. -/
theorem ingestLog_cases {L : Local ep p} {o : Object p.n} {ds : List (Item p.n × Nat)}
    {origin : Origin p.n} {Q : Local ep p → List (LogEntry (params L)) → Prop}
    (same : Dropped L o → Q L [])
    (wait : ¬ Dropped L o → missingDependency L o → ∀ pd,
      (∀ e, e ∈ pd ↔ e ∈ L.pending ∨ e = (o, ds)) → Q { L with pending := pd } [])
    (mark : Ignored L o → ∀ r : Relayed L o, Q {L with seen := o :: L.seen, relay := r} [])
    (message : Passed L o → ∀ m, o.msg = .data (.ac m) → authentic o m → o.carried = [] →
      ∀ r : Relayed L o,
      let S := {L with seen := o :: L.seen, relay := r}
      Q (publish S (some o) (Goldilocks.Node.onMessage S.key S.node S.time m))
        (entries S origin (Goldilocks.Node.onMessage S.key S.node S.time m)))
    (attestation : Passed L o → ∀ a, o.msg = .data (.fg a) → o.auth = .signed a.val .fg →
      a.WellFormed → o.carried = [] → ∀ r : Relayed L o,
      Q {L with
          seen := o :: L.seen, relay := r, node := {L.node with fg := L.node.fg.onAttestation a}}
        (entries L origin (Goldilocks.Node.onAttestation L.node a)))
    (block : Passed L o → ∀ B d, Carries L o ds B d →
      let S := declared {L with seen := o :: L.seen} d
      ¬ (params S).slot S.time < B.slot → ∀ (r : Relayed L o) c v,
      Q {publish S (some o) (Goldilocks.Node.onBlock S.key S.node S.time B) with
          relay := r, certificates := c, reservations := v}
        (entries S origin (Goldilocks.Node.onBlock S.key S.node S.time B))) :
    Q (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  unfold ingestLog
  dsimp only
  split
  · rename_i h; exact same (.inl h)
  rename_i hw
  split
  · rename_i h; exact same (.inr (.inl h))
  rename_i hs
  split
  · rename_i h; exact same (.inr (.inr h))
  rename_i hf
  split
  · rename_i hd
    refine wait (fun h => h.elim hw (·.elim hs hf)) hd _ fun e => ?_
    split
    · rename_i h; exact ⟨.inl, fun h' => h'.elim id fun h' => h' ▸ h⟩
    · simp only [List.mem_append, List.mem_singleton]
  rename_i hd
  have pass : Passed L o := ⟨hw, hs, hf, hd⟩
  let old : Relayed L o := ⟨L.relay, List.subset_cons_self _ _⟩
  let new : Relayed L o := ⟨o :: L.relay, List.Subset.refl _⟩
  split
  · rename_i m hm
    split
    · rename_i h
      have hr : (if ∀ x, m ≠ .observation x then o :: L.relay else L.relay) ⊆ o :: L.relay := by
        split; exacts [new.2, old.2]
      exact message pass m hm h.1 h.2 ⟨_, hr⟩
    · rename_i h
      refine mark ⟨pass, fun m' hm' ha hc => ?_, fun a ha => ?_⟩ old
      · cases hm.symm.trans hm'; exact h ⟨ha, hc⟩
      · cases hm.symm.trans ha
  · rename_i a ha
    split
    · rename_i h
      have := attestation pass a ha h.1 h.2.1 h.2.2 new
      refine (congrArg (Q · _) ?_).mpr this
      exact congrArg (fun x => {L with
        seen := o :: L.seen, relay := o :: L.relay
        node := {L.node with fg := L.node.fg.onAttestation a}, outbox := x})
        (List.append_nil L.outbox)
    · rename_i h
      refine mark ⟨pass, fun m hm => ?_, fun a' ha' hs hw hc => ?_⟩ old
      · cases ha.symm.trans hm
      · cases ha.symm.trans ha'; exact h ⟨hs, hw, hc⟩
  · rename_i h₁ h₂ hb
    refine mark ⟨pass, fun m hm => ?_, fun a ha => ?_⟩ old
    · cases hb.symm.trans hm; exact (h₁ m rfl).elim
    · cases hb.symm.trans ha; exact (h₂ a rfl).elim
  · rename_i i hi
    have ignored : Ignored L o := by
      refine ⟨pass, fun m hm => ?_, fun a ha => ?_⟩
      · cases hi.symm.trans hm
      · cases hi.symm.trans ha
    split
    · rename_i k s dg hk hl
      split
      · rename_i hc
        have := block pass _ _
          ⟨i, k, s, dg, hi, hk, hl, rfl, Option.isNone_iff_eq_none.mp hc.1, hc.2.1, hc.2.2.1,
            hc.2.2.2.1, hc.2.2.2.2, rfl⟩ fun h => hf (.inr (.inr ⟨i, hi, h⟩))
        exact iteInduction (motive := fun x : Local ep p × List (LogEntry (params L)) => Q x.1 x.2)
          (fun _ => this new _ _) (fun _ => this old _ _)
      · exact mark ignored old
    · exact mark ignored old

/-- `ingestLog_cases` for a property that does not depend on why an object is left alone. -/
theorem ingestLog_ind {L : Local ep p} {o : Object p.n} {ds : List (Item p.n × Nat)}
    {origin : Origin p.n} {Q : Local ep p → List (LogEntry (params L)) → Prop}
    (same : Q L [])
    (wait : ¬ Forwarding o → o ∉ L.seen → missingDependency L o → ∀ pd,
      (∀ e, e ∈ pd ↔ e ∈ L.pending ∨ e = (o, ds)) → Q { L with pending := pd } [])
    (mark : Passed L o → ∀ r : Relayed L o, Q {L with seen := o :: L.seen, relay := r} [])
    (message : Passed L o → ∀ m, o.msg = .data (.ac m) → authentic o m → o.carried = [] →
      ∀ r : Relayed L o,
      let S := {L with seen := o :: L.seen, relay := r}
      Q (publish S (some o) (Goldilocks.Node.onMessage S.key S.node S.time m))
        (entries S origin (Goldilocks.Node.onMessage S.key S.node S.time m)))
    (attestation : Passed L o → ∀ a, o.msg = .data (.fg a) → o.auth = .signed a.val .fg →
      a.WellFormed → o.carried = [] → ∀ r : Relayed L o,
      Q {L with
          seen := o :: L.seen, relay := r, node := {L.node with fg := L.node.fg.onAttestation a}}
        (entries L origin (Goldilocks.Node.onAttestation L.node a)))
    (block : Passed L o → ∀ B d, Carries L o ds B d →
      let S := declared {L with seen := o :: L.seen} d
      ¬ (params S).slot S.time < B.slot → ∀ (r : Relayed L o) c v,
      Q {publish S (some o) (Goldilocks.Node.onBlock S.key S.node S.time B) with
          relay := r, certificates := c, reservations := v}
        (entries S origin (Goldilocks.Node.onBlock S.key S.node S.time B))) :
    Q (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 :=
  ingestLog_cases (fun _ => same)
    (fun h => wait (fun hw => h (.inl hw)) fun hs => h (.inr (.inl hs)))
    (fun h => mark h.toPassed) message attestation block

end CallLog

namespace Family

/-- **What one received object does to the node**: `CallLog.ingestLog_ind` for a property of the
state alone. -/
theorem ingest_ind {L : Local ep p} {o : Object p.n} {ds : List (Item p.n × Nat)}
    {Q : Local ep p → Prop} (same : Q L)
    (wait : ¬ Forwarding o → o ∉ L.seen → missingDependency L o → ∀ pd,
      (∀ e, e ∈ pd ↔ e ∈ L.pending ∨ e = (o, ds)) → Q { L with pending := pd })
    (mark : Passed L o → ∀ r : Relayed L o, Q {L with seen := o :: L.seen, relay := r})
    (message : Passed L o → ∀ m, o.msg = .data (.ac m) → authentic o m → o.carried = [] →
      ∀ r : Relayed L o,
      let S := {L with seen := o :: L.seen, relay := r}
      Q (publish S (some o) (Goldilocks.Node.onMessage S.key S.node S.time m)))
    (attestation : Passed L o → ∀ a, o.msg = .data (.fg a) → o.auth = .signed a.val .fg →
      a.WellFormed → o.carried = [] → ∀ r : Relayed L o, Q {L with
        seen := o :: L.seen, relay := r, node := {L.node with fg := L.node.fg.onAttestation a}})
    (block : Passed L o → ∀ B d, Carries L o ds B d → ∀ (r : Relayed L o) c v,
      let S := declared {L with seen := o :: L.seen} d
      Q {publish S (some o) (Goldilocks.Node.onBlock S.key S.node S.time B) with
        relay := r, certificates := c, reservations := v}) : Q (ingest L o ds) := by
  rw [← ingestLog_state L o ds .restart]
  exact ingestLog_ind (Q := fun U _ => Q U) same wait mark message attestation
    fun h B d hc _ => block h B d hc

/-- An object that passes the checks joins `seen`. -/
theorem ingest_seen_of_passed {L : Local ep p} {o : Object p.n} (h : Passed L o)
    (ds : List (Item p.n × Nat)) : (ingest L o ds).seen = o :: L.seen := by
  rw [← ingestLog_state L o ds .restart]
  exact ingestLog_cases (Q := fun U _ => U.seen = o :: L.seen)
    (fun hd => (hd.elim h.wrapper (·.elim h.fresh h.slot)).elim) (fun _ hm => (h.ready hm).elim)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => rfl)

/-- Ingestion does not move the local clock. -/
theorem ingest_time (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (ingest L o ds).time = L.time :=
  ingest_ind (Q := fun U => U.time = L.time) rfl (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)

/-- A property kept by each entry taken off the queue, by each ingest and by each release check is
kept by the retries. -/
theorem retry_ind {Q : Local ep p → Prop}
    (pop : ∀ U q, q.Sublist U.pending → Q U → Q { U with pending := q })
    (ingest : ∀ U o ds, Q U → Q (ingest U o ds)) (release : ∀ U, Q U → Q (release U)) (k : Nat)
    {L : Local ep p} (h : Q L) : Q (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    unfold retry
    split
    · exact h
    · exact ih (release _ (ingest _ _ _ (pop _ _ List.erase_sublist h)))

/-- The same for the processing of one delivered object with its parts. -/
theorem process_ind {Q : Local ep p → Prop} (note : ∀ U os ds, Q U → Q (noteProposals U os ds))
    (pop : ∀ U q, q.Sublist U.pending → Q U → Q { U with pending := q })
    (ingest : ∀ U o ds, Q U → Q (Family.ingest U o ds)) (release : ∀ U, Q U → Q (Family.release U))
    {L : Local ep p} (h : Q L) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    Q (process L o ds) := by
  unfold process
  exact List.foldlRecOn (motive := Q) _ _ (note _ _ _ h) fun U hU x _ =>
    retry_ind pop ingest release _ (release _ (ingest _ _ _ hU))

end Family

end Consensus.EpbsGoldilocks
