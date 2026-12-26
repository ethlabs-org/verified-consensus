module
public import ConsensusLean.Lemmas.Model.Accepted
public import ConsensusLean.Lemmas.Shape.Roles
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Interface
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGSafety
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EngineState
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Reach
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Lemmas.Model.NodeInduction

public section

/-! # Engine signing history before node simulation

Implementation-refinement history for the obligations skeleton. These declarations use
actual engine duty prefixes, never `eventCuts`, `simTrace`, or `GoldilocksRun`. A poll's FG update
is the only signing operation; all other operations preserve the client history, including
restart. Queue provenance and unforgeability give the inverse from seen attestations to signings.

The paper's G0.5 supplies client safety, not the correspondence between engine execution and
client inputs. The latter and the release provenance obligations below have NO PAPER PROOF.
`ProvenanceGuard` derives non-slashable engine signings and the own-object guard from them.
-/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape Node
open Consensus.Model (pubOf)

variable {binding : VoteBinding}

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

private theorem onBlock_record {P : Params} {A : NodeAC P} (self : Fin P.n)
    (st : NodeState A) (t : Time) (B : A.Blk) :
    (Node.onBlock self st t B).1.record = st.record := by
  rcases Node.onBlock_cuts self st t B with ⟨_, he⟩ | ⟨_, ⟨_, he⟩ | ⟨_, ℓ, _, _, he⟩⟩
  · rw [he]
  · rw [he]
  · have hc := Compose.onBlock_chain self st t B
    rw [he] at hc
    cases hc with
    | cons hs hc =>
      cases hc with
      | cons hs' hc =>
        cases hc
        exact hs'.2.2.2.trans hs.2.2.2

private theorem onBlock_reachable {P : Params} {A : NodeAC P} (self : Fin P.n)
    (st : NodeState A) (t : Time) (B : A.Blk) {acp₀ : A.Payload}
    (h : st.fg.Reachable acp₀) : (Node.onBlock self st t B).1.fg.Reachable acp₀ := by
  by_cases ha : Cut.fg (.block B true) ∈ (Node.onBlock self st t B).2
  · obtain ⟨_, fg', hf, he⟩ := Node.mem_onBlock_accepted self st t B ha
    rw [he]
    exact h.tail (Or.inl ⟨B, hf⟩)
  · rw [Node.onBlock_eq_of_not_accepted self st t B ha]
    exact h

private theorem processOne_record {sp : AC.ACParams}
    (hs : List (Header Info × Nat))
    (st : State sp binding) (o : Wire sp.n binding) :
    (processOne hs st o).node.record = st.node.record := by
  rw [processOne_eq]
  split
  · simp only [relayIf, apply]
    split <;> exact onBlock_record _ _ _ _
  · rfl
  · rfl
  · rfl

private theorem recordOwn_record {sp : AC.ACParams}
    (st : State sp binding) (o : Wire sp.n binding) (hs : List (Header Info × Nat)) :
    (recordOwn st o hs).node.record = st.node.record := by
  rw [recordOwn_eq]
  split
  · rfl
  · split
    · exact onBlock_record _ _ _ _
    · rfl
  · rfl

/-- Every canonical receipt handler preserves FG-store reachability. -/
theorem processOne_reachable {sp : AC.ACParams}
    (hs : List (Header Info × Nat))
    (st : State sp binding) (o : Wire sp.n binding)
    (h : st.node.fg.Reachable (goldilocksNode sp).genesisPayload) :
    (processOne hs st o).node.fg.Reachable (goldilocksNode sp).genesisPayload := by
  rw [processOne_eq]
  split
  · simp only [relayIf, apply]
    split <;> exact onBlock_reachable _ _ _ _ h
  · exact h
  · exact h.tail (Or.inr ⟨_, rfl⟩)
  · exact h

private theorem recordOwn_reachable {sp : AC.ACParams}
    (st : State sp binding) (o : Wire sp.n binding) (hs : List (Header Info × Nat))
    (h : st.node.fg.Reachable (goldilocksNode sp).genesisPayload) :
    (recordOwn st o hs).node.fg.Reachable (goldilocksNode sp).genesisPayload := by
  rw [recordOwn_eq]
  split
  · exact h
  · split
    · exact onBlock_reachable _ _ _ _ h
    · exact h
  · exact h

private theorem process_record {sp : AC.ACParams}
    (st : State sp binding) (o : Wire sp.n binding) (hs : List (Header Info × Nat)) :
    (process st o hs).node.record = st.node.record := by
  rw [process_eq]
  dsimp only
  generalize delivered hs st o = os
  induction os generalizing st with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, processOne_record]

private theorem process_reachable {sp : AC.ACParams}
    (st : State sp binding) (o : Wire sp.n binding) (hs : List (Header Info × Nat))
    (h : st.node.fg.Reachable (goldilocksNode sp).genesisPayload) :
    (process st o hs).node.fg.Reachable (goldilocksNode sp).genesisPayload := by
  rw [process_eq]
  dsimp only
  generalize delivered hs st o = os
  induction os generalizing st with
  | nil => exact h
  | cons x xs ih => exact ih _ (processOne_reachable hs st x h)

private def HasHistory {sp : AC.ACParams}
    (key : Fin sp.n) (st : State sp binding) (signed : FG.Att sp.n → Prop := fun _
        => False) : Prop :=
  st.self = key ∧ st.node.fg.Reachable (goldilocksNode sp).genesisPayload ∧
    ∃ inputs : List (FG.ChainState sp.n), FG.EntryInputs sp.toParams.fg inputs ∧
      st.node.record = (FG.Record.run key FG.Record.empty inputs).1 ∧
      ∀ a, signed a → a ∈ (FG.Record.run key FG.Record.empty inputs).2

/-- An attestation is the one the FG update signs exactly when `fg_attest` creates it for the source
that `ac_to_fg` returns. -/
private theorem fgSigned_iff {sp : AC.ACParams} {st : State sp binding} {a : FG.Att sp.n} :
    fgSigned st = some a ↔ ∃ C Λ', (Node.acToFG st.node st.now).2.2 = some C ∧
      (Node.acToFG st.node st.now).1.fg.attest (Node.acToFG st.node st.now).1.record
        st.self C = some (a, Λ') := by
  rw [fgSigned_eq]
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨C, hC, ⟨a', Λ'⟩, ha, rfl⟩
    exact ⟨C, Λ', hC, ha⟩
  · rintro ⟨C, Λ', hC, ha⟩
    exact ⟨C, hC, (a, Λ'), ha, rfl⟩

/-- The FG update adds the attestation it signs to the client history. -/
private theorem history_fgUpdate {sp : AC.ACParams} {key : Fin sp.n} {st : State sp binding}
    {signed : FG.Att sp.n → Prop} (h : HasHistory key st signed)
    (release : Fin sp.n → Time → Bool) :
    HasHistory key (fgUpdate st release) (fun a => signed a ∨ fgSigned st = some a) := by
  obtain ⟨hk, hr, ins, hi, he, hout⟩ := h
  have hself := (fgUpdate_self (release := release) st).trans hk
  cases hs : fgSigned st with
  | none =>
    refine ⟨hself, ?_, ins, hi, ?_, fun a ha => hout a (ha.resolve_right nofun)⟩ <;>
      simp only [fgUpdate_eq] <;> split <;> try assumption
    all_goals
      rename_i C hC
      split
      · assumption
      · rename_i a Λ' ha
        exact absurd (fgSigned_iff.2 ⟨C, Λ', hC, ha⟩) (by rw [hs]; nofun)
  | some a =>
    obtain ⟨C, Λ', hC, ha⟩ := fgSigned_iff.1 hs
    let σ := st.node.fg.σ (st.node.fg.σ C.root).Th
    have hsign : st.node.record.createAtt st.self σ = some (a, Λ') := ha
    have hrun : FG.Record.run key FG.Record.empty (ins ++ [σ]) =
        (Λ', (FG.Record.run key FG.Record.empty ins).2 ++ [a]) := by
      rw [Store.run_append, ← he, ← hk, hsign]
    refine ⟨hself, ?_, ins ++ [σ], ?_, ?_, ?_⟩
    · simp only [fgUpdate_eq, hC, ha]
      split
      · exact hr.tail (Or.inr ⟨a, rfl⟩)
      · exact hr
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hi x hx
      · obtain rfl := List.mem_singleton.mp hx
        exact Store.entry_input hr _
    · simp only [fgUpdate_eq, hC, ha, hrun]
      split <;> rfl
    · intro b hb
      rw [hrun]
      rcases hb with hb | hb
      · exact List.mem_append_left _ (hout b hb)
      · exact List.mem_append_right _ (List.mem_singleton.2 (Option.some.inj hb).symm)

/-- The flush of a batch poll keeps the history: it changes only `held` and the pool, through the
own `on_attestation`. -/
private theorem history_heldDrain {sp : AC.ACParams}
    {key : Fin sp.n}
    {st : State sp binding} {signed : FG.Att sp.n → Prop} (h : HasHistory key st signed) :
    HasHistory key (heldDrain st) signed := by
  obtain ⟨hk, hr, ins, hi, he, hout⟩ := h
  have hreach : ∀ (l : List (FG.Att sp.n)) (n : NodeState (goldilocksNode sp)),
      n.fg.Reachable (goldilocksNode sp).genesisPayload →
      (l.foldl (fun n a => (Node.onAttestation n a).1) n).fg.Reachable
        (goldilocksNode sp).genesisPayload := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun n h => ih _ (h.tail (Or.inr ⟨a, rfl⟩))
  obtain ⟨atts, hd⟩ := heldDrain_eq st
  refine ⟨(heldDrain_self st).trans hk, ?_, ins, hi, ?_, hout⟩
  · rw [heldDrain_node]
    exact hreach _ _ hr
  · rw [hd]
    exact he

/-- A batch poll adds the attestation its FG update signs, when one is due, to the history. -/
private theorem history_pollBatch {sp : AC.ACParams} {key : Fin sp.n} {st : State sp binding}
    {signed : FG.Att sp.n → Prop} (h : HasHistory key st signed)
    (t : Time) (release : Fin sp.n → Time → Bool) :
    HasHistory key (pollBatch st t release).1
      (fun a => signed a ∨ st.fgDue = true ∧ fgSigned st = some a) := by
  have hpoll : ∀ st : State sp binding, HasHistory key st signed →
      HasHistory key (poll st t release).1
        (fun a => signed a ∨ st.fgDue = true ∧ fgSigned st = some a) := by
    intro st h
    have hup : HasHistory key (if st.fgDue then fgUpdate st release else st)
        (fun a => signed a ∨ st.fgDue = true ∧ fgSigned st = some a) := by
      split
      · rename_i hd
        simpa only [hd, true_and] using history_fgUpdate h release
      · rename_i hd
        simpa only [hd, Bool.false_eq_true, false_and, or_false] using h
    simp only [poll]
    split <;> exact hup
  rw [pollBatch_fst]
  split
  · have h' := hpoll _ (history_heldDrain h)
    rwa [heldDrain_fgDue, fgSigned_heldDrain] at h'
  · exact hpoll st h

/-- Duty `d` signs `a` at the engine node `nd`: a selected poll with the FG update due. -/
private def Signs (v : V) (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (d : (Model.protoOf (compiled (goldilocks S)) E).Duty) (a : FG.Att (Fintype.card V)) :
    Prop :=
  ∃ k : Nat, d = .poll k ∧ rho.ownKey v ∈ rho.sel .poll ∧
    (nd.st.1 hn).fgDue = true ∧ fgSigned (nd.st.1 hn) = some a

/-- An actual duty-prefix boundary after `p` duties of event `i`.
The tick prefix starts after clock/mempool installation, and the delivery prefix after processing
the object and adding it to `seen`. Prefixes use `rho.runDuties`, hence actual `rho.dutyStep`
effects and release guards, not an assumed node-handler replay. At `p = 0` this is the actual
post-clock/post-process state, NEVER the pre-event state. Restart has no duty prefix; its
record boundary is handled separately by `engine_event_signing_history`. -/
inductive EngineDutyCut (v : V) (i p : Nat) :
    Model.Node (Model.protoOf (compiled (goldilocks S)) E) → Prop where
  | tick {t : Time} (he : rho.events[i]? = some (.tick v t))
      (hw : E.awake v t = true)
      (hp : p ≤ ((Model.protoOf (compiled (goldilocks S)) E).duties t).length) :
      EngineDutyCut v i p
        (rho.runDuties v
          ⟨(Model.protoOf (compiled (goldilocks S)) E).clock (rho.stateBefore i v).st t
            (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
          (((Model.protoOf (compiled (goldilocks S)) E).duties t).take p)).1
  | deliver {t : Time} {o : (Model.protoOf (compiled (goldilocks S)) E).Object}
      (he : rho.events[i]? = some (.deliver v o t))
      (hp : p ≤ ((Model.protoOf (compiled (goldilocks S)) E).deliverDuties t).length) :
      EngineDutyCut v i p
        (rho.runDuties v
          ⟨(Model.protoOf (compiled (goldilocks S)) E).process (rho.stateBefore i v).st o
            (Model.digests rho.hash o), (rho.stateBefore i v).seen ++ [o]⟩
          (((Model.protoOf (compiled (goldilocks S)) E).deliverDuties t).take p)).1

/-- An attestation actually generated by the FG update of a scheduled poll. The index `p`
names that poll, not a simulated cut. The engine's poll selection must authorize this duty;
this explicit guard also fits the proposed selection-aware duty semantics. -/
def EngineSignsAt (v : V) (i p : Nat) (a : FG.Att (Fintype.card V)) : Prop :=
  ∃ nd, EngineDutyCut S rho v i p nd ∧
    ∃ k : Nat,
      ((∃ t, rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
          ((Model.protoOf (compiled (goldilocks S)) E).duties t)[p]? = some (.poll k)) ∨
        ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
          ((Model.protoOf (compiled (goldilocks S)) E).deliverDuties t)[p]? = some (.poll k)) ∧
      rho.ownKey v ∈ rho.sel .poll ∧
      (nd.st.1 hn).fgDue = true ∧
      ∃ C Λ', (Node.acToFG (nd.st.1 hn).node (nd.st.1 hn).now).2.2 = some C ∧
        (Node.acToFG (nd.st.1 hn).node (nd.st.1 hn).now).1.fg.attest
          (Node.acToFG (nd.st.1 hn).node (nd.st.1 hn).now).1.record (nd.st.1 hn).self C =
            some (a, Λ')

/-- What an engine signing is (`EngineSignsAt`, unfolded). -/
theorem engineSignsAt_iff (v : V) (i p : Nat) (a : FG.Att (Fintype.card V)) :
    EngineSignsAt S rho hn v i p a ↔ ∃ nd, EngineDutyCut S rho v i p nd ∧
      ∃ k : Nat,
        ((∃ t, rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
            ((Model.protoOf (compiled (goldilocks S)) E).duties t)[p]? = some (.poll k)) ∨
          ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
            ((Model.protoOf (compiled (goldilocks S)) E).deliverDuties t)[p]? = some (.poll k)) ∧
        rho.ownKey v ∈ rho.sel .poll ∧
        (nd.st.1 hn).fgDue = true ∧
        ∃ C Λ', (Node.acToFG (nd.st.1 hn).node (nd.st.1 hn).now).2.2 = some C ∧
          (Node.acToFG (nd.st.1 hn).node (nd.st.1 hn).now).1.fg.attest
            (Node.acToFG (nd.st.1 hn).node (nd.st.1 hn).now).1.record (nd.st.1 hn).self C =
              some (a, Λ') := Iff.rfl

/-- The signings of an awake tick are those of its duties. -/
private theorem signsAt_tick {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (hw : E.awake v t = true) (q : Nat)
    (a : FG.Att (Fintype.card V)) :
    EngineSignsAt S rho hn v i q a ↔
      ∃ d, ((Model.protoOf (compiled (goldilocks S)) E).duties t)[q]? = some d ∧
        Signs S rho hn v (rho.runDuties v
          ⟨(Model.protoOf (compiled (goldilocks S)) E).clock (rho.stateBefore i v).st t
            (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
          (((Model.protoOf (compiled (goldilocks S)) E).duties t).take q)).1 d a := by
  constructor
  · rintro ⟨nd, hc, k, hk, hsel, hdue, hs⟩
    cases hc with
    | tick he' hw hp =>
      cases Option.some.inj (he'.symm.trans he)
      rcases hk with ⟨t', he'', _, hlookup⟩ | ⟨t', o, he'', _⟩
      · cases Option.some.inj (he''.symm.trans he)
        exact ⟨.poll k, hlookup, k, rfl, hsel, hdue, fgSigned_iff.2 hs⟩
      · cases Option.some.inj (he''.symm.trans he)
    | deliver he' hp => cases Option.some.inj (he'.symm.trans he)
  · rintro ⟨_, hd, k, rfl, hsel, hdue, hs⟩
    exact ⟨_, .tick he hw (List.getElem?_eq_some_iff.mp hd).1.le, k, Or.inl ⟨t, he, hw, hd⟩, hsel,
      hdue, fgSigned_iff.1 hs⟩

/-- The signings of a delivery are those of its duties. -/
private theorem signsAt_deliver {v : V} {i : Nat} {t : Time} {o}
    (he : rho.events[i]? = some (.deliver v o t)) (q : Nat) (a : FG.Att (Fintype.card V)) :
    EngineSignsAt S rho hn v i q a ↔
      ∃ d, ((Model.protoOf (compiled (goldilocks S)) E).deliverDuties t)[q]? = some d ∧
        Signs S rho hn v (rho.runDuties v
          ⟨(Model.protoOf (compiled (goldilocks S)) E).process (rho.stateBefore i v).st o
            (Model.digests rho.hash o), (rho.stateBefore i v).seen ++ [o]⟩
          (((Model.protoOf (compiled (goldilocks S)) E).deliverDuties t).take q)).1 d a := by
  constructor
  · rintro ⟨nd, hc, k, hk, hsel, hdue, hs⟩
    cases hc with
    | tick he' hw hp => cases Option.some.inj (he'.symm.trans he)
    | deliver he' hp =>
      cases Option.some.inj (he'.symm.trans he)
      rcases hk with ⟨t', he'', _, _⟩ | ⟨t', o', he'', hlookup⟩
      · cases Option.some.inj (he''.symm.trans he)
      · cases Option.some.inj (he''.symm.trans he)
        exact ⟨.poll k, hlookup, k, rfl, hsel, hdue, fgSigned_iff.2 hs⟩
  · rintro ⟨_, hd, k, rfl, hsel, hdue, hs⟩
    exact ⟨_, .deliver he (List.getElem?_eq_some_iff.mp hd).1.le, k, Or.inr ⟨t, o, he, hd⟩, hsel,
      hdue, fgSigned_iff.1 hs⟩

private theorem emitted_no_att {sp : AC.ACParams}
    (cs : List (Cut (goldilocksNode sp))) (a : WireAtt) :
    Body.att a ∉ emitted cs := by
  simp only [emitted, List.mem_flatMap]
  rintro ⟨c, _, hc⟩
  cases c with
  | fg _ => exact List.not_mem_nil hc
  | ac l =>
    obtain ⟨e, _, he⟩ := List.mem_map.mp hc
    cases he

private theorem apply_att {sp : AC.ACParams}
    (st : State sp binding)
    (origin) (r) (a : WireAtt) :
    Body.att a ∈ (apply st origin r).outbox ↔ Body.att a ∈ st.outbox := by
  simp only [apply, List.mem_append, emitted_no_att, or_false]

private theorem processOne_att {sp : AC.ACParams}
    (hs) (st : State sp binding) (o)
        (a : WireAtt) :
    Body.att a ∈ (processOne hs st o).outbox ↔ Body.att a ∈ st.outbox := by
  rw [processOne_eq]
  split
  · simp only [relayIf]
    split <;> exact apply_att st none _ a
  · exact apply_att st (some o) _ a
  · exact apply_att st none _ a
  · rfl

private theorem recordOwn_att {sp : AC.ACParams}
    (st : State sp binding) (o) (hs)
        (a : WireAtt) :
    Body.att a ∈ (recordOwn st o hs).outbox ↔ Body.att a ∈ st.outbox := by
  rw [recordOwn_eq]
  split
  · rfl
  · split
    · exact apply_att _ _ _ _
    · rfl
  · rfl

private theorem process_att {sp : AC.ACParams}
    (st : State sp binding) (o) (hs)
        (a : WireAtt) :
    Body.att a ∈ (process st o hs).outbox ↔ Body.att a ∈ st.outbox := by
  rw [process_eq]
  dsimp only
  generalize delivered hs st o = os
  induction os generalizing st with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, processOne_att]

private theorem propose_att {sp : AC.ACParams}
    (st : State sp binding) (s) (a : WireAtt) :
    Body.att a ∈ (propose st s).1.outbox ↔ Body.att a ∈ st.outbox := by
  rw [propose_eq]
  dsimp only
  split <;> rfl

private theorem nodeTick_att {sp : AC.ACParams}
    (st : State sp binding) (a : WireAtt)
    {sign : Fin sp.n → Time → Bool} :
    Body.att a ∈ (nodeTick st sign).outbox ↔ Body.att a ∈ st.outbox := by
  rw [nodeTick_eq (sign := _)]
  split
  · exact apply_att st none _ a
  · rfl

private theorem restore_att {sp : AC.ACParams}
    (st : State sp binding) (k t) (a : WireAtt) :
    Body.att a ∈ (restore k st t).outbox ↔ Body.att a ∈ st.outbox := by
  rw [restore_eq]
  exact apply_att { st with self := k, now := t } none _ a

theorem createAtt_val {n : Nat} {Λ Λ' : FG.Record} {v : Fin n} {σ : FG.ChainState n}
    {a : FG.Att n} (h : Λ.createAtt v σ = some (a, Λ')) : a.val = v := by
  exact (FG.Record.createAtt_some h).1

/-- Every attestation body queued in `outbox`, and every attestation in `held`, is the node's
own and satisfies `signed`. -/
private def Queued {sp : AC.ACParams}
    (st : State sp binding) (signed : FG.Att sp.n → Prop) : Prop :=
  (∀ w, Body.att w ∈ st.outbox → ∃ a, w = encodeAtt a ∧ a.val = st.self ∧ signed a) ∧
    ∀ a ∈ st.held, a.val = st.self ∧ signed a

private theorem queued_mono {sp : AC.ACParams}
    {st : State sp binding}
    {p q : FG.Att sp.n → Prop} (h : Queued st p) (hp : ∀ a, p a → q a) : Queued st q :=
  ⟨fun w hw => (h.1 w hw).imp fun a ⟨he, hv, ha⟩ => ⟨he, hv, hp a ha⟩,
    fun a ha => ⟨(h.2 a ha).1, hp a (h.2 a ha).2⟩⟩

private theorem poll_queued {sp : AC.ACParams}
    (st : State sp binding) (t : Time)
    (release : Fin sp.n → Time → Bool) {signed : FG.Att sp.n → Prop} (h : Queued st signed) :
    let p := fun a => signed a ∨ st.fgDue = true ∧ fgSigned st = some a
    Queued (poll st t release).1 p ∧ ∀ w cs, (poll st t release).2 = some (.att w, cs) →
      ∃ a, w = encodeAtt a ∧ cs = [] ∧ a.val = st.self ∧ p a := by
  let p := fun a => signed a ∨ st.fgDue = true ∧ fgSigned st = some a
  have hold : Queued st p := queued_mono h (fun _ => Or.inl)
  have hpre : Queued (if st.fgDue then fgUpdate st release else st) p := by
    split
    · rename_i hd
      have hfresh (a) (ha : a ∈ (fgSigned st).toList) : a.val = st.self ∧ p a := by
        have hs := Option.mem_toList.mp ha
        obtain ⟨_, _, _, hatt⟩ := fgSigned_iff.1 hs
        exact ⟨createAtt_val hatt, Or.inr ⟨hd, hs⟩⟩
      constructor
      · intro w hw
        rw [fgUpdate_outbox] at hw
        rw [fgUpdate_self]
        rcases List.mem_append.mp hw with hw | hw
        · exact hold.1 w hw
        split at hw
        · obtain ⟨a, ha, he⟩ := List.mem_map.mp hw
          exact ⟨a, (Body.att.inj he).symm, hfresh a ha⟩
        · exact absurd hw List.not_mem_nil
      · intro a ha
        rw [fgUpdate_held] at ha
        rw [fgUpdate_self]
        rcases List.mem_append.mp ha with ha | ha
        · exact hold.2 a ha
        split at ha
        · exact absurd ha List.not_mem_nil
        · exact hfresh a ha
    · exact hold
  have hself : (if st.fgDue then fgUpdate st release else st).self = st.self := by
    split
    · exact fgUpdate_self (release := release) st
    · rfl
  simp only [poll]
  split
  · exact ⟨⟨hpre.1, fun a ha => (hpre.2 a ha)⟩, by intro w cs he; cases he⟩
  · rename_i b rest he
    constructor
    · exact ⟨fun w hw => hpre.1 w (by rw [he]; exact List.mem_cons_of_mem b hw), hpre.2⟩
    · intro w cs hp
      cases hp
      obtain ⟨a, hw, hv, hs⟩ := hpre.1 w (by rw [he]; exact List.mem_cons_self)
      exact ⟨a, hw, rfl, hv.trans hself, hs⟩

/-- **The batch poll's attestation candidates.** Every attestation body a batch poll emits, its
ordinary emission or a flushed held attestation, is the node's own and either satisfied `signed`
before the poll or was generated by this poll's FG update; the queues it leaves keep the same
property. Forwarding and vote envelopes are not attestation bodies. -/
private theorem pollBatch_queued {sp : AC.ACParams}
    (st : State sp binding) (t : Time)
    (release : Fin sp.n → Time → Bool) {signed : FG.Att sp.n → Prop} (h : Queued st signed) :
    let p := fun a => signed a ∨ st.fgDue = true ∧ fgSigned st = some a
    Queued (pollBatch st t release).1 p ∧ ∀ w cs, (Body.att w, cs) ∈ (pollBatch st t release).2 →
      ∃ a, w = encodeAtt a ∧ cs = [] ∧ a.val = st.self ∧ p a := by
  dsimp only
  set st₀ := if (release st.self st.now && st.ticked) = true then heldDrain st else st with hst₀
  have hflush : Queued st₀ signed := by
    rw [hst₀]
    split
    · refine ⟨?_, fun _ ha => absurd (heldDrain_held st ▸ ha) List.not_mem_nil⟩
      rw [heldDrain_outbox, heldDrain_self]
      exact h.1
    · exact h
  have hfields : st₀.self = st.self ∧ st₀.fgDue = st.fgDue ∧ fgSigned st₀ = fgSigned st := by
    rw [hst₀]
    split
    · exact ⟨heldDrain_self st, heldDrain_fgDue st, fgSigned_heldDrain st⟩
    · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hself, hdue, hfg⟩ := hfields
  have hpoll := poll_queued st₀ t release hflush
  have himp (a) : (signed a ∨ st₀.fgDue = true ∧ fgSigned st₀ = some a) →
      signed a ∨ st.fgDue = true ∧ fgSigned st = some a := by
    rw [hdue, hfg]
    exact id
  refine ⟨?_, fun w cs hm => ?_⟩
  · rw [pollBatch_fst]
    exact queued_mono hpoll.1 himp
  rw [pollBatch_snd] at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hm | hm) | hm) | hm
  · obtain ⟨a, hw, hcs, hv, ha⟩ := hpoll.2 w cs (Option.mem_toList.mp hm)
    exact ⟨a, hw, hcs, hv.trans hself, himp a ha⟩
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hm
    cases he
  · obtain ⟨_, _, he⟩ := List.mem_map.mp hm
    cases he
  · split at hm
    · obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
      obtain ⟨hw, rfl⟩ := Prod.mk.inj he
      exact ⟨a, (Body.att.inj hw).symm, rfl, (h.2 a ha).1, Or.inl (h.2 a ha).2⟩
    · exact absurd hm List.not_mem_nil

/-- The attestations signed so far are outputs of the node's client run, and every attestation it
queues or holds is its own and among them. -/
private def Tracked {sp : AC.ACParams} (key : Fin sp.n) (st : State sp binding)
    (signed : FG.Att sp.n → Prop) : Prop :=
  HasHistory key st signed ∧ Queued st signed

/-- A step that keeps the key, the record and the held queue and queues no new attestation body
keeps `Tracked`. -/
private theorem Tracked.step {sp : AC.ACParams} {key : Fin sp.n} {st st' : State sp binding}
    {p : FG.Att sp.n → Prop} (h : Tracked key st p) (hs : st'.self = st.self)
    (hr : st'.node.fg.Reachable (goldilocksNode sp).genesisPayload)
    (he : st'.node.record = st.node.record)
    (ho : ∀ w, Body.att w ∈ st'.outbox → Body.att w ∈ st.outbox) (hh : st'.held = st.held) :
    Tracked key st' p := by
  obtain ⟨⟨hk, -, ins, hi, he', hout⟩, h⟩ := h
  exact ⟨⟨hs.trans hk, hr, ins, hi, he.trans he', hout⟩,
    fun w hw => (h.1 w (ho w hw)).imp fun _ ⟨he, hv, ha⟩ => ⟨he, hv.trans hs.symm, ha⟩,
    fun a ha => ⟨(h.2 a (hh ▸ ha)).1.trans hs.symm, (h.2 a (hh ▸ ha)).2⟩⟩

private theorem Tracked.process {sp : AC.ACParams} {key : Fin sp.n} {p : FG.Att sp.n → Prop}
    {st : State sp binding} (h : Tracked key st p) (o hs) : Tracked key (process st o hs) p :=
  h.step (process_self _ _ _) (process_reachable _ _ _ h.1.2.1) (process_record _ _ _)
    (fun w => (process_att _ _ _ w).mp) (process_held _ _ _)

omit [DecidableEq V] in
/-- Releases sign nothing and queue no attestation. -/
private theorem tracked_release {key k : Fin (Fintype.card V)} {p : FG.Att (Fintype.card V) → Prop}
    {nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)} (cs)
    (h : Tracked key (shapeOf S hn nd) p) :
    Tracked key (shapeOf S hn (Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E)
      rho.hash k nd cs).1) p :=
  releaseAll_pres S rho hn (fun st => Tracked (sp := S.params (pubOf E) hn) key st p)
    (fun st o hs h =>
    h.step (recordOwn_self _ _ _) (recordOwn_reachable _ _ _ h.1.2.1) (recordOwn_record _ _ _)
      (fun w => (recordOwn_att st o hs w).mp) (recordOwn_held _ _ _)) k nd cs h

omit [DecidableEq V] in
/-- A duty adds what it signs. -/
private theorem tracked_duty {v : V} {signed : FG.Att (Fintype.card V) → Prop}
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (d)
    (h : Tracked (rho.ownKey v) (shapeOf S hn nd) signed) :
    Tracked (rho.ownKey v) (shapeOf S hn (rho.dutyStep v nd d).1)
      (fun a => signed a ∨ Signs S rho hn v nd d a) := by
  by_cases hd : ∃ k, d = .poll k ∧ rho.ownKey v ∈ rho.sel .poll
  · obtain ⟨k, rfl, hsel⟩ := hd
    have hset : (fun a => signed a ∨ Signs S rho hn v nd (.poll k) a) = fun a =>
        signed a ∨ (shapeOf S hn nd).fgDue = true ∧ fgSigned (shapeOf S hn nd) = some a :=
      funext fun a => propext (or_congr_right
        ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨k, rfl, hsel, h⟩⟩)
    rw [hset, dutyStep_poll S rho hn v nd k hsel]
    exact ⟨history_pollBatch h.1 _ _, (pollBatch_queued _ _ _ h.2).1⟩
  · have hset : (fun a => signed a ∨ Signs S rho hn v nd d a) = signed :=
      funext fun a => propext ⟨fun h => h.resolve_right
        fun ⟨k, hk, hsel, _⟩ => hd ⟨k, hk, hsel⟩, Or.inl⟩
    rw [hset]
    erw [Model.Run.dutyStep_send]
    split
    swap
    · exact h
    rename_i hsel
    apply tracked_release
    cases d with
    | act s k => exact h
    | propose s hs =>
      change Tracked _ ((Shape.send ((goldilocks S) (pubOf E)) nd.st (.propose s hs)).1.1 hn) _
      rw [shapeOf_act_propose S hn]
      refine h.step (propose_self _ s) ?_ ?_ (fun w => (propose_att _ s w).mp) (propose_held _ s)
      · rw [propose_eq]; dsimp only; split <;> exact h.1.2.1
      · rw [propose_eq]; dsimp only; split <;> rfl
    | pollPropose t =>
      change Tracked _ ((Shape.send ((goldilocks S) (pubOf E)) nd.st (.pollPropose t)).1.1 hn) _
      rw [shapeOf_act_pollPropose S hn]
      refine h.step (nodeTick_self (nd.st.1 hn)) ?_ ?_ (fun w => (nodeTick_att _ w).mp)
        (nodeTick_held (nd.st.1 hn))
      · change (nodeTick (nd.st.1 hn) (S.sign (pubOf E))).node.fg.Reachable _
        rw [nodeTick_eq (sign := _)]; split <;> exact h.1.2.1
      · change (nodeTick (nd.st.1 hn) (S.sign (pubOf E))).node.record = _
        rw [nodeTick_eq (sign := _)]; split <;> rfl
    | poll k => exact (hd ⟨k, rfl, hsel⟩).elim

omit [DecidableEq V] in
/-- A duty list adds what each duty signs at its own prefix. -/
private theorem tracked_duties {v : V} {signed : FG.Att (Fintype.card V) → Prop}
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (ds)
    (h : Tracked (rho.ownKey v) (shapeOf S hn nd) signed) :
    Tracked (rho.ownKey v) (shapeOf S hn (rho.runDuties v nd ds).1)
      (fun a => signed a ∨ ∃ q d, ds[q]? = some d ∧
        Signs S rho hn v (rho.runDuties v nd (ds.take q)).1 d a) := by
  induction ds using List.reverseRecOn with
  | nil =>
    simp only [List.getElem?_nil, reduceCtorEq, false_and, exists_false, or_false]
    exact h
  | append_singleton ds d ih =>
    rw [runDuties_fst_append]
    refine cast (congrArg (Tracked _ _) (funext fun a => propext ?_)) (tracked_duty S rho hn _ d ih)
    rw [or_assoc]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (⟨q, d', hq, hs⟩ | hs)
      · have hlt : q < ds.length := (List.getElem?_eq_some_iff.mp hq).1
        exact ⟨q, d', by simpa [List.getElem?_append, hlt] using hq,
          by simpa only [List.take_append_of_le_length hlt.le] using hs⟩
      · exact ⟨ds.length, d, by simp, by simpa using hs⟩
    · rintro ⟨q, d', hq, hs⟩
      by_cases hlt : q < ds.length
      · exact Or.inl ⟨q, d', by simpa [List.getElem?_append, hlt] using hq,
          by simpa only [List.take_append_of_le_length hlt.le] using hs⟩
      · have hb := (List.getElem?_eq_some_iff.mp hq).1
        obtain rfl : q = ds.length := by
          simp only [List.length_append, List.length_singleton] at hb; omega
        obtain rfl : d = d' := by simpa using hq
        exact Or.inr (by simpa using hs)

/-- At every event boundary the node tracks the signings of the earlier events. -/
private theorem tracked_before (v : V) (i : Nat) :
    Tracked (rho.ownKey v) (shapeOf S hn (rho.stateBefore i v))
      (fun a => ∃ j q, j < i ∧ EngineSignsAt S rho hn v j q a) := by
  -- the signings before `i + 1` are those before `i` and those of event `i`
  have split (i : Nat) : (fun a => ∃ j q, j < i + 1 ∧ EngineSignsAt S rho hn v j q a) =
      fun a => (∃ j q, j < i ∧ EngineSignsAt S rho hn v j q a) ∨
        ∃ q, EngineSignsAt S rho hn v i q a := by
    refine funext fun a => propext ⟨?_, ?_⟩
    · rintro ⟨j, q, hj, hs⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact Or.inl ⟨j, q, h, hs⟩
      · exact Or.inr ⟨q, hs⟩
    · rintro (⟨j, q, hj, hs⟩ | ⟨q, hs⟩)
      · exact ⟨j, q, Nat.lt_succ_of_lt hj, hs⟩
      · exact ⟨i, q, Nat.lt_succ_self i, hs⟩
  have quiet {i : Nat} (h : ∀ nd p, ¬ EngineDutyCut S rho v i p nd) :
      (fun a => ∃ j q, j < i + 1 ∧ EngineSignsAt S rho hn v j q a) =
        fun a => ∃ j q, j < i ∧ EngineSignsAt S rho hn v j q a := by
    rw [split]
    exact funext fun a => propext (or_iff_left fun ⟨q, nd, hc, _⟩ => h nd q hc)
  refine rho.node_induction v (Q := fun i nd => Tracked (rho.ownKey v) (shapeOf S hn nd)
    (fun a => ∃ j q, j < i ∧ EngineSignsAt S rho hn v j q a)) ?_ (fun i nd hi ih => ?_)
    (fun i t he ih => ?_) (fun i o t he ih => ?_) (fun i t he ih => ?_) i
  · exact ⟨⟨rfl, .refl, [], (fun _ hx => absurd hx List.not_mem_nil), rfl,
      fun a ⟨_, _, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  · rw [quiet fun nd p hc => ?_]
    · exact ih
    · cases hc with
      | tick he hw hp => exact hi _ he rfl
      | deliver he hp => exact hi _ he rfl
  · simp only [Model.Run.tick]
    split
    · rename_i hw
      apply tracked_release
      simp only [split, signsAt_tick S rho hn he hw]
      exact tracked_duties S rho hn _ _ ih
    · rename_i hw
      rw [quiet fun nd p hc => ?_]
      · exact ih
      · cases hc with
        | tick he' hw' hp =>
          cases Option.some.inj (he'.symm.trans he)
          exact hw hw'
        | deliver he' hp => cases Option.some.inj (he'.symm.trans he)
  · simp only [Model.Run.deliver]
    apply tracked_release
    simp only [split, signsAt_deliver S rho hn he]
    exact tracked_duties S rho hn _ _ (ih.process _ _)
  · rw [quiet fun nd p hc => ?_]
    · exact ih.step ih.1.1.symm ih.1.2.1 rfl (fun w => (restore_att _ _ _ w).mp)
        (restore_held _ _ _)
    · cases hc with
      | tick he' hw hp => cases Option.some.inj (he'.symm.trans he)
      | deliver he' hp => cases Option.some.inj (he'.symm.trans he)

/-- The FG store at every engine event boundary is reachable, independently of wire validity. -/
theorem stateAt_fg_reachable (v : V) (i : Nat) :
    (stateAt S rho hn v i).node.fg.Reachable
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload := by
  simpa only [stateAt_eq] using (tracked_before S rho hn v i).1.2.1

/-- **Implementation event-boundary history.** This is the pre-event
version of the duty-prefix invariant. Initial state has the empty record; clock, processing,
gossip and releases preserve it, and each actual selected poll's FG update appends its entry
input. Restart preserves the durable record. The event/duty induction uses neither execution
validity nor honesty; these interface arguments are retained for callers. -/
theorem engine_event_signing_history (_hv : rho.StructuralValid) {v : V}
    (_hv' : v ∉ rho.faultyAt 0) (i : Nat) :
    ∃ inputs, FG.EntryInputs (S.params (pubOf E) hn).toParams.fg inputs ∧
      (stateAt S rho hn v i).node.record =
        (FG.Record.run (rho.ownKey v) FG.Record.empty inputs).1 ∧
      ∀ j q a, j < i → EngineSignsAt S rho hn v j q a →
        a ∈ (FG.Record.run (rho.ownKey v) FG.Record.empty inputs).2 := by
  rw [stateAt_eq]
  obtain ⟨_, _, ins, hi, hr, hout⟩ := (tracked_before S rho hn v i).1
  exact ⟨ins, hi, hr, fun j q a hj hs => hout a ⟨j, q, hj, hs⟩⟩

/-- The event-boundary signing history (`engine_event_signing_history`) without its unused
interface arguments: every engine signing before event `i` is an output of a client run on entry
inputs. -/
private theorem engine_signing_history (v : V) (i : Nat) :
    ∃ inputs, FG.EntryInputs (S.params (pubOf E) hn).toParams.fg inputs ∧
      ∀ j q a, j < i → EngineSignsAt S rho hn v j q a →
        a ∈ (FG.Record.run (rho.ownKey v) FG.Record.empty inputs).2 := by
  obtain ⟨_, _, ins, hi, -, hout⟩ := (tracked_before S rho hn v i).1
  exact ⟨ins, hi, fun j q a hj hs => hout a ⟨j, q, hj, hs⟩⟩

private theorem run_wellFormed {P : Params} {v : Fin P.n} :
    ∀ (inputs : List (FG.ChainState P.n)) (Λ : FG.Record), FG.EntryInputs P.fg inputs →
      ∀ a ∈ (FG.Record.run v Λ inputs).2, a.WellFormed
  | [], _, _, a, ha => by simp [FG.Record.run] at ha
  | σe :: rest, Λ, hi, a, ha => by
    have hrest : FG.EntryInputs P.fg rest := fun x hx => hi x (List.mem_cons_of_mem _ hx)
    simp only [FG.Record.run] at ha
    split at ha
    · exact run_wellFormed rest Λ hrest a ha
    · rename_i a' Λ' hc
      rcases List.mem_cons.mp ha with rfl | ha
      · obtain ⟨h1, h2, h3⟩ := hi σe List.mem_cons_self
        exact Compose.createAtt_wellFormed h1 h2 h3 hc
      · exact run_wellFormed rest Λ' hrest a ha

/-- An attestation an engine poll signs is well-formed: it is an output of the node's client run
on entry inputs (`engine_signing_history`). -/
theorem engineSignsAt_wellFormed {v : V} {j q : Nat} {a : FG.Att (Fintype.card V)}
    (hs : EngineSignsAt S rho hn v j q a) : a.WellFormed := by
  obtain ⟨ins, hi, hout⟩ := engine_signing_history S rho hn v (j + 1)
  exact run_wellFormed (P := (S.params (pubOf E) hn).toParams) ins _ hi a
    (hout j q a (Nat.lt_succ_self j) hs)

/-- At an actual duty boundary after `p` duties of event `i` the node tracks the signings at an
earlier duty: at an earlier event, or at one of the first `p` duties of event `i`. -/
private theorem tracked_cut {v : V} {i p : Nat} {nd} (hc : EngineDutyCut S rho v i p nd) :
    Tracked (rho.ownKey v) (shapeOf S hn nd) (fun a => ∃ j q, (j < i ∨ j = i ∧ q < p) ∧
      EngineSignsAt S rho hn v j q a) := by
  have key : ∀ {start} {ds : List (Model.protoOf (compiled (goldilocks S)) E).Duty},
      Tracked (rho.ownKey v) (shapeOf S hn start)
        (fun a => ∃ j q, j < i ∧ EngineSignsAt S rho hn v j q a) →
      (∀ q a, EngineSignsAt S rho hn v i q a ↔ ∃ d, ds[q]? = some d ∧
        Signs S rho hn v (rho.runDuties v start (ds.take q)).1 d a) →
      Tracked (rho.ownKey v) (shapeOf S hn (rho.runDuties v start (ds.take p)).1)
        (fun a => ∃ j q, (j < i ∨ j = i ∧ q < p) ∧ EngineSignsAt S rho hn v j q a) := by
    intro start ds h hs
    refine cast (congrArg (Tracked _ _) (funext fun a => propext ⟨?_, ?_⟩))
      (tracked_duties S rho hn start (ds.take p) h)
    · rintro (⟨j, q, hj, ha⟩ | ⟨q, d, hd, ha⟩)
      · exact ⟨j, q, Or.inl hj, ha⟩
      · have hq : q < p := lt_of_lt_of_le
          (List.getElem?_eq_some_iff.mp hd).1 (List.length_take_le _ _)
        rw [List.getElem?_take_of_lt hq] at hd
        rw [List.take_take, Nat.min_eq_left hq.le] at ha
        exact ⟨i, q, Or.inr ⟨rfl, hq⟩, (hs q a).2 ⟨d, hd, ha⟩⟩
    · rintro ⟨j, q, hj | ⟨rfl, hq⟩, ha⟩
      · exact Or.inl ⟨j, q, hj, ha⟩
      · obtain ⟨d, hd, ha⟩ := (hs q a).1 ha
        refine Or.inr ⟨q, d, by rwa [List.getElem?_take_of_lt hq], ?_⟩
        rwa [List.take_take, Nat.min_eq_left hq.le]
  have h := tracked_before S rho hn v i
  cases hc with
  | tick he hw hp => exact key (start := ⟨_, _⟩) h (signsAt_tick S rho hn he hw)
  | deliver he hp => exact key (start := ⟨_, _⟩) (h.process _ _) (signsAt_deliver S rho hn he)

/-- The node key at an actual duty boundary is its own engine key. -/
theorem cut_self {v : V} {i p : Nat} {nd}
    (hc : EngineDutyCut S rho v i p nd) : (nd.st.1 hn).self = rho.ownKey v :=
  (tracked_cut S rho hn hc).1.1

/-- **A held attestation was generated at a strictly earlier duty.** Every attestation the node
holds at an actual duty boundary after `p` duties of event `i` is its own, and was generated by
an engine signing at an earlier event or at one of the first `p` duties of event `i`. -/
theorem engine_held_att_signed {v : V} {i p : Nat} {nd}
    (hc : EngineDutyCut S rho v i p nd) {a : FG.Att (Fintype.card V)}
    (hm : a ∈ (nd.st.1 hn).held) :
    a.val = (nd.st.1 hn).self ∧ ∃ j q, (j < i ∨ j = i ∧ q < p) ∧
      EngineSignsAt S rho hn v j q a :=
  (tracked_cut S rho hn hc).2.2 a hm

/-- A scheduled poll's ordinary attestation candidate comes from an engine signing,
including an attestation created by this poll's own FG update. -/
theorem engine_poll_att_signed {v : V} {i p : Nat} {nd} {k : Nat}
    (hc : EngineDutyCut S rho v i p nd)
    (hd : (∃ t, rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
        ((Model.protoOf (compiled (goldilocks S)) E).duties t)[p]? = some (.poll k)) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((Model.protoOf (compiled (goldilocks S)) E).deliverDuties t)[p]? = some (.poll k))
    (hsel : rho.ownKey v ∈ rho.sel .poll) {w cs}
    (hm : (poll (nd.st.1 hn) k (S.release (pubOf E))).2 = some (.att w, cs)) :
    ∃ a j q, w = encodeAtt a ∧ a.val = (nd.st.1 hn).self ∧
      EngineSignsAt S rho hn v j q a := by
  have hq : Queued (nd.st.1 hn) (fun a => ∃ j q, EngineSignsAt S rho hn v j q a) :=
    queued_mono (tracked_cut S rho hn hc).2 fun _ ⟨j, q, _, ha⟩ => ⟨j, q, ha⟩
  obtain ⟨a, he, -, hv, ha⟩ := (poll_queued (nd.st.1 hn) k (S.release (pubOf E)) hq).2 w cs hm
  rcases ha with ⟨j, q, ha⟩ | ⟨hdue, ha⟩
  · exact ⟨a, j, q, he, hv, ha⟩
  · exact ⟨a, i, p, he, hv, nd, hc, k, hd, hsel, hdue, fgSigned_iff.1 ha⟩

/-- **Generation before release, per candidate.** Every attestation body a scheduled poll's batch
emits, whether its ordinary emission from the outbox or a held attestation it flushes, carries
nothing and is the node's own attestation `a`, generated by an engine signing: possibly this
poll's own FG update, which runs before the batch is read. -/
theorem engine_batch_att_signed {v : V} {i p : Nat} {nd} {k : Nat}
    (hc : EngineDutyCut S rho v i p nd)
    (hd : (∃ t, rho.events[i]? = some (.tick v t) ∧ E.awake v t = true ∧
        ((Model.protoOf (compiled (goldilocks S)) E).duties t)[p]? = some (.poll k)) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((Model.protoOf (compiled (goldilocks S)) E).deliverDuties t)[p]? = some (.poll k))
    (hsel : rho.ownKey v ∈ rho.sel .poll) {w cs}
    (hm : (Body.att w, cs) ∈ (pollBatch (nd.st.1 hn) k (S.release (pubOf E))).2) :
    ∃ a j q, w = encodeAtt a ∧ cs = [] ∧ a.val = (nd.st.1 hn).self ∧
      EngineSignsAt S rho hn v j q a := by
  have hq : Queued (nd.st.1 hn) (fun a => ∃ j q, EngineSignsAt S rho hn v j q a) :=
    queued_mono (tracked_cut S rho hn hc).2 fun _ ⟨j, q, _, ha⟩ => ⟨j, q, ha⟩
  obtain ⟨a, he, hcs, hv, ha⟩ :=
    (pollBatch_queued (nd.st.1 hn) k (S.release (pubOf E)) hq).2 w cs hm
  rcases ha with ⟨j, q, ha⟩ | ⟨hdue, ha⟩
  · exact ⟨a, j, q, he, hcs, hv, ha⟩
  · exact ⟨a, i, p, he, hcs, hv, nd, hc, k, hd, hsel, hdue, fgSigned_iff.1 ha⟩

end Consensus.Goldilocks.Simulation
end
