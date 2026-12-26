module
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.AttGuard
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.HeldRefusal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Relay
import all ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Relay
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
public import ConsensusLean.Spec.Correct
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A node forwards each attestation once, when it is new

The relay rule for attestations (`AsChainShape.newAttestations`): a delivery relays, each as an
object of its own, the attestations that the pool did not hold before the delivery.

* `new_attestation_relayed`: an attestation that a delivery adds to the pool leaves in the relay
  wrapper of that delivery, at the delivery's time, whether it came alone or inside a block.
* `relay_wrapper_admits`: a node that receives a relay wrapper has its attestations in the pool, so
  one delivery to each node is enough.
* `attestation_relayed_once`: a node relays an attestation in at most one event of a run.
* `received_attestation_reaches`, `received_attestation_reaches_healthy`: an attestation that one
  honest node receives reaches every honest node in time.
* `block_attestations_in_pool`: why the test reads the pool from before the delivery. After an
  accepted block's own handler call the pool already holds the block's attestations, before they are
  visited, so a test against the current pool would never relay them outside the block. -/

namespace Consensus.Goldilocks.Simulation.Test
open AsChainShape

open Blocks Shape Node
open Consensus.Model (pubOf)
open AC (ACParams Payload)

section Local

variable {sp : ACParams} {binding : VoteBinding}

private theorem wellFormed_of_canonEvent {hs : List (Header Info × Nat)} {o : Wire sp.n binding}
    {a : FG.Att sp.n} (h : canonEvent sp hs o = some (.attestation a)) : a.WellFormed := by
  rw [canonEvent_eq] at h
  split at h <;> cases h
  exact wellFormed_of_decodeAttObj ‹_›

/-- An accepted block's handler call puts all its attestations into the pool. -/
theorem block_attestations_in_pool {hs : List (Header Info × Nat)} {st : State sp binding}
    {o : Wire sp.n binding} {B : Blk sp} (he : canonEvent sp hs o = some (.block B))
    (hacc : ¬ Refuses hs st o) {a : FG.Att sp.n} (ha : a ∈ B.fgPayload) :
    a ∈ (processOne hs st o).node.fg.atts := by
  rw [refuses_iff_of_canonEvent hs he, not_or] at hacc
  obtain ⟨fg', hfg⟩ := Option.ne_none_iff_exists'.mp hacc.2
  rw [AsChainShape.processOne_eq, he]
  dsimp only
  rw [relayIf_node, apply_node]
  simp only [Node.onBlock, hacc.1, ↓reduceIte, hfg, Node.acCall]
  obtain ⟨pr, σ', -, -, -, -, -, rfl⟩ := Store.onBlock_eq_some hfg
  exact Store.mem_addAtts (Or.inr ha)

/-- What one handler call adds to the pool: the attestation it processes, or those of a block it
accepts. -/
private theorem processOne_adds {hs : List (Header Info × Nat)} {st : State sp binding}
    {o : Wire sp.n binding} {a : FG.Att sp.n} (hold : a ∉ st.node.fg.atts)
    (hnew : a ∈ (processOne hs st o).node.fg.atts) :
    canonEvent sp hs o = some (.attestation a) ∨
      ∃ B, canonEvent sp hs o = some (.block B) ∧ ¬ Refuses hs st o ∧ a ∈ B.fgPayload := by
  rw [AsChainShape.processOne_eq] at hnew
  rcases canonEvent_cases hs o with he | ⟨B, he⟩ | ⟨v, he⟩ | ⟨b, he⟩ <;>
    simp only [he] at hnew
  · exact absurd hnew hold
  · right
    rw [relayIf_node, apply_node] at hnew
    unfold Node.onBlock at hnew
    split_ifs at hnew with hs'
    · exact absurd hnew hold
    · cases hfg : st.node.fg.onBlock B with
      | none => simp only [hfg] at hnew; exact absurd hnew hold
      | some fg' =>
        simp only [hfg, Node.acCall] at hnew
        refine ⟨B, he, ?_, ?_⟩
        · rw [refuses_iff_of_canonEvent hs he, not_or]
          exact ⟨hs', by simp [hfg]⟩
        · obtain ⟨pr, σ', -, -, -, -, -, rfl⟩ := Store.onBlock_eq_some hfg
          rcases (Store.addAtts_fields _ _).2.2 a hnew with h | h
          · rw [(Store.updateFinality_spec _ _).2.2.1] at h
            exact absurd h hold
          · exact h
  · exact absurd hnew hold
  · left
    rw [apply_node] at hnew
    rcases (Store.onAttestation_fields _ _).2.2 a hnew with h | rfl
    · exact absurd h hold
    · exact he

/-- The first handler call after which the pool holds `a`. -/
private theorem fold_adds {hs : List (Header Info × Nat)} {a : FG.Att sp.n} :
    ∀ (os : List (Wire sp.n binding)) (st : State sp binding), a ∉ st.node.fg.atts →
      a ∈ (os.foldl (processOne hs) st).node.fg.atts →
      ∃ pre x post, os = pre ++ x :: post ∧ a ∉ (pre.foldl (processOne hs) st).node.fg.atts ∧
        a ∈ (processOne hs (pre.foldl (processOne hs) st) x).node.fg.atts
  | [], _, hold, hnew => absurd hnew hold
  | o :: os, st, hold, hnew => by
    by_cases h : a ∈ (processOne hs st o).node.fg.atts
    · exact ⟨[], o, os, rfl, hold, h⟩
    · obtain ⟨pre, x, post, rfl, h1, h2⟩ := fold_adds os _ h hnew
      exact ⟨o :: pre, x, post, rfl, h1, h2⟩

/-- **New attestations are queued.** Every attestation that processing a delivery adds to the pool
is among the objects it relays. -/
theorem mem_newAttestations_of_added {hs : List (Header Info × Nat)} {st : State sp binding}
    {o : Wire sp.n binding} {a : FG.Att sp.n} (hold : a ∉ st.node.fg.atts)
    (hnew : a ∈ (process st o hs).node.fg.atts) :
    attObj a ∈ newAttestations hs st.node.fg.atts (delivered hs st o) := by
  rw [process_eq] at hnew
  obtain ⟨pre, x, post, hsplit, h1, h2⟩ := fold_adds _ _ hold hnew
  have hx : x ∈ delivered hs st o := by rw [hsplit]; simp
  rw [mem_newAttestations]
  rcases processOne_adds h1 h2 with he | ⟨B, he, hacc, ha⟩
  · rcases canonEvent_eq_some he with ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨b, h, rfl⟩ <;> cases h
    exact ⟨hx, a, he, hold⟩
  · have hwf : a.WellFormed := (decodeBlock_wire (decodeBlock_of_canonEvent he)).2.2.1 a ha
    refine ⟨?_, a, canonEvent_attObj hs a hwf, hold⟩
    refine NodeAsChainShape.CanonicalTrace.carried_subset_delivered
      (wireCodec sp binding) (nodeAdapter sp binding) hs hsplit hacc ?_
    rcases canonEvent_eq_some he with ⟨C, h, rfl⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ <;> cases h
    exact List.mem_map_of_mem ha

/-! ### The pool only grows -/

private theorem onBlock_atts {self : Fin sp.n} {n : NodeState (goldilocksNode sp)} {t : Time}
    {B : Blk sp} {a : FG.Att sp.n} (h : a ∈ n.fg.atts) :
    a ∈ (Node.onBlock self n t B).1.fg.atts := by
  unfold Node.onBlock
  split_ifs
  · exact h
  · cases hfg : n.fg.onBlock B with
    | none => exact h
    | some fg' =>
      obtain ⟨pr, σ', -, -, -, -, -, rfl⟩ := Store.onBlock_eq_some hfg
      exact Store.mem_addAtts (Or.inl (by rw [(Store.updateFinality_spec _ _).2.2.1]; exact h))

private theorem recordOwn_atts (st : State sp binding) o hs {a : FG.Att sp.n}
    (h : a ∈ st.node.fg.atts) : a ∈ (recordOwn st o hs).node.fg.atts := by
  rw [AsChainShape.recordOwn_eq]
  split
  · exact h
  · split
    · exact onBlock_atts h
    · exact h
  · exact h

private theorem processOne_atts {hs} (st : State sp binding) (x : Wire sp.n binding)
    {a : FG.Att sp.n} (h : a ∈ st.node.fg.atts) : a ∈ (processOne hs st x).node.fg.atts := by
  rw [AsChainShape.processOne_eq]
  split
  · dsimp only
    rw [relayIf_node]
    exact onBlock_atts h
  · exact h
  · exact Store.mem_onAttestation (Or.inl h)
  · exact h

private theorem foldl_atts {hs} (os : List (Wire sp.n binding)) (st : State sp binding)
    {a : FG.Att sp.n} (h : a ∈ st.node.fg.atts) :
    a ∈ (os.foldl (processOne hs) st).node.fg.atts := by
  induction os generalizing st with
  | nil => exact h
  | cons x os ih => exact ih _ (processOne_atts st x h)

private theorem process_atts (st : State sp binding) o hs {a : FG.Att sp.n}
    (h : a ∈ st.node.fg.atts) : a ∈ (process st o hs).node.fg.atts := by
  rw [process_eq]
  exact foldl_atts _ st h

/-- After a delivery the pool holds every attestation the delivery processed. -/
private theorem mem_of_delivered {hs} {st : State sp binding} {o x : Wire sp.n binding}
    {b : FG.Att sp.n} (hd : x ∈ delivered hs st o)
    (hb : canonEvent sp hs x = some (.attestation b)) : b ∈ (process st o hs).node.fg.atts := by
  rw [process_eq]
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hd
  dsimp only
  rw [hsplit, List.foldl_append, List.foldl_cons]
  refine foldl_atts _ _ ?_
  rw [AsChainShape.processOne_eq, hb]
  exact Store.mem_onAttestation (Or.inr rfl)

/-- What a delivery relays as new was not in the pool before it and is in the pool after it. -/
private theorem added_of_mem_newAttestations {hs} {st : State sp binding} {o x : Wire sp.n binding}
    (h : x ∈ newAttestations hs st.node.fg.atts (delivered hs st o)) :
    ∃ b, canonEvent sp hs x = some (.attestation b) ∧ b ∉ st.node.fg.atts ∧
      b ∈ (process st o hs).node.fg.atts := by
  obtain ⟨hd, b, hb, hnew⟩ := mem_newAttestations.mp h
  exact ⟨b, hb, hnew, mem_of_delivered hd hb⟩

/-- The handler calls themselves queue only blocks for relay. -/
private theorem foldl_relayBuf {hs} (os : List (Wire sp.n binding)) (st : State sp binding) :
    ∀ x ∈ (os.foldl (processOne hs) st).relayBuf,
      x ∈ st.relayBuf ∨ ∃ B, canonEvent sp hs x = some (.block B) := by
  induction os generalizing st with
  | nil => exact fun x h => Or.inl h
  | cons o os ih =>
    intro x hx
    rcases ih _ x hx with h | h
    · rw [AsChainShape.processOne_eq] at h
      rcases canonEvent_cases hs o with he | ⟨B, he⟩ | ⟨v, he⟩ | ⟨b, he⟩ <;>
        simp only [he] at h
      · exact Or.inl h
      · rw [relayIf_eq] at h
        rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · split_ifs at h
          · rw [List.mem_singleton] at h
            exact Or.inr ⟨B, h ▸ he⟩
          · exact absurd h List.not_mem_nil
      · exact Or.inl h
      · exact Or.inl h
    · exact Or.inr h

private theorem fgUpdate_atts {release} (st : State sp binding) {a : FG.Att sp.n}
    (h : a ∈ st.node.fg.atts) : a ∈ (fgUpdate st release).node.fg.atts := by
  rw [fgUpdate_eq st release]
  dsimp only
  split
  · exact h
  · split
    · exact h
    · split
      · exact Store.mem_onAttestation (Or.inl h)
      · exact h

private theorem pollBatch_atts {release} (st : State sp binding) t {a : FG.Att sp.n}
    (h : a ∈ st.node.fg.atts) : a ∈ (pollBatch st t release).1.node.fg.atts := by
  have key : ∀ st : State sp binding, a ∈ st.node.fg.atts →
      a ∈ (poll st t release).1.node.fg.atts := by
    intro st h
    have h₁ : a ∈ (if st.fgDue then fgUpdate st release else st).node.fg.atts := by
      split
      · exact fgUpdate_atts st h
      · exact h
    unfold poll
    dsimp only
    split <;> exact h₁
  rw [pollBatch_fst]
  refine key _ ?_
  split
  · rw [heldDrain_node]
    generalize st.held = l
    generalize st.node = n at h ⊢
    induction l generalizing n with
    | nil => exact h
    | cons b l ih => exact ih _ (Store.mem_onAttestation (Or.inl h))
  · exact h

end Local

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- The gossip step releases nothing from an empty relay queue, and otherwise at most the wrapper of
the whole queue, which empties it. -/
private theorem gossip_cases (k : Fin (Fintype.card V))
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) (t : Time) :
    let g := Model.releaseAll (Model.protoOf (compiled (goldilocks S)) E) rho.hash k nd
      (Model.gossipCandidates (Model.protoOf (compiled (goldilocks S)) E) nd.st t)
    (g = (nd, []) ∧ (shapeOf S hn nd).relayBuf = []) ∨
      g = (nd, []) ∨
      (shapeOf S hn nd).relayBuf ≠ [] ∧
        g.2 = [.mk .none (.data .relay) (shapeOf S hn nd).relayBuf] ∧
        (shapeOf S hn g.1).relayBuf = [] := by
  dsimp only
  have hg : Model.gossipCandidates (Model.protoOf (compiled (goldilocks S)) E) nd.st t =
      match (shapeOf S hn nd).relayBuf with
      | [] => []
      | cs => [Model.Obj.mk .none (.data .relay) cs] := by
    change List.map (fun mc => Model.Obj.mk .none mc.1 mc.2)
      ((goldilocks S (pubOf E)).gossip nd.st.1 t) = _
    rw [goldilocks_gossip_eq S _ nd.st.1 t, dite_eq_left hn]
    unfold shapeOf
    generalize (nd.st.1 hn).relayBuf = l
    cases l <;> rfl
  rw [hg]
  cases h : (shapeOf S hn nd).relayBuf with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons c cs =>
    right
    simp only [Model.releaseAll]
    split
    · exact Or.inr ⟨List.cons_ne_nil _ _, rfl, rfl⟩
    · exact Or.inl rfl

omit [DecidableEq V] in
/-- What a delivery's duties leave: the relay queue as `process` left it. -/
private theorem deliver_relayBuf (hv : rho.StructuralValid) {v : V} {t : Time} (ht : 0 ≤ t)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E)) :
    (shapeOf S hn (rho.runDuties v nd
      ((Model.protoOf (compiled (goldilocks S)) E).deliverDuties t)).1).relayBuf =
      (shapeOf S hn nd).relayBuf := by
  rw [deliverDuties_eq S t ht]
  erw [runDuties_fst_cons, runDuties_fst_nil, dutyStep_poll _ _ _ _ _ _ (poll_selected S rho hv v)]
  exact (poll_keeps _ _).1

/-- Between events nothing waits for relay: each delivery releases its whole relay queue. -/
private theorem relayBuf_empty (hv : rho.StructuralValid) (v : V) :
    ∀ i, (stateAt S rho hn v i).relayBuf = [] := by
  refine stateAt_induction S rho hn v (Q := fun _ st => st.relayBuf = [])
    (by rw [stateAt_zero]; rfl) (fun _ _ _ h => h) (fun i t _ ih => ?_) (fun i o t he _ => ?_)
    fun _ _ _ ih => ih
  · rw [stateAt_eq] at ih
    exact tick_pres S rho hn (fun st => st.relayBuf = [])
      (fun st o hs h => (recordOwn_keeps st o hs).1.elim (fun h' => h'.trans h) id)
      (fun st s h => (propose_keeps st s).1.trans h)
      (fun st h => (nodeTick_keeps st).1.trans h)
      (fun st u h => (poll_keeps st u).1.trans h) v _ t ih
  · have ht : 0 ≤ t := (hv.in_horizon _ (List.mem_of_getElem? he)).1
    have hrel : ∀ x ∈ (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).relayBuf,
        ∃ cs, Model.Obj.mk .none (.data .relay) cs ∈ rho.releasesAt i := fun x hx =>
      (deliver_relays S rho hn he hx).imp fun _ h => h.2
    simp only [Model.Run.releasesAt, he] at hrel
    unfold Model.Run.deliver at hrel ⊢
    set nd₁ : Model.Node (Model.protoOf (compiled (goldilocks S)) E) :=
      ⟨(Model.protoOf (compiled (goldilocks S)) E).process (rho.stateBefore i v).st o
        (Model.digests rho.hash o), (rho.stateBefore i v).seen ++ [o]⟩
    have hbuf := deliver_relayBuf S rho hn hv (v := v) ht nd₁
    rcases gossip_cases S rho hn (rho.ownKey v) (rho.runDuties v nd₁
      ((Model.protoOf (compiled (goldilocks S)) E).deliverDuties t)).1 t with
      ⟨h, h'⟩ | h | ⟨-, -, h⟩
    · simp only [h]; exact h'
    · simp only [h, List.append_nil] at hrel ⊢
      rw [hbuf]
      refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
      obtain ⟨cs, hcs⟩ := hrel x (by rw [stateAt_eq]; exact hx)
      obtain ⟨k, r, m, cs', h⟩ := runDuties_signed S rho v _ _ _ hcs
      cases h
    · exact h

/-- A relay wrapper that an event of `v` releases is the wrapper of what a delivery's `process`
queued, and holds only objects of that delivery. -/
private theorem relay_wrapper (hv : rho.StructuralValid) {v : V} {j : Nat} {t : Time}
    (hs : rho.SendsAt v j t) {cs : List (Wire (Fintype.card V) S.vote)}
    (hr : Model.Obj.mk .none (.data .relay) cs ∈ rho.releasesAt j) :
    ∃ o, rho.events[j]? = some (.deliver v o t) ∧
      cs = (process (stateAt S rho hn v j) o (Model.digests rho.hash o)).relayBuf := by
  rcases hs with he | ⟨o, he⟩
  · exfalso
    simp only [Model.Run.releasesAt, he] at hr
    unfold Model.Run.tick at hr
    simp only at hr
    split at hr
    · set nd₁ : Model.Node (Model.protoOf (compiled (goldilocks S)) E) :=
        ⟨(Model.protoOf (compiled (goldilocks S)) E).clock (rho.stateBefore j v).st t
          (Model.mempool rho.inbox v t), (rho.stateBefore j v).seen⟩
      have hbuf : (shapeOf S hn (rho.runDuties v nd₁
          ((Model.protoOf (compiled (goldilocks S)) E).duties t)).1).relayBuf = [] :=
        runDuties_pres S rho hn (fun st => st.relayBuf = [])
          (fun st o hs h => (recordOwn_keeps st o hs).1.elim (fun h' => h'.trans h) id)
          (fun st s h => (propose_keeps st s).1.trans h)
          (fun st h => (nodeTick_keeps st).1.trans h)
          (fun st u h => (poll_keeps st u).1.trans h) v nd₁ _
          (by have h := relayBuf_empty S rho hn hv v j; rw [stateAt_eq] at h; exact h)
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨k, r, m, cs', h⟩ := runDuties_signed S rho v _ _ _ hr
        cases h
      · rcases gossip_cases S rho hn (rho.ownKey v) (rho.runDuties v nd₁
          ((Model.protoOf (compiled (goldilocks S)) E).duties t)).1 t with
          ⟨h, -⟩ | h | ⟨h, -⟩
        · rw [h] at hr; exact List.not_mem_nil hr
        · rw [h] at hr; exact List.not_mem_nil hr
        · exact h hbuf
    · exact List.not_mem_nil hr
  · refine ⟨o, he, ?_⟩
    have ht : 0 ≤ t := (hv.in_horizon _ (List.mem_of_getElem? he)).1
    simp only [Model.Run.releasesAt, he] at hr
    unfold Model.Run.deliver at hr
    set nd₁ : Model.Node (Model.protoOf (compiled (goldilocks S)) E) :=
      ⟨(Model.protoOf (compiled (goldilocks S)) E).process (rho.stateBefore j v).st o
        (Model.digests rho.hash o), (rho.stateBefore j v).seen ++ [o]⟩
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨k, r, m, cs', h⟩ := runDuties_signed S rho v _ _ _ hr
      cases h
    · rcases gossip_cases S rho hn (rho.ownKey v) (rho.runDuties v nd₁
        ((Model.protoOf (compiled (goldilocks S)) E).deliverDuties t)).1 t with
        ⟨h, -⟩ | h | ⟨-, h, -⟩
      · rw [h] at hr; exact absurd hr List.not_mem_nil
      · rw [h] at hr; exact absurd hr List.not_mem_nil
      · rw [h] at hr
        have hcs := congrArg Model.Obj.carried (List.eq_of_mem_singleton hr)
        rw [stateAt_eq]
        exact hcs.trans (deliver_relayBuf S rho hn hv ht nd₁)

/-- The pool only grows over a run: no step drops an attestation, a restart included. -/
theorem atts_mono (v : V) {a : FG.Att (Fintype.card V)} {i j : Nat} (hij : i ≤ j)
    (h : a ∈ (stateAt S rho hn v i).node.fg.atts) : a ∈ (stateAt S rho hn v j).node.fg.atts := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    cases he : rho.events[j]? with
    | none => rw [stateAt_succ_none S rho hn v he]; exact ih
    | some e =>
      by_cases hv : e.node = v
      swap
      · rw [state_of_other S rho hn v j e he hv]; exact ih
      rw [stateAt_eq] at ih
      subst hv
      cases e with
      | tick v t =>
        simp only [Model.Event.node] at ih ⊢
        rw [stateAt_tick S rho hn _ he]
        exact tick_pres S rho hn (fun st => a ∈ st.node.fg.atts)
          (fun st o hs => recordOwn_atts st o hs)
          (fun st s h => by rw [propose_eq]; dsimp only; split <;> exact h)
          (fun st h => by rw [nodeTick_eq (sign := _)]; split <;> exact h)
          (fun st u h => pollBatch_atts st u h) _ _ t ih
      | deliver v o t =>
        simp only [Model.Event.node] at ih ⊢
        rw [stateAt_deliver S rho hn _ he]
        exact deliver_pres S rho hn (fun st => a ∈ st.node.fg.atts)
          (fun st u h => pollBatch_atts st u h)
          (fun st m cs hs h => recordOwn_atts st _ hs h) _ _ o t (process_atts _ o _ ih)
      | restart v t =>
        simp only [Model.Event.node] at ih ⊢
        rw [stateAt_restart S rho hn _ he, stateAt_eq]
        exact ih

/-- The node after a delivery is the one `process` leaves. -/
private theorem node_process (hv : rho.StructuralValid) {v : V} (hv' : v ∉ rho.faultyAt 0)
    {j : Nat} {t : Time} {o : (Model.protoOf (compiled (goldilocks S)) E).Object}
    (he : rho.events[j]? = some (.deliver v o t)) :
    (process (stateAt S rho hn v j) o (Model.digests rho.hash o)).node =
      (stateAt S rho hn v (j + 1)).node := by
  rw [node_of_deliver S rho hn hv v hv' j o t he
    ((heldRefused_inv S rho hn hv v j).resolve_left (not_lastRestart_deliver S rho hv he)),
    process_eq (stateAt S rho hn v j) o (Model.digests rho.hash o)]
  refine (foldl_processOne_node (runProposer S rho hn) (digestOf S rho) _ _ _).trans ?_
  rw [self_eq_ownKey,
    (now_eq_lastClock S rho hn hv v j).trans (lastClock_of_deliver S rho hv v he)]

/-- **New attestations go out in time.** An attestation that a delivery to an honest node adds to
its pool leaves in the relay wrapper of that delivery, at the delivery's own time. -/
theorem new_attestation_relayed (hv : rho.StructuralValid) {v : V} (hv' : v ∉ rho.faultyAt 0)
    {j : Nat} {t : Time} {o : (Model.protoOf (compiled (goldilocks S)) E).Object}
    (he : rho.events[j]? = some (.deliver v o t)) {a : FG.Att (Fintype.card V)}
    (hold : a ∉ (stateAt S rho hn v j).node.fg.atts)
    (hnew : a ∈ (stateAt S rho hn v (j + 1)).node.fg.atts) :
    ∃ cs, attObj a ∈ cs ∧ Model.Obj.mk .none (.data .relay) cs ∈ rho.releasesAt j := by
  refine deliver_relays S rho hn he ?_
  rw [process_eq (stateAt S rho hn v j) o (Model.digests rho.hash o)]
  exact List.mem_append_right _
    (mem_newAttestations_of_added hold (node_process S rho hn hv hv' he ▸ hnew))

/-- **One receipt is enough.** A node that receives a relay wrapper holds every well-formed
attestation in it afterwards, whatever its state: the wrapper is never refused. -/
theorem relay_wrapper_admits (hv : rho.StructuralValid) {v : V} (hv' : v ∉ rho.faultyAt 0)
    {j : Nat} {t : Time} {cs : List (Wire (Fintype.card V) S.vote)}
    (he : rho.events[j]? = some (.deliver v (.mk .none (.data .relay) cs) t))
    {a : FG.Att (Fintype.card V)} (ha : attObj a ∈ cs) (hwf : a.WellFormed) :
    a ∈ (stateAt S rho hn v (j + 1)).node.fg.atts := by
  rw [← node_process S rho hn hv hv' he]
  exact mem_of_delivered (carried_subset_delivered_self _ (not_refuses_of_data _ rfl) ha)
    (canonEvent_attObj (sp := S.params (pubOf E) hn) _ a hwf)

/-- An attestation that an event relays as an object of its own is well-formed. It was not in the
pool before the event, and it is in the pool afterwards. -/
private theorem relayed_added (hv : rho.StructuralValid) {v : V} (hv' : v ∉ rho.faultyAt 0)
    {j : Nat} {t : Time} {cs : List (Wire (Fintype.card V) S.vote)} {a : FG.Att (Fintype.card V)}
    (hs : rho.SendsAt v j t) (ha : attObj a ∈ cs)
    (hr : Model.Obj.mk .none (.data .relay) cs ∈ rho.releasesAt j) :
    a.WellFormed ∧ a ∉ (stateAt S rho hn v j).node.fg.atts ∧
      a ∈ (stateAt S rho hn v (j + 1)).node.fg.atts := by
  obtain ⟨o, he, rfl⟩ := relay_wrapper S rho hn hv hs hr
  rw [process_eq (stateAt S rho hn v j) o (Model.digests rho.hash o)] at ha
  rcases List.mem_append.mp ha with h | h
  · exfalso
    rcases foldl_relayBuf _ _ _ h with h | ⟨B, h⟩
    · rw [relayBuf_empty S rho hn hv v j] at h; exact List.not_mem_nil h
    · rcases canonEvent_eq_some h with ⟨C, -, h⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩
      · have h := congrArg Model.Obj.msg h
        cases h
      · cases h
      · cases h
  · obtain ⟨b, hb, hold, hnew⟩ := added_of_mem_newAttestations h
    obtain rfl : a = b := by
      rcases canonEvent_eq_some hb with ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, h'⟩ <;> cases h
      exact attObj_inj S h'
    exact ⟨wellFormed_of_canonEvent hb, hold, node_process S rho hn hv hv' he ▸ hnew⟩

/-- **Each attestation goes out once.** A node's relay wrappers carry a given attestation, as an
object of its own, in at most one event of the run. A copy that comes back is in the pool and is
not relayed again. -/
theorem attestation_relayed_once (hv : rho.StructuralValid) {v : V} (hv' : v ∉ rho.faultyAt 0)
    {j j' : Nat} {t t' : Time} (hs : rho.SendsAt v j t) (hs' : rho.SendsAt v j' t')
    {cs cs' : List (Wire (Fintype.card V) S.vote)} {a : FG.Att (Fintype.card V)}
    (ha : attObj a ∈ cs) (ha' : attObj a ∈ cs')
    (hr : Model.Obj.mk .none (.data .relay) cs ∈ rho.releasesAt j)
    (hr' : Model.Obj.mk .none (.data .relay) cs' ∈ rho.releasesAt j') : j = j' := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨-, h1, h2⟩ := relayed_added S rho hn hv hv' hs ha hr
  obtain ⟨-, h1', h2'⟩ := relayed_added S rho hn hv hv' hs' ha' hr'
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd (atts_mono S rho hn v h h2) h1'
  · exact h
  · exact absurd (atts_mono S rho hn v h h2') h1

/-- **An attestation received by one honest node reaches the others.** A delivery at `t` adds the
attestation `a` to the pool of `v`. For every start `s ≥ t`, a node `w` that is honest at
`max s g + D - 1` and awake from `s` until then has `a` in its pool by then and keeps it. Here `g`
is the GST and slow messages arrive within `D`, which is at least `ΔAC` because a relay that also
carries a block has the ordinary delay. The deadline must lie within the run. `v` may turn faulty
after `t`, and a later `s` covers a node that wakes later.

This rests on the rule that a delivery relays what is new in the pool at the delivery's own time
(`new_attestation_relayed`). A node's own attestation enters its pool without a delivery;
`Obligations.Growing.signed_row_service_psync_at` covers that case, with the release hold added to
the delay. The bound on slow messages holds in healthy runs only: outside them the network owes
nothing for an attestation that is sent on its own. -/
theorem received_attestation_reaches (hv : rho.StructuralValid) {g D : Time} (hD : E.ΔAC ≤ D)
    (hnet : rho.log.PSync rho.point g) (hslow : rho.log.SlowWithin rho.point D g)
    {v w : V} {j : Nat} {s t : Time} {o : (Model.protoOf (compiled (goldilocks S)) E).Object}
    (he : rho.events[j]? = some (.deliver v o t)) {a : FG.Att (Fintype.card V)}
    (hold : a ∉ (stateAt S rho hn v j).node.fg.atts)
    (hnew : a ∈ (stateAt S rho hn v (j + 1)).node.fg.atts)
    (hs : t ≤ s) (hb : max s g + D - 1 ≤ rho.horizon)
    (hw : rho.point.HonestAt w (max s g + D - 1))
    (haw : rho.point.AwakeOnClosed w s (max s g + D - 1)) :
    ∃ i ≤ rho.events.length, rho.cutTime i ≤ max s g + D - 1 ∧
      ∀ k ≥ i, a ∈ (stateAt S rho hn w k).node.fg.atts := by
  have hmem := List.mem_of_getElem? he
  have ht : 0 ≤ t := (hv.in_horizon _ hmem).1
  have hvt : v ∉ rho.faultyAt t := hv.honest_only _ hmem
  have hv0 : v ∉ rho.faultyAt 0 := fun h => hvt (rho.faultyAt_mono ht h)
  have hΔ : 1 ≤ E.ΔAC := E.ΔAC_pos
  have hsg := le_max_left s g
  have hw0 : w ∉ rho.faultyAt 0 := fun h => hw (rho.faultyAt_mono (by linarith) h)
  obtain ⟨cs, ha, hr⟩ := new_attestation_relayed S rho hn hv hv0 he hold hnew
  have hsend : rho.SendsAt v j t := Or.inr ⟨o, he⟩
  have hwf := (relayed_added S rho hn hv hv0 hsend ha hr).1
  -- the wrapper is held in time, whether it counts as slow or not
  obtain ⟨d, hd, t', ht', hor, -⟩ : ∃ d ≤ max s g + D - 1,
      rho.log.Held rho.point w (.mk .none (.data .relay) cs) d := by
    by_cases hsl : rho.log.slow (.mk .none (.data .relay) cs)
    · exact ⟨_, le_rfl, hslow v _ t ⟨j, hsend, hr⟩ hvt hsl w s hs hb hb hw haw⟩
    · have hle : max s g + E.ΔAC - 1 ≤ max s g + D - 1 := by linarith
      exact ⟨_, hle, hnet.msgs v _ t ⟨j, hsend, hr⟩ hvt hsl w s hs (hle.trans hb) (hle.trans hb)
        (fun h => hw (rho.faultyAt_mono hle h)) fun u h1 h2 => haw u h1 (h2.trans hle)⟩
  obtain ⟨i, e, hi, het, hin⟩ : ∃ i e, rho.events[i]? = some e ∧ e.time ≤ max s g + D - 1 ∧
      a ∈ (stateAt S rho hn w (i + 1)).node.fg.atts := by
    rcases hor with ⟨i, hsi, hri⟩ | ⟨i, hi⟩
    · have h := (relayed_added S rho hn hv hw0 hsi ha hri).2.2
      rcases hsi with hi | ⟨_, hi⟩ <;> exact ⟨i, _, hi, ht'.trans hd, h⟩
    · exact ⟨i, _, hi, ht'.trans hd, relay_wrapper_admits S rho hn hv hw0 hi ha hwf⟩
  refine ⟨i + 1, (List.getElem?_eq_some_iff.mp hi).1, ?_, fun k hk => atts_mono S rho hn w hk hin⟩
  simpa only [Model.Run.cutTime, hi] using het

/-- **In a healthy run**, an attestation that a delivery at `t` adds to one node's pool is in
the pool of every node honest at `max t g + slowDelay·ΔAC - 1` by then, and stays there. Honest
nodes are awake from `g` on, so no condition on being awake remains. -/
theorem received_attestation_reaches_healthy (hv : rho.StructuralValid)
    {L : Model.Leaders (compiled (goldilocks S))} {K : Advert} {g : Time} (h : Healthy L K rho g)
    {v w : V} {j : Nat} {t : Time} {o : (Model.protoOf (compiled (goldilocks S)) E).Object}
    (he : rho.events[j]? = some (.deliver v o t)) {a : FG.Att (Fintype.card V)}
    (hold : a ∉ (stateAt S rho hn v j).node.fg.atts)
    (hnew : a ∈ (stateAt S rho hn v (j + 1)).node.fg.atts)
    (hb : max t g + delays rho K.params.slowDelay - 1 ≤ rho.horizon)
    (hw : rho.point.HonestAt w (max t g + delays rho K.params.slowDelay - 1)) :
    ∃ i ≤ rho.events.length, rho.cutTime i ≤ max t g + delays rho K.params.slowDelay - 1 ∧
      ∀ k ≥ i, a ∈ (stateAt S rho hn w k).node.fg.atts := by
  obtain ⟨hnet, ⟨-, hawake⟩, hslow, -⟩ := h
  have ht : 0 ≤ t := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  have hD : E.ΔAC ≤ delays rho K.params.slowDelay :=
    le_mul_of_one_le_left E.ΔAC_pos.le (by exact_mod_cast K.params.slowDelay.pos)
  have hm : max (max t g) g = max t g := max_eq_left (le_max_right _ _)
  have key := received_attestation_reaches S rho hn hv hD hnet hslow (w := w) he hold hnew
    (le_max_left t g)
  rw [hm] at key
  exact key hb hw fun u h1 h2 => hawake w u
    (max_le ((le_max_right _ _).trans h1) ((ht.trans (le_max_left _ _)).trans h1)) (h2.trans hb)
    fun h => hw (rho.faultyAt_mono h2 h)

end Run

end Consensus.Goldilocks.Simulation.Test

end
