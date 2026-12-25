module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

/-! # A FULL binding in the FG store carries its parent's payload

A block that binds its parent FULL carries the parent's envelope, which a node processes before the
block, its store keeps the blocks, and envelopes and payload stamps only grow. So every block
of every node binds its parent FULL only when that node has the parent's payload ready
(`run_fullParentsReady`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

section Local

variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n}

/-- The FG store is keyed by root, and each held block binding its parent FULL has its parent held,
with the parent's payload ready (a held binding envelope and its payload stamp) in the AC state. -/
def FullParentsReady (st : NodeSt ep p hn) : Prop :=
  (∀ r D, st.fg.blocks r = some D → D.root = r) ∧
  ∀ r D, st.fg.blocks r = some D → D.parent = none ∨ ∃ Q,
    st.fg.blocks Q.root = some Q ∧ D.parent = some Q.root ∧
    (D.acPayload.parentPayload = some Q.acPayload.bid.digest →
      ReadyPayload Q st.ac.holds st.ac.sampled id)

namespace FullParentsReady

variable {st st' : NodeSt ep p hn}

/-- Admission of a held FULL-binding child needs its held parent's payload ready. -/
theorem ready_of_binding (h : FullParentsReady st) {B C : Beacon p.n}
    (hB : st.fg.blocks B.root = some B) (hC : st.fg.blocks C.root = some C)
    (hbind : ChildBinds B C .full) : ReadyPayload B st.ac.holds st.ac.sampled id := by
  rcases h.2 _ _ hC with hn | ⟨D, hD, hp, hs⟩
  · exact (Option.some_ne_none _ (hbind.1.symm.trans hn)).elim
  have hr := Option.some.inj (hp.symm.trans hbind.1)
  rw [hr] at hD
  obtain rfl := Option.some.inj (hD.symm.trans hB)
  exact hs hbind.2.2

/-- A held block's held parent has its payload ready if the block binds it FULL. -/
theorem ready_of_parent (h : FullParentsReady st) {C D : Beacon p.n} {ρ : Nat}
    (hD : st.fg.blocks D.root = some D) (hp : D.parent = some ρ) (hC : st.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ReadyPayload C st.ac.holds st.ac.sampled id := by
  rcases h.2 _ _ hD with hn | ⟨Q, hQ, hq, hs⟩
  · cases hp.symm.trans hn
  · obtain rfl := Option.some.inj (hp.symm.trans hq)
    obtain rfl := Option.some.inj (hC.symm.trans hQ)
    exact hs hf

private theorem keep (h : FullParentsReady st) (hb : st'.fg.blocks = st.fg.blocks)
    (hr : ∀ Q : Beacon p.n, ReadyPayload Q st.ac.holds st.ac.sampled id →
      ReadyPayload Q st'.ac.holds st'.ac.sampled id) : FullParentsReady st' := by
  refine ⟨fun r D hD => h.1 r D (hb ▸ hD), fun r D hD => ?_⟩
  rcases h.2 r D (hb ▸ hD) with hn | ⟨Q, hQ, hp, hs⟩
  · exact Or.inl hn
  · exact Or.inr ⟨Q, hb ▸ hQ, hp, fun he => hr Q (hs he)⟩

private theorem add (h : FullParentsReady st) {B P : Beacon p.n} {ρ : Nat}
    (hfresh : st.fg.blocks B.root = none) (hρ : B.parent = some ρ) (hP : st.fg.blocks ρ = some P)
    (hs : B.acPayload.parentPayload = some P.acPayload.bid.digest →
      ReadyPayload P st.ac.holds st.ac.sampled id)
    (hb : st'.fg.blocks = Function.update st.fg.blocks B.root (some B))
    (hr : ∀ Q : Beacon p.n, ReadyPayload Q st.ac.holds st.ac.sampled id →
      ReadyPayload Q st'.ac.holds st'.ac.sampled id) : FullParentsReady st' := by
  have old {r : Nat} {D} (hD : st.fg.blocks r = some D) : st'.fg.blocks r = some D := by
    rw [hb, Function.update_of_ne, hD]
    rintro rfl
    rw [hfresh] at hD
    cases hD
  have new {r : Nat} {D} (hD : st'.fg.blocks r = some D) :
      r = B.root ∧ D = B ∨ st.fg.blocks r = some D := by
    rw [hb] at hD
    by_cases h : r = B.root
    · subst h
      rw [Function.update_self] at hD
      exact Or.inl ⟨rfl, (Option.some.inj hD).symm⟩
    · exact Or.inr (by rwa [Function.update_of_ne h] at hD)
  obtain rfl := h.1 _ _ hP
  refine ⟨fun r D hD => ?_, fun r D hD => ?_⟩
  · rcases new hD with ⟨rfl, rfl⟩ | hD
    exacts [rfl, h.1 r D hD]
  · rcases new hD with ⟨rfl, rfl⟩ | hD
    · exact Or.inr ⟨P, old hP, hρ, fun he => hr P (hs he)⟩
    · rcases h.2 r D hD with hn | ⟨Q, hQ, hp, hs⟩
      · exact Or.inl hn
      · exact Or.inr ⟨Q, old hQ, hp, fun he => hr Q (hs he)⟩

theorem init (k : Fin p.n) (own : Role → Bool) :
    FullParentsReady (hn := hn) (Family.init ep p k own).node := by
  refine ⟨fun r D hD => ?_, fun r D hD => ?_⟩ <;>
  · change (if r = ep.genesisRoot then some _ else none) = some D at hD
    split at hD
    · cases hD
      first | exact (by assumption : r = ep.genesisRoot).symm | exact Or.inl rfl
    · cases hD

end FullParentsReady

end Local

/-! ## A node has the envelope of a FULL parent before it processes the block

A block that binds its parent FULL carries the parent's envelope, and `process` handles what an
object carries before the object. The node's own proposal carries an envelope that it holds. So the
envelope is held, and its payload stamped, at every block call (`Fed`, `EntryReady`). -/

section Carried

open Family Wire CallLog

variable {ep : EpbsParams} {p : Model.Public}

/-- If `c` is the object of an envelope that is not for genesis, `L` holds the envelope. -/
private def HoldsEnv (L : Local ep p) (c : Object p.n) : Prop :=
  ∀ e : Envelope p.n, c = acObj e.signer (.envelope e) → e.root ≠ ep.genesisRoot →
    L.node.ac.holds e

/-- `L` holds every envelope that the item object `o` carries. -/
private def HoldsCarried (L : Local ep p) (o : Object p.n) : Prop :=
  ∀ i, o.msg = .item i → ∀ c ∈ o.carried, HoldsEnv L c

/-- The envelopes that `L` has seen, or that its deferred items carry, are held; held envelopes are
stamped; no item waits in the outbox; and the stored blocks are `FullParentsReady`. -/
private structure Fed (L : Local ep p) : Prop where
  seen : ∀ c ∈ L.seen, HoldsEnv L c
  stamped : ∀ e, L.node.ac.holds e → L.node.ac.sampled e
  pending : ∀ x ∈ L.pending, HoldsCarried L x.1
  outbox : ∀ c ∈ L.outbox, ∀ i, c.1 ≠ .item i
  full : FullParentsReady (hn := Nat.zero_lt_of_lt L.key.isLt) L.node

/-- An accepted block of the entry `e` has its parent in `U`, and the parent's payload was ready
before the call if the block binds it FULL. -/
private def EntryReady {hn : 0 < p.n} (U : Local ep p) (e : LogEntry (clock ep p hn)) : Prop :=
  ∀ D : Beacon p.n, e.cut = .fg (.block D true) → ∃ ρ C, D.parent = some ρ ∧
    U.node.fg.blocks ρ = some C ∧ (D.acPayload.parentPayload = some C.acPayload.bid.digest →
      ReadyPayload C e.acPre.holds e.acPre.sampled id)

/-- From `L` to `U`, envelopes and payload stamps are kept, and a new envelope is stamped. -/
private abbrev Pay (L U : Local ep p) : Prop :=
  L.node.ac.envelopes ⊆ U.node.ac.envelopes ∧
    L.node.ac.observations ⊆ U.node.ac.observations ∧
    ∀ x ∈ U.node.ac.envelopes, x ∉ L.node.ac.envelopes →
      ∃ u, ((⟨x.1.slot, x.1.root, x.1.payload⟩ : SampleObs), u) ∈ U.node.ac.observations

/-- What holds after the calls `ℓ` that lead from `L` to `U`. -/
private structure FedStep (L U : Local ep p) (ℓ : List (LogEntry (params L))) : Prop where
  fed : Fed U
  env : L.node.ac.envelopes ⊆ U.node.ac.envelopes
  blocks : ∀ ρ X, L.node.fg.blocks ρ = some X → U.node.fg.blocks ρ = some X
  log : ∀ e ∈ ℓ, EntryReady U e

variable {L U W : Local ep p} {o : Object p.n}

private theorem Pay.of_receipts (h : Receipts L U) : Pay L U := ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private theorem Pay.same (h : U.node.ac.envelopes = L.node.ac.envelopes := by rfl)
    (ho : U.node.ac.observations = L.node.ac.observations := by rfl) : Pay L U :=
  ⟨h ▸ List.Subset.refl _, ho ▸ List.Subset.refl _, fun _ hx hn => (hn (h ▸ hx)).elim⟩

private theorem HoldsEnv.mono (h : HoldsEnv L o)
    (he : L.node.ac.envelopes ⊆ U.node.ac.envelopes) : HoldsEnv U o :=
  fun e ho hr => (h e ho hr).imp fun _ ht => he ht

private theorem HoldsCarried.mono (h : HoldsCarried L o)
    (he : L.node.ac.envelopes ⊆ U.node.ac.envelopes) : HoldsCarried U o :=
  fun i hi c hc => (h i hi c hc).mono he

namespace FedStep

private theorem trans {ℓ : List (LogEntry (params L))} {ℓ' : List (LogEntry (params U))}
    (h : FedStep L U ℓ) (h' : FedStep U W ℓ') : FedStep L W (ℓ ++ ℓ') where
  fed := h'.fed
  env := fun _ hx => h'.env (h.env hx)
  blocks ρ X hX := h'.blocks ρ X (h.blocks ρ X hX)
  log := List.forall_mem_append.mpr ⟨fun e he D hD =>
    let ⟨ρ, C, hp, hC, hr⟩ := h.log e he D hD
    ⟨ρ, C, hp, h'.blocks ρ C hC, hr⟩, h'.log⟩

/-- A step that stores no block. -/
private theorem keep (h : Fed L) {ℓ : List (LogEntry (params L))}
    (hℓ : ∀ e ∈ ℓ, ∀ D, e.cut ≠ .fg (.block D true))
    (hr : Pay L U)
    (hb : U.node.fg.blocks = L.node.fg.blocks := by rfl)
    (hs : ∀ c ∈ U.seen, c ∈ L.seen ∨ HoldsEnv U c := by exact fun _ => .inl)
    (hp : ∀ x ∈ U.pending, x ∈ L.pending ∨ HoldsCarried L x.1 := by exact fun _ => .inl)
    (ho : ∀ c ∈ U.outbox, c ∈ L.outbox ∨ ∀ i, c.1 ≠ .item i := by exact fun _ => .inl) :
    FedStep L U ℓ where
  env := hr.1
  blocks ρ X hX := by rw [hb]; exact hX
  log e he D hD := (hℓ e he D hD).elim
  fed := {
    seen := fun c hc => (hs c hc).elim (fun hc => (h.seen c hc).mono hr.1) id
    stamped := fun e ⟨t, ht⟩ => by
      by_cases hL : (e, t) ∈ L.node.ac.envelopes
      · exact (h.stamped e ⟨t, hL⟩).imp fun _ hu => hr.2.1 hu
      · exact hr.2.2 _ ht hL
    pending := fun x hx => ((hp x hx).elim (h.pending x) id).mono hr.1
    outbox := fun c hc => (ho c hc).elim (h.outbox c) id
    full := h.full.keep hb fun _ => ready_mono hr.1 hr.2.1 }

private theorem refl (h : Fed L) : FedStep L L [] :=
  .keep h (List.forall_mem_nil _) .same

end FedStep

/-- The outbox of a publication holds no new item. -/
private theorem publish_outbox (origin r) : ∀ c ∈ (publish L origin r).outbox,
    c ∈ L.outbox ∨ ∀ i, c.1 ≠ .item i := by
  intro c hc
  refine (List.mem_append.mp hc).imp_right fun hc => ?_
  obtain ⟨_ | l, -, hc⟩ := List.mem_flatMap.mp hc
  · cases hc
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
    exact nofun

/-- The call of an accepted block whose carried envelopes are held. -/
private theorem Fed.block (h : Fed L) (ho : HoldsCarried L o) {ds B d} (hc : Carries L o ds B d)
    (hs : ¬ (params L).slot L.time < B.slot) (g) :
    FedStep L (publish (declared L d) (some o)
      (Goldilocks.Node.onBlock L.key (declared L d).node L.time B))
      (entries (declared L d) g (Goldilocks.Node.onBlock L.key (declared L d).node L.time B)) := by
  obtain ⟨i, k, s, dg, hi, -, -, hB, hfresh, -, -, ⟨P, env, hP, -, hE, hcar, hb⟩, -⟩ := hc
  have hready : B.acPayload.parentPayload = some P.acPayload.bid.digest →
      ReadyPayload P L.node.ac.holds L.node.ac.sampled id := by
    rw [hB]
    intro (hf : i.header.parentPayload = _)
    cases env with
    | none => rw [show i.header.parentPayload = none from hE] at hf; cases hf
    | some e =>
      obtain ⟨hp, -, hr⟩ := hE
      have hne : e.root ≠ ep.genesisRoot := by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hp
        rw [hr, hx]
        change (if x < ep.genesisRoot then x else x + 1) ≠ _
        split <;> omega
      have he := ho i hi (acObj e.signer (.envelope e)) (by rw [hcar]; simp [carried]) e rfl hne
      exact ⟨e, he, hb e rfl, h.stamped e he⟩
  rcases CallLog.onBlock_cases (S := declared L d) hs with ⟨-, he⟩ | ⟨fg, hfg, he⟩ <;> rw [he]
  · refine .keep h (List.forall_mem_singleton.mpr nofun) .same
      (ho := publish_outbox (L := declared L d) _ _)
  obtain ⟨-, hbl⟩ := store_onBlock_blocks hfg
  have hρ : B.parent = some (parentRoot ep.genesisRoot i.parent) := by rw [hB]; rfl
  have old : ∀ ρ X, L.node.fg.blocks ρ = some X → fg.blocks ρ = some X := fun ρ X hX => by
    rw [hbl, Function.update_of_ne]
    · exact hX
    · rintro rfl
      exact Option.some_ne_none X (hX.symm.trans hfresh)
  obtain ⟨henv, hobs⟩ := step_payload_mono (sp := params L) L.key (declared L d).node.ac
    (Goldilocks.Node.frame {(declared L d).node with fg := fg}) L.time (.block B)
  have hsame : (Goldilocks.Node.acCall L.key {(declared L d).node with fg := fg} L.time
      (.block B)).1.ac.envelopes = L.node.ac.envelopes := by
    have := onBlock_envelopes (declared L d) B
    rwa [he] at this
  exact {
    env := henv
    blocks := old
    log := List.forall_mem_cons.mpr ⟨fun D hD => by
        cases hD
        exact ⟨_, P, hρ, old _ P hP, hready⟩, List.forall_mem_singleton.mpr nofun⟩
    fed := {
      seen := fun c hc => (h.seen c hc).mono (U := publish (declared L d) _ _) henv
      stamped := fun e ⟨t, ht⟩ => (h.stamped e ⟨t, hsame ▸ ht⟩).imp fun _ hu => hobs hu
      pending := fun x hx => (h.pending x hx).mono (U := publish (declared L d) _ _) henv
      outbox := fun c hc => (publish_outbox (L := declared L d) _ _ c hc).elim (h.outbox c) id
      full := h.full.add hfresh hρ hP hready hbl fun _ => ready_mono henv hobs } }

private theorem Fed.of_seen (h : Fed L) (hs : o ∈ L.seen ∨ HoldsEnv L o) (r : List (Object p.n)) :
    FedStep L {L with seen := o :: L.seen, relay := r} [] :=
  .keep h (List.forall_mem_nil _) .same
    (hs := fun _ hc => (List.mem_cons.mp hc).elim (fun e => e.symm ▸ hs) .inl)

private theorem holdsEnv_of_msg (h : ∀ e, o.msg ≠ .data (.ac (.envelope e))) : HoldsEnv L o :=
  fun e he => (h e (congrArg Model.Obj.msg he)).elim

/-- The call of the message of an object `o` that was just marked seen. An envelope is then held. -/
private theorem Fed.message {S : Local ep p} {l r} (h : Fed {S with seen := l, relay := r})
    (hs : S.seen = o :: l) {m} (hm : o.msg = .data (.ac m)) (g) :
    FedStep {S with seen := l, relay := r}
      (publish S (some o) (Goldilocks.Node.onMessage S.key S.node S.time m))
      (entries S g (Goldilocks.Node.onMessage S.key S.node S.time m)) := by
  have henv : (publish S (some o)
      (Goldilocks.Node.onMessage S.key S.node S.time m)).node.ac.envelopes =
      (AC.receive (params S) (eraseState S.node.ac) S.time m).envelopes := onMessage_envelopes S m
  have ho : HoldsEnv (publish S (some o) (Goldilocks.Node.onMessage S.key S.node S.time m)) o := by
    intro e he hr
    obtain rfl : Message.envelope e = m := by rw [he] at hm; cases hm; rfl
    unfold State.holds
    rw [henv]
    simp only [AC.receive]
    split
    · rename_i hh; exact (hh.resolve_right hr).1
    · exact ⟨_, List.mem_cons_self⟩
  have hℓ : ∀ e ∈ entries S g (Goldilocks.Node.onMessage S.key S.node S.time m),
      ∀ D, e.cut ≠ .fg (.block D true) := fun e he D hD => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    obtain rfl := List.mem_singleton.mp hc
    cases hD
  have hr := Pay.of_receipts (receipts_message S (some o) m)
  have hb : (publish S (some o) (Goldilocks.Node.onMessage S.key S.node S.time m)).node.fg.blocks =
    S.node.fg.blocks := rfl
  have hU : (publish S (some o) (Goldilocks.Node.onMessage S.key S.node S.time m)).seen = o :: l :=
    hs
  have hp : (publish S (some o) (Goldilocks.Node.onMessage S.key S.node S.time m)).pending =
    S.pending := rfl
  have hq := publish_outbox (L := S) (some o) (Goldilocks.Node.onMessage S.key S.node S.time m)
  generalize publish S (some o) (Goldilocks.Node.onMessage S.key S.node S.time m) = U at *
  exact .keep h hℓ hr hb (fun c hc => (List.mem_cons.mp (hU ▸ hc)).elim
    (fun e => .inr (by rw [e]; exact ho)) .inl) (fun _ hx => .inl (hp ▸ hx)) hq

/-- **One object**, whose carried envelopes are held if it is an item. -/
private theorem Fed.ingest (h : Fed L) (ho : HoldsCarried L o) (ds g) :
    FedStep L (ingestLog L o ds g).1 (ingestLog L o ds g).2 := by
  refine ingestLog_cases (Q := fun U ℓ => FedStep L U ℓ) (fun _ => .refl h) (fun _ _ pd hpd => ?_)
    (fun hp r => ?_) (fun hp m hm ha hc r => ?_) (fun hp a hm _ _ _ r => ?_)
    (fun hp B d hc hs r c v => ?_)
  · exact .keep h (List.forall_mem_nil _) .same
      (hp := fun x hx => ((hpd x).mp hx).imp_right fun e => by rw [e]; exact ho)
  · refine h.of_seen (.inr fun e he => ?_) r
    subst he
    exact (hp.message _ rfl rfl rfl).elim
  · exact Fed.message (S := {L with seen := o :: L.seen, relay := r}) (l := L.seen)
      (r := L.relay) h rfl hm g
  · have ho' (U : Local ep p) : HoldsEnv U o :=
      holdsEnv_of_msg fun e he => by cases hm.symm.trans he
    exact .keep h (List.forall_mem_singleton.mpr nofun) .same
      (Goldilocks.Store.onAttestation_fields L.node.fg a).1
      (hs := fun c hc => (List.mem_cons.mp hc).elim (fun e => .inr (e.symm ▸ ho' _)) .inl)
  · have hm : ∃ i, o.msg = .item i := let ⟨i, _, _, _, hi, _⟩ := hc; ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hm
    have hS := h.of_seen (.inr (holdsEnv_of_msg fun e he => by cases hi.symm.trans he)) L.relay
    have hB := hS.fed.block (o := o) ho hc hs g
    simpa only [List.nil_append, List.append_nil] using
      (hS.trans hB).trans (.keep hB.fed (List.forall_mem_nil _) .same)

/-- An object that was handled, if it is an envelope's, leaves the envelope held. -/
private theorem Fed.holds_ingest (h : Fed L) (ho : HoldsCarried L o) (ds g) :
    HoldsEnv (ingestLog L o ds g).1 o := by
  have hU := h.ingest ho ds g
  by_cases hs : o ∈ L.seen
  · exact (h.seen o hs).mono hU.env
  rintro e rfl hr
  refine hU.fed.seen _ ?_ e rfl hr
  rw [ingestLog_state, ingest_seen_of_passed]
  · exact List.mem_cons_self
  · refine ⟨?_, hs, ?_, ?_⟩
    · rintro ⟨t, h | ⟨m, h⟩⟩ <;> cases h
    · rintro (⟨v, h, -⟩ | ⟨v, h, -⟩ | ⟨v, h, -⟩) <;> cases h
    · rintro ⟨i, _, _, _, h, -⟩; cases h

private theorem Fed.note (h : Fed L) (os ds) : FedStep L (noteProposals L os ds) [] :=
  .keep h (List.forall_mem_nil _) .same

private theorem Fed.release (h : Fed L) : FedStep L (Family.release L) [] := by
  refine .keep h (List.forall_mem_nil _) (.of_receipts (receipts_release L)) ?_ ?_ ?_ ?_ <;>
    unfold Family.release <;> dsimp only <;> split <;> try first | rfl | exact fun _ => .inl
  exact fun c hc => (List.mem_append.mp hc).imp_right fun hc =>
    by rw [List.mem_singleton.mp hc]; exact nofun

/-- **The retries**: a deferred item was handled after its parts, so their envelopes are held. -/
private theorem Fed.retry (h : Fed L) (n : Nat) :
    FedStep L (retryLog n L).1 (retryLog n L).2 := by
  classical
  induction n generalizing L with
  | zero => exact .refl h
  | succ n ih =>
    unfold retryLog
    split
    · exact .refl h
    · rename_i e he
      have h₁ : FedStep L {L with pending := L.pending.erase e} [] :=
        .keep h (List.forall_mem_nil _) .same
          (hp := fun _ hx => .inl (List.mem_of_mem_erase hx))
      have h₂ := h₁.trans (h₁.fed.ingest (h.pending e (List.mem_of_find?_eq_some he)) e.2
        (.retry e.1))
      have h₃ := h₂.trans h₂.fed.release
      simpa only [List.nil_append, List.append_nil] using h₃.trans (ih h₃.fed)

/-- Every object of the list comes before the objects that it carries. -/
private def Ordered : List (Object p.n) → Prop
  | [] => True
  | x :: l => x.carried ⊆ l ∧ Ordered l

private theorem Ordered.append {l l' : List (Object p.n)} (h : Ordered l) (h' : Ordered l') :
    Ordered (l ++ l') := by
  induction l with
  | nil => exact h'
  | cons x l ih => exact ⟨fun _ hc => List.mem_append_left _ (h.1 hc), ih h.2⟩

mutual
private theorem ordered_parts : (o : Object p.n) → Ordered o.parts
  | .mk _ _ cs => ⟨(ordered_partsList cs).1, (ordered_partsList cs).2⟩
private theorem ordered_partsList : (cs : List (Object p.n)) →
    cs ⊆ Model.Obj.parts.partsList cs ∧ Ordered (Model.Obj.parts.partsList cs)
  | [] => ⟨List.Subset.refl _, trivial⟩
  | c :: cs => ⟨List.cons_subset.mpr ⟨List.mem_append_left _ (by cases c; exact List.mem_cons_self),
      fun _ hx => List.mem_append_right _ ((ordered_partsList cs).1 hx)⟩,
      (ordered_parts c).append (ordered_partsList cs).2⟩
end

/-- **A delivered object**: its parts are handled first, so an item finds the envelope it
carries held. -/
private theorem Fed.process (h : Fed L) (o ds g) :
    FedStep L (processLog L o ds g).1 (processLog L o ds g).2 := by
  have h₀ := h.note o.parts ds
  let f := fun (u : Local ep p) (x : Object p.n) =>
    let a := ingestLog u x ds g
    let v := Family.release a.1
    let b := retryLog v.pending.length v
    (b.1, a.2 ++ b.2)
  have key : ∀ l : List (Object p.n), Ordered l →
      let r := foldLog (γ := LogEntry (params L)) f (noteProposals L o.parts ds) l.reverse
      FedStep L r.1 r.2 ∧ ∀ c ∈ l, HoldsEnv r.1 c := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨h₀, List.forall_mem_nil _⟩
    | cons x l ih =>
      intro hl
      obtain ⟨hr, hc⟩ := ih hl.2
      have hx : HoldsCarried _ x := fun _ _ c hcx => hc c (hl.1 hcx)
      have h₁ := hr.fed.ingest hx ds g
      have h₂ := h₁.trans h₁.fed.release
      have h₃ := h₂.trans (h₂.fed.retry (Family.release
        (ingestLog (foldLog (γ := LogEntry (params L)) f (noteProposals L o.parts ds)
          l.reverse).1 x ds g).1).pending.length)
      simp only [List.append_nil] at h₃
      have he : foldLog (γ := LogEntry (params L)) f (noteProposals L o.parts ds)
          (x :: l).reverse =
          let a := foldLog (γ := LogEntry (params L)) f (noteProposals L o.parts ds) l.reverse
          ((f a.1 x).1, a.2 ++ (f a.1 x).2) := by
        unfold foldLog
        rw [List.reverse_cons, List.foldl_append]
        rfl
      dsimp only
      rw [he]
      refine ⟨hr.trans h₃, List.forall_mem_cons.mpr ⟨?_, fun c hcl => (hc c hcl).mono h₃.env⟩⟩
      exact (hr.fed.holds_ingest hx ds g).mono
        (h₁.fed.release.trans (h₁.fed.release.fed.retry _)).env
  exact (key _ (ordered_parts o)).1

private theorem Fed.recordOwn (h : Fed L) (ho : HoldsCarried L o) (ds d) :
    FedStep L (recordOwnLog L o ds d).1 (recordOwnLog L o ds d).2 := by
  have h₀ := h.note [o] ds
  have h₁ := h₀.trans (h₀.fed.ingest ho ds (.own d o true))
  have h₂ := h₁.trans h₁.fed.release
  have h₃ := h₂.trans (h₂.fed.retry (if L.atTick then 0 else (Family.release (ingestLog
    (noteProposals L [o] ds) o ds (.own d o true)).1).pending.length))
  simp only [List.nil_append, List.append_nil] at h₃
  exact h₃

private theorem Fed.drain (h : Fed L) : FedStep L {L with outbox := [], forwards := []} [] :=
  .keep h (List.forall_mem_nil _) .same (ho := nofun)

/-- An own duty that stores no block. -/
private theorem FedStep.own (h : Fed L) {g : Origin p.n}
    {r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))}
    (hr : ∀ c ∈ r.2, ∀ D, c ≠ .fg (.block D true)) (hU : Pay L U)
    (hb : U.node.fg.blocks = L.node.fg.blocks) (hs : U.seen = L.seen) (hp : U.pending = L.pending)
    (ho : ∀ c ∈ U.outbox, c ∈ L.outbox ∨ ∀ i, c.1 ≠ .item i) : FedStep L U (entries L g r) :=
  .keep h (fun e he => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he; exact hr c hc) hU hb
    (fun _ hc => .inl (hs ▸ hc)) (fun _ hx => .inl (hp ▸ hx)) ho

/-- An envelope object that an item carries is the item's envelope. -/
private theorem mem_carried_envelope {k k' : Fin p.n} {i : Item p.n} {env} {e : Envelope p.n}
    (h : acObj k' (.envelope e) ∈ Wire.carried k i env) : env = some e := by
  unfold Wire.carried at h
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at h
  rcases h with ((⟨e', he', h⟩ | ⟨a, -, h⟩) | h) | ⟨_, -, _, -, h⟩
  · cases h; exact Option.mem_toList.mp he'
  · cases h
  · split at h
    · cases h
    · cases List.mem_singleton.mp h
  · cases h

/-- **A duty**, whose items carry only envelopes that the node holds. -/
private theorem Fed.act (h : Fed L) (d : Duty) : FedStep L (actLog L d).1.1 (actLog L d).2 ∧
    ∀ c ∈ (actLog L d).1.2, ∀ i, c.1 = .item i → ∀ x ∈ c.2, HoldsEnv (actLog L d).1.1 x := by
  classical
  have out {U : Local ep p} {ℓ : List (LogEntry (params L))} (hU : FedStep L U ℓ) :
      FedStep L {U with outbox := [], forwards := []} ℓ ∧
        ∀ c ∈ U.outbox ++ U.forwards.map forwardCandidate, ∀ i, c.1 = .item i → ∀ x ∈ c.2,
          HoldsEnv {U with outbox := [], forwards := []} x := by
    refine ⟨by simpa only [List.append_nil] using hU.trans hU.fed.drain, fun c hc i hi => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact (hU.fed.outbox c hc i hi).elim
    · obtain ⟨f, -, rfl⟩ := List.mem_map.mp hc
      exact (forwardCandidate_ne_item f i hi).elim
  have hact := receipts_act L d
  rw [← actLog_state] at hact
  replace hact := Pay.of_receipts hact
  cases d with
  | retry => exact out (h.retry _)
  | release => exact out h.release
  | receive t =>
    have h₀ : FedStep L {L with time := t, inbox := []} [] :=
      .keep h (List.forall_mem_nil _) .same
    exact out (foldLog_ind (L₀ := L) (I := fun U ℓ => FedStep L U ℓ)
      (fun (u : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
        processLog u x.1 x.2 (.duty (.receive t))) L.inbox
      (fun _ _ x _ hU => hU.trans (hU.fed.process x.1 x.2 _)) h₀)
  | tick t =>
    refine out (.own h (List.forall_mem_singleton.mpr nofun) (.same (tick_envelopes ..)
      (tick_observations ..)) rfl rfl rfl (publish_outbox _ _))
  | offer s =>
    simp only [actLog, Family.act]
    split
    · exact ⟨.keep h (List.forall_mem_nil _) .same,
        List.forall_mem_singleton.mpr nofun⟩
    · exact ⟨.refl h, List.forall_mem_nil _⟩
  | attest =>
    have hlog {g : Origin p.n} : ∀ e ∈ entries L g ((Goldilocks.Node.acToFG L.node L.time).1,
        [(Goldilocks.Node.acToFG L.node L.time).2.1]), ∀ D, e.cut ≠ .fg (.block D true) :=
      List.forall_mem_singleton.mpr nofun
    revert hact
    simp only [actLog]
    split
    · exact fun _ => ⟨.refl h, List.forall_mem_nil _⟩
    split
    · exact fun hact => ⟨.keep h hlog hact, List.forall_mem_nil _⟩
    split
    · exact fun hact => ⟨.keep h (List.forall_mem_append.mpr
        ⟨hlog, List.forall_mem_singleton.mpr nofun⟩) hact, List.forall_mem_nil _⟩
    · exact fun hact => ⟨.keep h (List.forall_mem_append.mpr
        ⟨hlog, List.forall_mem_singleton.mpr nofun⟩) hact, List.forall_mem_singleton.mpr nofun⟩
  | propose s =>
    have hlog {g : Origin p.n} : ∀ e ∈ entries L g ((Goldilocks.Node.acProposal L.node L.time).1,
        [(Goldilocks.Node.acProposal L.node L.time).2.1]), ∀ D, e.cut ≠ .fg (.block D true) :=
      List.forall_mem_singleton.mpr nofun
    revert hact
    simp only [actLog]
    split
    · exact fun hact => ⟨.keep h hlog hact, List.forall_mem_nil _⟩
    · refine fun hact => ⟨.keep h hlog hact, List.forall_mem_singleton.mpr
        fun i _ x hx e he _ => ?_⟩
      subst he
      have henv := mem_carried_envelope hx
      split at henv
      · obtain ⟨⟨e', t⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp henv
        exact ⟨t, hact.1 (List.mem_of_find?_eq_some hf)⟩
      · cases henv

end Carried

section Run

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

omit [DecidableEq V] in
/-- **The steps of an engine event**, whose released items carry only envelopes that are held. -/
private theorem fed_eventInd (ρ : Run (epbsFamily ep) E) (v : V)
    (nd₀ : CallLog.EngineNode ep E) : CallLog.EventInd ρ v (fun _ => True) nd₀
      fun nd _ ℓ cs => FedStep nd₀.st nd.st ℓ ∧ ∀ c ∈ cs, HoldsCarried nd.st c where
  record nd _ _ c cs d h := by
    have hr := h.1.fed.recordOwn (h.2 c List.mem_cons_self)
      (digests (P := protoOf (epbsFamily ep) E) ρ.hash c) d
    exact ⟨h.1.trans hr, fun x hx => (h.2 x (List.mem_cons_of_mem _ hx)).mono hr.env⟩
  skip _ _ _ _ _ _ h := ⟨h.1, fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩
  act nd _ _ d _ h := by
    obtain ⟨ha, hc⟩ := h.1.fed.act d
    refine ⟨h.1.trans ha, fun c hcs i hi x hx => ?_⟩
    have he := CallLog.actLog_state nd.st d
    dsimp only at hcs
    rw [he] at hc ⊢
    erw [he] at hcs
    obtain ⟨m, cs, hm, -, -, rfl⟩ := ρ.mem_signedCandidate_msgs.mp hcs
    exact hc (m, cs) hm i hi x hx
  gossip nd _ _ t h := by
    refine ⟨h.1, fun c hc i hi => ?_⟩
    obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp hc
    change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
    split at hmc
    · cases hmc
    · obtain rfl := List.mem_singleton.mp hmc
      cases hi

private theorem fed_event (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    (h : Fed (Reads.atCut r v i)) :
    FedStep (Reads.atCut r v i) (Reads.atCut r v (i + 1)) (eventLog r v i) := by
  have start (U : Family.Local ep (pubOf r.1)) (hr : Pay (Reads.atCut r v i) U)
      (hb : U.node.fg.blocks = (Reads.atCut r v i).node.fg.blocks)
      (hs : U.seen = (Reads.atCut r v i).seen) (hp : U.pending ⊆ (Reads.atCut r v i).pending)
      (ho : U.outbox ⊆ (Reads.atCut r v i).outbox) : FedStep (Reads.atCut r v i) U [] :=
    .keep h (List.forall_mem_nil _) hr hb (fun _ hc => .inl (hs ▸ hc))
      (fun _ hx => .inl (hp hx)) fun _ hc => .inl (ho hc)
  refine CallLog.next_cut_cases (r := r) (I := fun U ℓ => FedStep (Reads.atCut r v i) U ℓ) (.refl h)
    (fun t _ => ?_) (fun o t _ => ?_) fun t _ => ?_
  · have h₀ := start ((protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t
      (mempool r.2.inbox v t)) .same rfl rfl (List.Subset.refl _) (List.Subset.refl _)
    by_cases hw : r.1.awake v t = true
    · exact ((fed_eventInd r.2 v _).tick hw (fun _ _ => trivial) ⟨h₀, List.forall_mem_nil _⟩).1
    · rw [CallLog.tickLog_of_asleep hw]
      exact h₀
  · exact ((fed_eventInd r.2 v _).deliver (fun _ _ => trivial) ⟨start _ .same rfl rfl
      (List.Subset.refl _) (List.Subset.refl _), List.forall_mem_nil _⟩).1
  · exact .keep h (List.forall_mem_singleton.mpr nofun) .same (hp := nofun) (ho := nofun)

/-- **Every node is `Fed` at every cut of a run.** -/
private theorem fed_atCut (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    Fed (Reads.atCut r v i) := by
  induction i with
  | zero => exact {
      seen := nofun
      stamped := fun _ ⟨_, h⟩ => nomatch h
      pending := nofun
      outbox := nofun
      full := FullParentsReady.init _ _ }
  | succ i ih => exact (fed_event r v i ih).fed

/-- **Every accepted block of an event** that binds its parent FULL found the parent's payload ready
before its call. -/
theorem entryReady_eventLog (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    ∀ e ∈ eventLog r v i, ∀ D : Beacon (Fintype.card V), e.cut = .fg (.block D true) →
      ∃ ρ C, D.parent = some ρ ∧ (Reads.atCut r v (i + 1)).node.fg.blocks ρ = some C ∧
        (D.acPayload.parentPayload = some C.acPayload.bid.digest →
          ReadyPayload C e.acPre.holds e.acPre.sampled id) :=
  (fed_event r v i (fed_atCut r v i)).log

/-- **Every node at every cut binds a held parent FULL only with the parent's payload ready.** -/
theorem run_fullParentsReady (ρ : Run (epbsFamily ep) E) (i : Nat) (v : V) :
    FullParentsReady (hn := Nat.zero_lt_of_lt (ρ.ownKey v).isLt) (ρ.stateBefore i v).st.node :=
  (fed_atCut ⟨E, ρ⟩ v i).full

/-- The node that the proposal duty reads is `Fed`. -/
private theorem fed_tick_duty (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (t : Time) :
    Fed (r.2.dutyStep v ⟨(protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t
      (mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩ (.tick t)).1.st := by
  let nd : CallLog.EngineNode ep r.1 := ⟨(protoOf (epbsFamily ep) r.1).clock
    (r.2.stateBefore i v).st t (mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩
  have h : Fed nd.st := (FedStep.keep (fed_atCut r v i) (List.forall_mem_nil _)
    .same : FedStep (Reads.atCut r v i) nd.st []).fed
  have := ((fed_eventInd r.2 v nd).duty (d := .tick t) trivial (R := []) (ℓ := [])
    ⟨.refl h, List.forall_mem_nil _⟩).1.fed
  rwa [CallLog.dutyStepLog_state] at this

variable {r : (epbsSystem ep V).Run} {i : Nat} {B C : Beacon (Fintype.card V)}

/-- Every FULL ancestor, in the proposer's frame, of an honest proposal's parent had its payload
ready at the proposer: either the walk chose the FULL status itself, which needs a ready payload,
or a held block binds it FULL, which the store admitted only with its payload ready. -/
theorem proposed_full_ancestor_ready (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) (hB : B ∈ q.frame.tree)
    (hext : Extends q.frame ⟨B.root, .full⟩ ⟨C.parent.getD ep.genesisRoot,
      if C.acPayload.parentPayload.isSome then .full else .empty⟩) :
    let A := (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac
    ReadyPayload B A.holds A.sampled id := by
  have hInv := (fed_tick_duty r (r.2.key C.proposer) i (4 * r.1.ΔAC * C.slot)).full
  obtain ⟨_, q', _, hwalk, _, huniq, hparent, hheader, hobs, -⟩ := proposed_walk_read hC hpos
  generalize (r.2.dutyStep (r.2.key C.proposer) _ (.tick (4 * r.1.ΔAC * C.slot))).1.st = L at *
  have he := huniq q hq hk
  subst q
  have hd := proposer_tally_domain _ _ _ _ hwalk
  rw [hd.1] at hB hext
  have unique := erased_frame_root_unique L
  suffices h : ReadyPayload B L.node.ac.holds L.node.ac.sampled id from
    ready_mono hobs.2 hobs.1 h
  rcases hext.cases_head with heq | ⟨c, hedge, -⟩
  · -- The parent node itself is `(B, FULL)`: the walk chose FULL inside its domain.
    have hroot := congrArg Node.root heq
    have hstat := congrArg Node.status heq
    dsimp only at hroot hstat
    have hsome : C.acPayload.parentPayload.isSome := by
      by_contra hn
      rw [ite_eq_right hn] at hstat
      cases hstat
    rw [hheader] at hsome
    have hs : (AC.walk (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) (4 * r.1.ΔAC * C.slot) true).2.1.status =
          .full := by
      by_contra hn
      rw [ite_eq_right hn] at hsome
      cases hsome
    obtain ⟨X, hX, hXr, hrest⟩ := proposal_full_in_domain _ _ _ _ hs
    have hready := (hrest.resolve_left (by rw [hs]; exact Status.noConfusion)).1 hs
    have hhead := AC.beacon_eq_of_mem unique hX.1 hXr
    have hXB : X = B := by
      refine unique X hX.1 B hB ?_
      rw [hroot, hparent]
      exact (congrArg Goldilocks.Block.root hhead).symm
    subst hXB
    exact hready
  · -- A held block binds `B` FULL: the store admitted it with a sample of `B`'s payload.
    obtain ⟨B', hB', hBr, hcase⟩ := hedge
    have hBB : B' = B := unique B' hB' B hB hBr
    subst hBB
    rcases hcase with ⟨hn, -⟩ | ⟨-, D, hD, -, hbind⟩
    · cases hn
    obtain ⟨D0, ⟨hD0, -⟩, rfl⟩ := hD
    obtain ⟨B0, ⟨hB0, -⟩, rfl⟩ := hB'
    exact hInv.ready_of_binding (B := B0) (C := D0) hB0 hD0 hbind

end Run

end Consensus.EpbsGoldilocks

end
