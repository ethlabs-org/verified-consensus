module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ForwardingInvariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationProvenance

public section

/-! # Decoder inventory of the witnessed envelope

`WrappersDecoded` for the witnessed forwarding envelope: each stored or pending wrapper decodes
with `witnessedDecodeForward`, and `witnessedQueueAccepted` preserves it. -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape
open Shape Blocks
open Consensus.Model

variable {binding : VoteBinding}

/-- Decoder invariant for the durable map and the pending queue. Each stored root names
the decoded child of a same-origin wrapper, whose stamp does not exceed the local clock.
Recursive decoding certifies parent identity, strict parent slot order and nondecreasing
parent timestamps. Reachability and correspondence with the held-block map remain separate. -/
structure WitnessedWrappersDecoded {sp : AC.ACParams}
    (tables : Wire sp.n binding → List (Header Info × Nat)) (st : State sp binding) : Prop where
  stored : ∀ root o, st.wrappers root = some o →
    ∃ t p B, witnessedDecodeForward sp (tables o) o = some (st.self, t, p, B) ∧
      B.root = root ∧ t ≤ st.now
  pending : ∀ o ∈ pendingWrappers st,
    ∃ t p B, witnessedDecodeForward sp (tables o) o = some (st.self, t, p, B) ∧ t ≤ st.now

/-- Changes outside the durable map and queue, and forward clock movement, preserve decoding.
This covers state-only handler work without treating it as a new publication. -/
theorem WitnessedWrappersDecoded.mono {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)}
    {st st' : State sp binding} (h : WitnessedWrappersDecoded tables st)
    (hself : st'.self = st.self) (hmap : st'.wrappers = st.wrappers)
    (hqueue : st'.forwards = st.forwards) (ht : st.now ≤ st'.now) :
    WitnessedWrappersDecoded tables st' := by
  constructor
  · intro root o ho
    rw [hmap] at ho
    obtain ⟨t, p, B, hd, hr, htime⟩ := h.stored root o ho
    exact ⟨t, p, B, hself ▸ hd, hr, htime.trans ht⟩
  · intro o ho
    rw [pendingWrappers_eq, hqueue, hself, ← pendingWrappers_eq] at ho
    obtain ⟨t, p, B, hd, htime⟩ := h.pending o ho
    exact ⟨t, p, B, hself ▸ hd, htime.trans ht⟩

/-- Empty runtime maps and queues satisfy the decoder invariant without wire premises. -/
theorem witnessedWrappersDecoded_empty {sp : AC.ACParams}
    (tables : Wire sp.n binding → List (Header Info × Nat))
    (st : State sp binding) (hm : ∀ root, st.wrappers root = none) (hq : st.forwards = []) :
    WitnessedWrappersDecoded tables st := by
  constructor
  · intro root o ho
    rw [hm root] at ho
    cases ho
  · intro o ho
    simp only [pendingWrappers_eq, hq, List.map_nil, List.not_mem_nil] at ho

/-- Enqueuing a decoded child preserves both decoder inventories. The new child's
decoding must be established from its accepted payload and the selected parent's facts. -/
theorem WitnessedWrappersDecoded.enqueue {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)}
    {st : State sp binding} (h : WitnessedWrappersDecoded tables st) (B : Blk sp)
    (root : Nat) (p : Option (Wire sp.n binding)) (hr : B.parent = some root)
    (hp : (if root = sp.genesisRoot then some none else
      (st.wrappers root).map some) = some p)
    (hd : witnessedDecodeForward sp
      (tables (witnessedForwardObj sp st.self st.now p
        ((witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers) B))
      (witnessedForwardObj sp st.self st.now p
        ((witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers) B) =
        some (st.self, st.now, p, B)) :
    WitnessedWrappersDecoded tables (witnessedQueueAccepted st B) := by
  have hm := (witnessedQueueAccepted_of_parent st B root p hr hp).1
  have hq := (witnessedQueueAccepted_of_parent st B root p hr hp).2
  have hs : (witnessedQueueAccepted st B).self = st.self := by simp [witnessedQueueAccepted, hr, hp]
  have ht := witnessedQueueAccepted_now st B
  constructor
  · intro r o ho
    rw [hm] at ho
    by_cases he : r = B.root
    · subst r
      simp only [Function.update_self, Option.some.injEq] at ho
      subst o
      exact ⟨st.now, p, B, hs ▸ hd, rfl, ht ▸ le_rfl⟩
    · rw [Function.update_of_ne he] at ho
      obtain ⟨t, p', A, hdec, hroot, htime⟩ := h.stored r o ho
      exact ⟨t, p', A, hs ▸ hdec, hroot, ht ▸ htime⟩
  · intro o ho
    rw [pendingWrappers_eq, hq, List.map_append, hs] at ho
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨t, p', A, hdec, htime⟩ := h.pending o ((pendingWrappers_eq st).symm ▸ ho)
      exact ⟨t, p', A, hs ▸ hdec, ht ▸ htime⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ho
      subst o
      exact ⟨st.now, p, B, hs ▸ hd, ht ▸ le_rfl⟩

/-- The engine digest tables let a decoded child and the selected durable parent certify
the new wrapper. Parent slot order is explicit until supplied by the held-block invariant. -/
theorem WitnessedWrappersDecoded.engine_enqueue {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (st : State (S.params (pubOf E) hn) S.vote)
    (h : WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (B : Blk (S.params (pubOf E) hn)) (root : Nat) (p : Option (Wire (Fintype.card V) S.vote))
    (hr : B.parent = some root)
    (hp : (if root = (S.params (pubOf E) hn).genesisRoot then some none else
      (st.wrappers root).map some) = some p)
    (hb : decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
      (blockObj _ B) = some B)
    (ht : 0 ≤ st.now) (hs : (S.params (pubOf E) hn).toParams.slotTime B.slot ≤ st.now)
    (hslot : ∀ parent pt pp A, st.wrappers root = some parent →
      witnessedDecodeForward (S.params (pubOf E) hn) (digests rho.hash parent) parent =
        some (st.self, pt, pp, A) → A.slot < B.slot) :
    WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash)
      (witnessedQueueAccepted st B) := by
  apply h.enqueue B root p hr hp
  generalize (witnessRoots (S.params (pubOf E) hn) (st.node.fg.keptσ root) B).filterMap
    st.wrappers = ws
  have hc : Obj.Contains (witnessedForwardObj (S.params (pubOf E) hn) st.self st.now p ws B)
      (blockObj _ B) :=
    Obj.Contains.step (List.mem_append_right _ (List.mem_singleton_self _)) (Obj.Contains.refl _)
  have hb' := decodeBlock_transport hb (show
      rootOf (digests rho.hash (witnessedForwardObj (S.params (pubOf E) hn) st.self st.now p ws B))
        (headerOf _ B) = rootOf (digests rho.hash (blockObj _ B)) (headerOf _ B) by
    exact (rootOf_digests_of_mem S rho _ _ (List.mem_filterMap.mpr ⟨_, hc, rfl⟩)).trans
      (rootOf_digests_blockObj S rho hn B).symm)
  by_cases hg : root = (S.params (pubOf E) hn).genesisRoot
  · simp only [hg, ↓reduceIte, Option.some.injEq] at hp
    subst p
    exact witnessedDecodeForward_genesis _ _ _ _ B hb' (hr.trans (congrArg some hg)) ht hs
  · simp only [hg, ↓reduceIte, Option.map_eq_some_iff] at hp
    obtain ⟨parent, hparent, rfl⟩ := hp
    obtain ⟨pt, pp, A, hd, hroot, htime⟩ := h.stored root parent hparent
    have hcontains : Obj.Contains
        (witnessedForwardObj (S.params (pubOf E) hn) st.self st.now (some parent) ws B) parent :=
      Obj.Contains.step (by simp [witnessedForwardObj, Obj.carried]) (Obj.Contains.refl _)
    exact witnessedDecodeForward_parent _ st.self st.now pt ws B A parent pp hb'
      ((witnessedDecodeForward_receipt_iff S rho hn hcontains).mpr hd)
      (hr.trans (congrArg some hroot.symm)) (hroot ▸ hg)
      (hslot parent pt pp A hparent hd) htime ht hs

/-- Draining pending traffic preserves durable decoding; retained candidates inherit their
old witnesses. This applies to a poll's queue clear without assuming a publication occurred. -/
theorem WitnessedWrappersDecoded.drain {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)}
    {st st' : State sp binding} (h : WitnessedWrappersDecoded tables st)
    (hself : st'.self = st.self) (hmap : st'.wrappers = st.wrappers)
    (hqueue : pendingWrappers st' ⊆ pendingWrappers st) (ht : st.now ≤ st'.now) :
    WitnessedWrappersDecoded tables st' := by
  constructor
  · intro root o ho
    rw [hmap] at ho
    obtain ⟨t, p, B, hd, hr, htime⟩ := h.stored root o ho
    exact ⟨t, p, B, hself ▸ hd, hr, htime.trans ht⟩
  · intro o ho
    obtain ⟨t, p, B, hd, htime⟩ := h.pending o (hqueue ho)
    exact ⟨t, p, B, hself ▸ hd, htime.trans ht⟩

end Consensus.Goldilocks.Simulation

end
