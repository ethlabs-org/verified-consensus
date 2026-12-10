module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Interface
public import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EngineSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Outbox

public section

/-! # Forwarding queue and wrapper-map invariants of the revised publisher

Implementation invariants of the forwarding runtime, not paper proofs: a newly queued candidate
comes from this acceptance (`queueAccepted_forward_origin`), every durable wrapper has an earlier
publication witness or a pending envelope (`WrappersAccounted`), each pending envelope carries
only objects held before its queue position (`PendingReady`), and the durable wrapper map covers
every held non-genesis root at every event boundary (`WrappersCover`, `stateAt_wrappersCover`).
`Forwarding` states the publication contracts on them. -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Shape Blocks
open Consensus.Model

variable {binding : VoteBinding}

/-- A newly queued candidate comes from this acceptance, at the current clock, using
either genesis or the exact parent wrapper already in the durable map. Missing parents
do not manufacture candidates. This local fact does not assume the parent exists. -/
private theorem queueAccepted_forward_origin {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp)
    (q : Time × List (Wire sp.n binding)) (hq : q ∈ (queueAccepted st B).forwards) :
    q ∈ st.forwards ∨ ∃ root p, B.parent = some root ∧
      (if root = sp.genesisRoot then some none else (st.wrappers root).map some) = some p ∧
      q = (st.now, p.toList ++ [blockObj sp B]) := by
  unfold queueAccepted at hq
  split at hq
  · exact Or.inl hq
  · rename_i root hroot
    cases hp : (if root = sp.genesisRoot then some none else
        (st.wrappers root).map some) with
    | none => simp only [hp] at hq; exact Or.inl hq
    | some p =>
      simp only [hp] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inl hq
      · exact Or.inr ⟨root, p, hroot, hp, List.mem_singleton.mp hq⟩

/-- A newly queued candidate comes from this acceptance, at the current clock, using
either genesis or the exact parent wrapper already in the durable map. Missing parents
do not manufacture candidates. This local fact does not assume the parent exists. -/
private theorem witnessedQueueAccepted_forward_origin {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp)
    (q : Time × List (Wire sp.n binding)) (hq : q ∈ (witnessedQueueAccepted st B).forwards) :
    q ∈ st.forwards ∨ ∃ root p, B.parent = some root ∧
      (if root = sp.genesisRoot then some none else (st.wrappers root).map some) = some p ∧
      q = (st.now, p.toList ++ (witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers ++
        [blockObj sp B]) := by
  unfold witnessedQueueAccepted at hq
  split at hq
  · exact Or.inl hq
  · rename_i root hroot
    cases hp : (if root = sp.genesisRoot then some none else
        (st.wrappers root).map some) with
    | none => simp only [hp] at hq; exact Or.inl hq
    | some p =>
      simp only [hp] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inl hq
      · exact Or.inr ⟨root, p, hroot, hp, List.mem_singleton.mp hq⟩

/-- The publisher clock is unchanged while constructing a wrapper. -/
theorem queueAccepted_now {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp) :
    (queueAccepted st B).now = st.now := by
  unfold queueAccepted
  split
  · rfl
  · dsimp only
    split <;> rfl

/-- A parent available in the durable map is used exactly, and the fresh wrapper is
remembered before subsequent acceptance cuts are processed. This is the local
parent-first step, not the reachable-state theorem ensuring the parent is available. -/
theorem queueAccepted_of_parent {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp)
    (root : Nat) (p : Option (Wire sp.n binding)) (hr : B.parent = some root)
    (hp : (if root = sp.genesisRoot then some none else
      (st.wrappers root).map some) = some p) :
    (queueAccepted st B).wrappers =
      Function.update st.wrappers B.root (some (forwardObj sp st.self st.now p B)) ∧
    (queueAccepted st B).forwards = st.forwards ++ [(st.now, p.toList ++ [blockObj sp B])] := by
  simp [queueAccepted, hr, hp]

/-- The publisher clock is unchanged while constructing a witnessed wrapper. -/
theorem witnessedQueueAccepted_now {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp) :
    (witnessedQueueAccepted st B).now = st.now := by
  unfold witnessedQueueAccepted
  split
  · rfl
  · dsimp only
    split <;> rfl

/-- A parent available in the durable map is used exactly, and the fresh wrapper is
remembered before subsequent acceptance cuts are processed. This is the local
parent-first step, not the reachable-state theorem ensuring the parent is available. -/
theorem witnessedQueueAccepted_of_parent {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp)
    (root : Nat) (p : Option (Wire sp.n binding)) (hr : B.parent = some root)
    (hp : (if root = sp.genesisRoot then some none else
      (st.wrappers root).map some) = some p) :
    (witnessedQueueAccepted st B).wrappers =
      Function.update st.wrappers B.root (some (witnessedForwardObj sp st.self st.now p
        ((witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers) B)) ∧
    (witnessedQueueAccepted st B).forwards = st.forwards ++
      [(st.now, p.toList ++ (witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers ++
        [blockObj sp B])] := by
  simp [witnessedQueueAccepted, hr, hp]

/-- The own index is unchanged while constructing a wrapper. -/
theorem queueAccepted_self {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp) :
    (queueAccepted st B).self = st.self := by
  unfold queueAccepted
  split
  · rfl
  · dsimp only
    split <;> rfl

/-- The own index is unchanged while constructing a wrapper. -/
theorem witnessedQueueAccepted_self {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp) :
    (witnessedQueueAccepted st B).self = st.self := by
  unfold witnessedQueueAccepted
  split
  · rfl
  · dsimp only
    split <;> rfl

/-- `on_block` changes `K` only by admitting its block under a new root, with a kept parent;
otherwise `K` is unchanged. -/
theorem node_onBlock_kept {sp : AC.ACParams} (self : Fin sp.n)
    (nd : NodeState (goldilocksNode sp)) (t : Time) (B : Blk sp) :
    (Node.onBlock self nd t B).1.fg.kept = nd.fg.kept ∨
      (nd.fg.kept B.root = none ∧
        (Node.onBlock self nd t B).1.fg.kept = Function.update nd.fg.kept B.root (some B) ∧
        ∃ pr, B.parent = some pr ∧ (nd.fg.kept pr).isSome) := by
  unfold Node.onBlock
  split
  · exact Or.inl rfl
  · split
    · cases hk : nd.fg.keep B with
      | none => left; simp only [Option.getD_none]
      | some st' =>
        obtain ⟨pr, σ', hp, hkn, hkp, -, -, rfl⟩ := Store.keep_eq_some hk
        exact Or.inr ⟨hkn, by simp only [Option.getD_some], pr, hp, hkp⟩
    · rename_i fg' hfg
      obtain ⟨pr, -, hp, -, -, -, -, -⟩ := Store.onBlock_eq_some hfg
      obtain ⟨hkn, hkp, -⟩ := Store.onBlock_kept_guards hfg hp
      exact Or.inr ⟨hkn, (Store.onBlock_kept hfg).1, pr, hp, hkp⟩

/-- `on_block`'s block is newly kept exactly when the call admits it to `K`. -/
theorem node_onBlock_fresh_iff {sp : AC.ACParams} (self : Fin sp.n)
    (nd : NodeState (goldilocksNode sp)) (t : Time) (B : Blk sp) :
    ((nd.fg.kept B.root).isNone ∧ ((Node.onBlock self nd t B).1.fg.kept B.root).isSome) ↔
      (nd.fg.kept B.root = none ∧
        (Node.onBlock self nd t B).1.fg.kept = Function.update nd.fg.kept B.root (some B) ∧
        ∃ pr, B.parent = some pr ∧ (nd.fg.kept pr).isSome) := by
  constructor
  · rintro ⟨h0, h1⟩
    rcases node_onBlock_kept self nd t B with he | h
    · rw [he] at h1
      rw [Option.isNone_iff_eq_none] at h0
      rw [h0] at h1
      cases h1
    · exact h
  · rintro ⟨h0, he, -⟩
    rw [he, Function.update_self, h0]
    exact ⟨rfl, rfl⟩

/-- A block call that newly admits its block to `K` is not of a future slot, and its block's state
is the transition of its kept parent's state. -/
theorem node_onBlock_fresh_facts {sp : AC.ACParams} (self : Fin sp.n)
    (nd : NodeState (goldilocksNode sp)) (t : Time) (B : Blk sp)
    (hr : nd.fg.Reachable (goldilocksNode sp).genesisPayload)
    (hf : (nd.fg.kept B.root).isNone ∧ ((Node.onBlock self nd t B).1.fg.kept B.root).isSome) :
    B.slot ≤ sp.toParams.slotOf t ∧ ∃ pr, ∃ σ' : FG.ChainState sp.n, B.parent = some pr ∧
      (nd.fg.kept pr).isSome ∧
        sp.toParams.fg.stateTransition (nd.fg.keptσ pr) B.fgView = some σ' := by
  obtain ⟨h0, h1⟩ := hf
  rw [Option.isNone_iff_eq_none] at h0
  unfold Node.onBlock at h1
  split at h1
  · simp only [h0, Option.isSome_none, Bool.false_eq_true] at h1
  · rename_i hfut
    refine ⟨Nat.le_of_not_lt hfut, ?_⟩
    split at h1
    · cases hk : nd.fg.keep B with
      | none =>
        simp only [hk, Option.getD_none, h0, Option.isSome_none, Bool.false_eq_true] at h1
      | some st' =>
        obtain ⟨pr, σ', hp, -, hkp, -, hσ, -⟩ := Store.keep_eq_some hk
        exact ⟨pr, σ', hp, hkp, hσ⟩
    · rename_i fg' hfg
      obtain ⟨pr, σ', hp, -, hheld, -, hσ, -⟩ := Store.onBlock_eq_some hfg
      obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hheld
      have hkσ := hr.keptσ_eq (r := pr) hQ
      refine ⟨pr, σ', hp, (Store.onBlock_kept_guards hfg hp).2.1, ?_⟩
      rw [hkσ]; exact hσ

/-- An accepting block call newly admits its block to `K`. -/
theorem node_onBlock_fresh_of_accepted {sp : AC.ACParams} (self : Fin sp.n)
    (nd : NodeState (goldilocksNode sp)) (t : Time) (B : Blk sp)
    (h : Cut.fg (.block B true) ∈ (Node.onBlock self nd t B).2) :
    (nd.fg.kept B.root).isNone ∧ ((Node.onBlock self nd t B).1.fg.kept B.root).isSome := by
  unfold Node.onBlock at h ⊢
  split at h
  · simp at h
  · rename_i hf
    simp only [hf, ↓reduceIte]
    split at h
    · simp at h
    · rename_i fg' hfg
      rw [hfg]
      obtain ⟨pr, -, hp, -⟩ := Store.onBlock_eq_some hfg
      refine ⟨by rw [(Store.onBlock_kept_guards hfg hp).1]; rfl, ?_⟩
      change (fg'.kept B.root).isSome
      rw [(Store.onBlock_kept hfg).1, Function.update_self]; rfl

/-- The publications of a block receipt: when the call newly admits its block to `K`, those of
`witnessedQueueAccepted`; otherwise none. -/
theorem witnessedApply_onBlock_publications {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp) :
    ((st.node.fg.kept B.root).isNone ∧
        ((Node.onBlock st.self st.node st.now B).1.fg.kept B.root).isSome →
      (witnessedApply st none (Node.onBlock st.self st.node st.now B)).wrappers =
          (witnessedQueueAccepted st B).wrappers ∧
        (witnessedApply st none (Node.onBlock st.self st.node st.now B)).forwards =
          (witnessedQueueAccepted st B).forwards) ∧
    (¬ ((st.node.fg.kept B.root).isNone ∧
        ((Node.onBlock st.self st.node st.now B).1.fg.kept B.root).isSome) →
      (witnessedApply st none (Node.onBlock st.self st.node st.now B)).wrappers = st.wrappers ∧
        (witnessedApply st none (Node.onBlock st.self st.node st.now B)).forwards =
        st.forwards) := by
  unfold Node.onBlock
  split
  · refine ⟨fun h => ?_, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨h0, h1⟩ := h
    rw [Option.isNone_iff_eq_none] at h0
    simp only [h0, Option.isSome_none, Bool.false_eq_true] at h1
  · split
    · refine ⟨fun h => ?_, fun h => ?_⟩ <;>
        simp only [witnessedApply, List.foldl_cons, List.foldl_nil]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact ⟨rfl, rfl⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩ <;>
        simp only [witnessedApply, List.foldl_cons, List.foldl_nil]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact ⟨rfl, rfl⟩

/-- The immutable signed forwarding queue, before a poll clears its returned state. -/
def pendingWrappers {sp : AC.ACParams}
    (st : State sp binding) : List (Wire sp.n binding) :=
  st.forwards.map fun q => .mk (.signed st.self .poll) (.data (.forward q.1)) q.2

/-- The signed queue preserves the order of the runtime's pending payloads. -/
theorem pendingWrappers_eq {sp : AC.ACParams}
    (st : State sp binding) : pendingWrappers st =
      st.forwards.map (fun q => .mk (.signed st.self .poll) (.data (.forward q.1)) q.2) := by
  rfl

/-- Every durable entry has either an earlier publication witness (`prior`) or an exact
pending envelope. Parent-before-child ordering and child holdings are separate obligations. -/
def WrappersAccounted {sp : AC.ACParams}
    (prior : Wire sp.n binding → Prop) (st : State sp binding) : Prop :=
  ∀ root o, st.wrappers root = some o → prior o ∨ o ∈ pendingWrappers st

/-- Characterize the map/queue invariant without exporting its definition body. -/
theorem wrappersAccounted_iff {sp : AC.ACParams}
    (prior : Wire sp.n binding → Prop)
    (st : State sp binding) : WrappersAccounted prior st ↔
      ∀ root o, st.wrappers root = some o → prior o ∨ o ∈ pendingWrappers st := by
  rfl

/-- Enqueue preserves exact durable-entry provenance, retaining the new envelope as
pending rather than prematurely counting it as published. -/
private theorem wrappersAccounted_witnessedQueueAccepted {sp : AC.ACParams}
    (prior : Wire sp.n binding → Prop)
    (st : State sp binding) (B : Blk sp) (h : WrappersAccounted prior st) :
    WrappersAccounted prior (witnessedQueueAccepted st B) := by
  rw [wrappersAccounted_iff] at h ⊢
  unfold witnessedQueueAccepted
  split
  · exact h
  · rename_i root hr
    cases hp : (if root = sp.genesisRoot then some none else
        (st.wrappers root).map some) with
    | none => simpa only [hp] using h
    | some p =>
      intro r o ho
      change Function.update st.wrappers B.root
        (some (witnessedForwardObj sp st.self st.now p
          ((witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers) B)) r = some o at ho
      by_cases he : r = B.root
      · subst r
        rw [Function.update_self] at ho
        cases ho
        right
        simp only [pendingWrappers_eq, List.map_append, List.map_cons, List.map_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr rfl
      · rw [Function.update_of_ne he] at ho
        rcases h r o ho with ho | ho
        · exact Or.inl ho
        · right
          simp only [pendingWrappers_eq, List.map_append]
          rw [pendingWrappers_eq] at ho
          exact List.mem_append_left _ ho

/-- The exact selected non-genesis parent is already published or in the old queue;
it is never justified by the newly appended child's envelope. -/
private theorem wrappersAccounted_parent {sp : AC.ACParams}
    (prior : Wire sp.n binding → Prop)
    (st : State sp binding) (h : WrappersAccounted prior st) (root : Nat) (p : Wire sp.n binding)
    (hp : (if root = sp.genesisRoot then some none else
      (st.wrappers root).map some) = some (some p)) :
    prior p ∨ p ∈ pendingWrappers st := by
  by_cases hg : root = sp.genesisRoot
  · simp only [hg, ↓reduceIte, Option.some.injEq] at hp
    cases hp
  · simp only [hg, ↓reduceIte, Option.map_eq_some_iff] at hp
    obtain ⟨q, hq, he⟩ := hp
    cases he
    exact (wrappersAccounted_iff prior st).mp h root p hq

/-- At enqueue, the selected parent and canonical child are available before the fresh
envelope: the parent is held or belongs to the old queue, while child holdings are supplied
by the actual block receipt or own-block release. No publication is inferred from storage. -/
private theorem wrappersAccounted_carried {sp : AC.ACParams}
    (seen : List (Wire sp.n binding))
    (st : State sp binding) (B : Blk sp) (root : Nat) (p : Option (Wire sp.n binding))
    (h : WrappersAccounted (fun o => o ∈ seen.flatMap Obj.parts) st)
    (hp : (if root = sp.genesisRoot then some none else
      (st.wrappers root).map some) = some p)
    (hB : blockObj sp B ∈ seen.flatMap Obj.parts) (rs : List Nat) :
    ∀ c ∈ p.toList ++ rs.filterMap st.wrappers ++ [blockObj sp B],
      c ∈ (seen ++ pendingWrappers st).flatMap Obj.parts := by
  intro c hc
  rw [List.flatMap_append, List.mem_append]
  rcases List.mem_append.mp hc with hc | hc
  rcases List.mem_append.mp hc with hc | hc
  · cases p with
    | none => simp at hc
    | some parent =>
      have he : c = parent := by simpa only [Option.toList_some, List.mem_singleton] using hc
      subst c
      rcases wrappersAccounted_parent _ st h root parent hp with hh | hh
      · exact Or.inl hh
      · exact Or.inr (List.mem_flatMap.mpr ⟨parent, hh, Obj.Contains.refl parent⟩)
  · obtain ⟨r, -, hr⟩ := List.mem_filterMap.mp hc
    rcases (wrappersAccounted_iff _ st).mp h r c hr with hh | hh
    · exact Or.inl hh
    · exact Or.inr (List.mem_flatMap.mpr ⟨c, hh, Obj.Contains.refl c⟩)
  · have he := List.mem_singleton.mp hc
    exact Or.inl (he ▸ hB)

/-- Each pending envelope carries only objects held before its own queue position. -/
def PendingReady {n : Nat} (seen cs : List (Wire n binding)) : Prop :=
  ∀ i o, cs[i]? = some o → ∀ c ∈ o.carried,
    c ∈ (seen ++ cs.take i).flatMap Obj.parts

/-- Characterize ordered readiness without exporting its body. -/
theorem pendingReady_iff {n : Nat} (seen cs : List (Wire n binding)) : PendingReady seen cs ↔
    ∀ i o, cs[i]? = some o → ∀ c ∈ o.carried,
      c ∈ (seen ++ cs.take i).flatMap Obj.parts := by
  rfl

/-- Appending a child keeps all old prefix obligations unchanged; its own carried
objects may use the complete old queue, but not the child itself. -/
private theorem pendingReady_append {n : Nat} (seen cs : List (Wire n binding)) (o : Wire n binding)
    (h : PendingReady seen cs)
    (ho : ∀ c ∈ o.carried, c ∈ (seen ++ cs).flatMap Obj.parts) :
    PendingReady seen (cs ++ [o]) := by
  rw [pendingReady_iff] at h ⊢
  intro i q hi c hc
  by_cases hil : i < cs.length
  · rw [List.getElem?_append_left hil] at hi
    simpa only [List.take_append_of_le_length (Nat.le_of_lt hil)] using h i q hi c hc
  · have hle : cs.length ≤ i := Nat.le_of_not_gt hil
    rw [List.getElem?_append_right hle] at hi
    have he : i = cs.length := by
      have hb := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_singleton] at hb
      omega
    subst i
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst q
    simpa only [List.take_left] using ho c hc

/-- Acceptance appends a ready envelope when the canonical child is actually held.
The selected parent is justified by the old durable-map/queue invariant. -/
private theorem pendingReady_witnessedQueueAccepted {sp : AC.ACParams}
    (seen : List (Wire sp.n binding))
    (st : State sp binding) (B : Blk sp)
    (ha : WrappersAccounted (fun o => o ∈ seen.flatMap Obj.parts) st)
    (hr : PendingReady seen (pendingWrappers st))
    (hb : blockObj sp B ∈ seen.flatMap Obj.parts) :
    PendingReady seen (pendingWrappers (witnessedQueueAccepted st B)) := by
  unfold witnessedQueueAccepted
  cases hpar : B.parent with
  | none => exact hr
  | some root =>
    dsimp only
    cases hp : (if root = sp.genesisRoot then some none else
      (st.wrappers root).map some) with
    | none => exact hr
    | some p =>
      rw [pendingWrappers_eq]
      simp only [List.map_append, List.map_cons, List.map_nil]
      change PendingReady seen (pendingWrappers st ++ [witnessedForwardObj sp st.self st.now p
        ((witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers) B])
      apply pendingReady_append _ _ _ hr
      exact wrappersAccounted_carried seen st B root p ha hp hb _

/-- Actual block handling preserves readiness, including refusal. Child holdings must
come from the engine receipt or own release, rather than the store's acceptance result. -/
private theorem pendingReady_onBlock {sp : AC.ACParams}
    (seen : List (Wire sp.n binding))
    (st : State sp binding) (B : Blk sp)
    (ha : WrappersAccounted (fun o => o ∈ seen.flatMap Obj.parts) st)
    (hr : PendingReady seen (pendingWrappers st))
    (hb : blockObj sp B ∈ seen.flatMap Obj.parts) :
    PendingReady seen
      (pendingWrappers (witnessedApply st none (Node.onBlock st.self st.node st.now B))) := by
  have hpub := witnessedApply_onBlock_publications st B
  by_cases hf : (st.node.fg.kept B.root).isNone ∧
      ((Node.onBlock st.self st.node st.now B).1.fg.kept B.root).isSome
  · have hq := pendingReady_witnessedQueueAccepted seen st B ha hr hb
    rw [pendingWrappers_eq, witnessedQueueAccepted_self] at hq
    rw [pendingWrappers_eq, (hpub.1 hf).2]
    exact hq
  · rw [pendingWrappers_eq, (hpub.2 hf).2]
    exact hr

/-- After a complete drain, every durable entry is held: old entries were held already
and every previously pending envelope is now in the actual release output. -/
theorem wrappersAccounted_drained {sp : AC.ACParams}
    (seen released : List (Wire sp.n binding))
    (st : State sp binding)
    (ha : WrappersAccounted (fun c => c ∈ seen.flatMap Obj.parts) st)
    (hrel : ∀ o ∈ pendingWrappers st, o ∈ released) :
    ∀ root o, st.wrappers root = some o →
      o ∈ (seen ++ released).flatMap Obj.parts := by
  intro root o ho
  rw [List.flatMap_append, List.mem_append]
  rcases (wrappersAccounted_iff _ st).mp ha root o ho with hh | hh
  · exact Or.inl hh
  · exact Or.inr (List.mem_flatMap.mpr ⟨o, hrel o hh, Obj.Contains.refl o⟩)

/-- Enlarging actual holdings preserves ordered queue readiness. -/
theorem pendingReady_mono {n : Nat} {seen seen' cs : List (Wire n binding)}
    (hseen : ∀ o ∈ seen.flatMap Obj.parts, o ∈ seen'.flatMap Obj.parts)
    (h : PendingReady seen cs) : PendingReady seen' cs := by
  rw [pendingReady_iff] at h ⊢
  intro i o hi c hc
  have hh := h i o hi c hc
  rw [List.flatMap_append, List.mem_append] at hh ⊢
  exact hh.elim (fun hh => Or.inl (hseen c hh)) Or.inr

/-- Handler cut folds preserve exact map/queue accounting. -/
private theorem wrappersAccounted_apply {sp : AC.ACParams}
    (prior : Wire sp.n binding → Prop)
    (st : State sp binding)
    (origin : Option (Wire sp.n binding))
    (r : NodeState (goldilocksNode sp) × List (Cut (goldilocksNode sp)))
    (h : WrappersAccounted prior st) : WrappersAccounted prior (witnessedApply st origin r) := by
  let step := fun (s : State sp binding) (c : Cut (goldilocksNode sp)) => match c with
    | .fg (.block B _) =>
        if (st.node.fg.kept B.root).isNone ∧ (r.1.fg.kept B.root).isSome then witnessedQueueAccepted
        s B
        else s
    | _ => s
  have hstep (s : State sp binding) (c : Cut (goldilocksNode sp))
      (hs : WrappersAccounted prior s) :
      WrappersAccounted prior (step s c) ∧ (step s c).self = s.self := by
    cases c with
    | ac l => exact ⟨hs, rfl⟩
    | fg l =>
      cases l with
      | attest C a => exact ⟨hs, rfl⟩
      | attestation a => exact ⟨hs, rfl⟩
      | block B accepted =>
        change WrappersAccounted prior (if _ then _ else _) ∧ (if _ then _ else s).self = s.self
        split
        · exact ⟨wrappersAccounted_witnessedQueueAccepted prior s B hs, witnessedQueueAccepted_self
        s B⟩
        · exact ⟨hs, rfl⟩
  have hfold (cs : List (Cut (goldilocksNode sp))) : ∀ s,
      WrappersAccounted prior s →
      WrappersAccounted prior (cs.foldl step s) ∧ (cs.foldl step s).self = s.self := by
    induction cs with
    | nil => intro s hs; exact ⟨hs, rfl⟩
    | cons c cs ih =>
      intro s hs
      have hc := hstep s c hs
      have ht := ih (step s c) hc.1
      exact ⟨ht.1, ht.2.trans hc.2⟩
  obtain ⟨hi, he⟩ := hfold r.2 st h
  rw [wrappersAccounted_iff] at hi ⊢
  intro root o ho
  rcases hi root o ho with hp | hp
  · exact Or.inl hp
  · right
    rw [pendingWrappers_eq] at hp ⊢
    rw [he] at hp
    exact hp

/-- A receipt's canonical child is held independently of whether its handler accepts it. -/
private theorem pendingReady_processOne {sp : AC.ACParams}
    (seen : List (Wire sp.n binding))
    (io : VoteAuth sp.n binding) (st : State sp binding) (hs : List (Header Info × Nat))
    (o : Wire sp.n binding)
    (ha : WrappersAccounted (fun c => c ∈ seen.flatMap Obj.parts) st)
    (hr : PendingReady seen (pendingWrappers st)) (ho : o ∈ seen.flatMap Obj.parts) :
    PendingReady seen (pendingWrappers (processOne io hs st o)) := by
  rw [AsChainShape.processOne_eq]
  split
  · rename_i B hB
    have he : o = blockObj sp B := by
      rcases canonEvent_eq_some hB with ⟨C, he, ho⟩ | ⟨v, z, he, _⟩ | ⟨a, he, _⟩
      · cases he; exact ho
      · cases he
      · cases he
    have h := pendingReady_onBlock seen st B ha hr (he ▸ ho)
    unfold relayIf
    dsimp only
    split <;> exact h
  · unfold Node.onMessage Node.acCall witnessedApply
    dsimp only
    exact hr
  · unfold relayIf Node.onAttestation witnessedApply
    simp only [↓reduceIte]
    exact hr
  · exact hr

/-- Receipt handlers retain exact map accounting; relay-buffer updates do not affect it. -/
private theorem wrappersAccounted_processOne {sp : AC.ACParams}
    (prior : Wire sp.n binding → Prop)
    (io : VoteAuth sp.n binding) (st : State sp binding) (hs : List (Header Info × Nat))
    (o : Wire sp.n binding)
    (ha : WrappersAccounted prior st) : WrappersAccounted prior (processOne io hs st o) := by
  rw [AsChainShape.processOne_eq]
  split
  · rename_i B hB
    have h := wrappersAccounted_apply prior st none (Node.onBlock st.self st.node st.now B) ha
    unfold relayIf
    dsimp only
    split <;> exact h
  · rename_i v hv
    have h := wrappersAccounted_apply prior st (some o) (Node.onMessage st.self st.node st.now v) ha
    exact h
  · rename_i a ha'
    have h := wrappersAccounted_apply prior st none (Node.onAttestation st.node a) ha
    unfold relayIf
    simp only [↓reduceIte]
    exact h
  · exact ha

/-- Recursive receipt processing preserves accounting and ordered readiness together.
All children are held by the enclosing engine receipt before any handler is executed. -/
theorem pendingReady_process {sp : AC.ACParams}
    (seen : List (Wire sp.n binding))
    (st : State sp binding) (hs : List (Header Info × Nat)) (o : Wire sp.n binding)
    (ha : WrappersAccounted (fun c => c ∈ seen.flatMap Obj.parts) st)
    (hr : PendingReady seen (pendingWrappers st))
    (ho : ∀ c ∈ o.parts, c ∈ seen.flatMap Obj.parts) :
    WrappersAccounted (fun c => c ∈ seen.flatMap Obj.parts) (process st o hs) ∧
      PendingReady seen (pendingWrappers (process st o hs)) := by
  have hf (io : VoteAuth sp.n binding) (xs : List (Wire sp.n binding)) :
      ∀ st : State sp binding,
      WrappersAccounted (fun c => c ∈ seen.flatMap Obj.parts) st →
      PendingReady seen (pendingWrappers st) →
      (∀ c ∈ xs, c ∈ seen.flatMap Obj.parts) →
      WrappersAccounted (fun c => c ∈ seen.flatMap Obj.parts)
          (xs.foldl (processOne io hs) st) ∧
        PendingReady seen (pendingWrappers (xs.foldl (processOne io hs) st)) := by
    induction xs with
    | nil => intro st ha hr _; exact ⟨ha, hr⟩
    | cons c cs ih =>
      intro st ha hr hh
      exact ih _ (wrappersAccounted_processOne _ io st hs c ha)
        (pendingReady_processOne seen io st hs c ha hr (hh c List.mem_cons_self))
        (fun d hd => hh d (List.mem_cons_of_mem c hd))
  exact hf st.voteIO _ st ha hr fun c hc => ho c (mem_delivered st.voteIO hs hc)

/-- Own recording preserves readiness provided the actual decoded own block is held.
The caller must identify the generated canonical block; arbitrary signed headers do not
justify this premise merely by having been released. -/
private theorem pendingReady_recordOwn {sp : AC.ACParams}
    (seen : List (Wire sp.n binding))
    (st : State sp binding) (o : Wire sp.n binding) (hs : List (Header Info × Nat))
    (ha : WrappersAccounted (fun c => c ∈ seen.flatMap Obj.parts) st)
    (hr : PendingReady seen (pendingWrappers st))
    (hb : ∀ k s hd cs, o = .mk (.signed k (.proposer s)) (.item hd) cs →
      ∀ atts p d, decodeInfo sp.n hd.info = some (atts, p) → rootOf hs hd = some d →
        blockObj sp (blockOf sp d hd k atts p) ∈ seen.flatMap Obj.parts) :
    PendingReady seen (pendingWrappers (recordOwn st o hs)) := by
  rw [AsChainShape.recordOwn_eq]
  split
  · exact hr
  · rename_i original k s hd cs
    split
    · rename_i atts p d hdec hroot
      exact pendingReady_onBlock seen st _ ha hr (hb k s hd cs rfl atts p d hdec hroot)
    · exact hr
  · exact hr

/-- A generated proposal's decoded block has exactly the signed object just released.
This is an encoding identity, independent of payload validity and the release digest. -/
private theorem proposal_blockObj {sp : AC.ACParams}
    (st : State sp binding) (s : Slot)
    (par : ParentRef) (info : Info) (cs : List (Wire sp.n binding))
    (hp : (propose st s).2 = some (par, info, cs))
    (k : Fin sp.n) (x d : Nat) (atts : List (FG.Att sp.n)) (p : AC.Payload sp.n)
    (hd : decodeInfo sp.n info = some (atts, p)) :
    blockObj sp (blockOf sp d ⟨par, s, x, info⟩ k atts p) =
      .mk (.signed k (.proposer s)) (.item ⟨par, s, x, info⟩) cs := by
  rw [propose_eq] at hp
  dsimp only at hp
  split at hp
  · cases hp
  · cases hp
    rw [decodeInfo_encodeInfo] at hd
    cases hd
    simp only [blockObj_eq, blockOf_eq, headerOf_eq, parentRoot_parentRef]

/-- The engine's proposal candidate supplies the canonical-child premise used by own
recording. It is identified from the actual duty, not inferred from an arbitrary header. -/
private theorem signedCandidate_propose_canonical {V : Type} [Fintype V] {E : Env V} (S : Setup)
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (v : V) (nd : Model.Node (protoOf (compiled (goldilocks S)) E)) (s : Slot) (hs : 0 < s)
    (o : (protoOf (compiled (goldilocks S)) E).Object)
    (ho : o ∈ rho.signedCandidate v (.propose s hs)
      ((protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)).2) :
    ∀ k s' hd cs, o = .mk (.signed k (.proposer s')) (.item hd) cs →
      ∀ atts p d, decodeInfo (Fintype.card V) hd.info = some (atts, p) →
        blockObj (S.params (pubOf E) hn)
          (blockOf (S.params (pubOf E) hn) d hd k atts p) = o := by
  obtain ⟨m, cs, hm, _, _, rfl⟩ := rho.mem_signedCandidate.mp ho
  rw [act_propose_snd S hn] at hm
  obtain ⟨q, hq, he⟩ := Option.mem_map.mp (Option.mem_toList.mp hm)
  cases he
  intro k s' hd cs' he atts p d hdec
  injection he with hauth hmsg hcs
  injection hauth with hk _
  injection hmsg with hhd
  subst hk hhd hcs
  rw [propose_candidateRole_item S (E := E) s hs]
  exact proposal_blockObj (shapeOf S hn nd) s q.1 q.2.1 q.2.2 hq
    (rho.ownKey v) (encodeTxs nd.st.2) d atts p hdec

/-- Own recording preserves durable map provenance, including a new accepted block. -/
private theorem wrappersAccounted_recordOwn {sp : AC.ACParams}
    (prior : Wire sp.n binding → Prop)
    (st : State sp binding) (o : Wire sp.n binding) (hs : List (Header Info × Nat))
    (ha : WrappersAccounted prior st) : WrappersAccounted prior (recordOwn st o hs) := by
  rw [AsChainShape.recordOwn_eq]
  split
  · exact ha
  · split
    · exact wrappersAccounted_apply prior st _ _ ha
    · exact ha
  · exact ha

/-- A successful canonical own release supplies its child holding at the actual updated
seen prefix; map accounting and ordered readiness survive its `recordOwn` call together. -/
private theorem pendingReady_own_release {sp : AC.ACParams}
    (seen : List (Wire sp.n binding)) (st : State sp binding) (o : Wire sp.n binding)
    (hs : List (Header Info × Nat))
    (ha : WrappersAccounted (fun c => c ∈ seen.flatMap Obj.parts) st)
    (hr : PendingReady seen (pendingWrappers st))
    (hc : ∀ k s hd cs, o = .mk (.signed k (.proposer s)) (.item hd) cs →
      ∀ atts p d, decodeInfo sp.n hd.info = some (atts, p) →
        blockObj sp (blockOf sp d hd k atts p) = o) :
    WrappersAccounted (fun c => c ∈ (seen ++ [o]).flatMap Obj.parts) (recordOwn st o hs) ∧
      PendingReady (seen ++ [o]) (pendingWrappers (recordOwn st o hs)) := by
  have hmono : ∀ c ∈ seen.flatMap Obj.parts, c ∈ (seen ++ [o]).flatMap Obj.parts := by
    intro c hc
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
    exact List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hc⟩
  have ha' : WrappersAccounted (fun c => c ∈ (seen ++ [o]).flatMap Obj.parts) st := by
    rw [wrappersAccounted_iff] at ha ⊢
    intro root c hw
    exact (ha root c hw).imp (hmono c) id
  refine ⟨wrappersAccounted_recordOwn _ st o hs ha', ?_⟩
  apply pendingReady_recordOwn (seen ++ [o]) st o hs ha' (pendingReady_mono hmono hr)
  intro k s hd cs he atts p d hdec _
  rw [hc k s hd cs he atts p d hdec]
  exact List.mem_flatMap.mpr ⟨o, List.mem_append_right _ (List.mem_singleton_self o),
    Obj.Contains.refl o⟩

/-- Release induction uses actual successful prefixes. Rejected candidates leave both
invariants unchanged; each successful canonical candidate extends seen before recording. -/
theorem releaseAll_pendingReady {V : Type} [Fintype V] {E : Env V} (S : Setup)
    (hn : 1 ≤ Fintype.card V) (hash : Header Info → Nat) (origin : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (goldilocks S)) E))
    (cs : List (protoOf (compiled (goldilocks S)) E).Object)
    (ha : WrappersAccounted (sp := S.params (pubOf E) hn)
      (fun c => c ∈ nd.seen.flatMap Obj.parts) (shapeOf S hn nd))
    (hr : PendingReady nd.seen (pendingWrappers (shapeOf S hn nd)))
    (hc : ∀ o ∈ cs, ∀ k s hd children,
      o = .mk (.signed k (.proposer s)) (.item hd) children →
      ∀ atts p d, decodeInfo (Fintype.card V) hd.info = some (atts, p) →
        blockObj (S.params (pubOf E) hn)
          (blockOf (S.params (pubOf E) hn) d hd k atts p) = o) :
    let result := (Model.releaseAll (protoOf (compiled (goldilocks S)) E) hash origin nd cs).1
    WrappersAccounted (sp := S.params (pubOf E) hn)
      (fun c => c ∈ result.seen.flatMap Obj.parts) (shapeOf S hn result) ∧
      PendingReady result.seen (pendingWrappers (shapeOf S hn result)) := by
  induction cs generalizing nd with
  | nil => exact ⟨ha, hr⟩
  | cons o cs ih =>
    simp only [Model.releaseAll]
    split
    · have hh := pendingReady_own_release (sp := S.params (pubOf E) hn)
        (nd.seen : List (Wire (Fintype.card V) S.vote)) (shapeOf S hn nd) o
        (Model.digests (P := protoOf (compiled (goldilocks S)) E) hash o)
        ha hr (hc o List.mem_cons_self)
      exact ih _ hh.1 hh.2 (fun c h => hc c (List.mem_cons_of_mem o h))
    · exact ih nd ha hr (fun c h => hc c (List.mem_cons_of_mem o h))

/-- Actual proposal duties preserve both invariants from their input state,
without an extra canonical-child assumption on their caller. -/
theorem dutyStep_propose_pendingReady {V : Type} [Fintype V] {E : Env V} (S : Setup)
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (v : V) (nd : Model.Node (protoOf (compiled (goldilocks S)) E)) (s : Slot) (hs : 0 < s)
    (ha : WrappersAccounted (sp := S.params (pubOf E) hn)
      (fun c => c ∈ nd.seen.flatMap Obj.parts) (shapeOf S hn nd))
    (hr : PendingReady nd.seen (pendingWrappers (shapeOf S hn nd))) :
    let result := (rho.dutyStep v nd (.propose s hs)).1
    WrappersAccounted (sp := S.params (pubOf E) hn)
      (fun c => c ∈ result.seen.flatMap Obj.parts) (shapeOf S hn result) ∧
      PendingReady result.seen (pendingWrappers (shapeOf S hn result)) := by
  unfold Model.Run.dutyStep
  split
  swap
  · exact ⟨ha, hr⟩
  apply releaseAll_pendingReady S hn rho.hash (rho.ownKey v)
  · change WrappersAccounted _ (((protoOf (compiled (goldilocks S)) E).act nd.st
      (.propose s hs)).1.1 hn)
    rw [shapeOf_act_propose S hn]
    rw [propose_eq]
    dsimp only
    split <;> exact ha
  · change PendingReady _ (pendingWrappers (((protoOf (compiled (goldilocks S)) E).act nd.st
      (.propose s hs)).1.1 hn))
    rw [shapeOf_act_propose S hn]
    rw [propose_eq]
    dsimp only
    split <;> exact hr
  · exact fun o ho => signedCandidate_propose_canonical S rho hn v nd s hs o ho

/-- Every fresh pending wrapper in a handler result has a successful block-acceptance cut
in that very result, with the handler's clock. Fold induction preserves the original
clock and retains list membership, including multiple accepts within one event. -/
theorem apply_forward_origin {sp : AC.ACParams}
    (st : State sp binding)
    (origin : Option (Wire sp.n binding))
    (r : NodeState (goldilocksNode sp) × List (Cut (goldilocksNode sp)))
    (q : Time × List (Wire sp.n binding)) (hq : q ∈ (apply st origin r).forwards) :
    q ∈ st.forwards ∨ ∃ B, ∃ p : Option (Wire sp.n binding), .fg (.block B true) ∈ r.2 ∧
      q = (st.now, p.toList ++ [blockObj sp B]) := by
  have hfold : ∀ (cs : List (Cut (goldilocksNode sp))) (s : State sp binding),
      q ∈ (cs.foldl (fun s c => match c with
        | .fg (.block B true) => queueAccepted s B | _ => s) s).forwards →
      q ∈ s.forwards ∨ ∃ B, ∃ p : Option (Wire sp.n binding), .fg (.block B true) ∈ cs ∧
        q = (s.now, p.toList ++ [blockObj sp B]) := by
    intro cs
    induction cs with
    | nil => intro s h; exact Or.inl h
    | cons c cs ih =>
      intro s h
      simp only [List.foldl_cons] at h
      cases c with
      | ac _ =>
        rcases ih s h with h | ⟨B, p, hm, he⟩
        · exact Or.inl h
        · exact Or.inr ⟨B, p, List.mem_cons_of_mem _ hm, he⟩
      | fg c =>
        cases c with
        | attest src signed =>
          rcases ih s h with h | ⟨B, p, hm, he⟩
          · exact Or.inl h
          · exact Or.inr ⟨B, p, List.mem_cons_of_mem _ hm, he⟩
        | attestation a =>
          rcases ih s h with h | ⟨B, p, hm, he⟩
          · exact Or.inl h
          · exact Or.inr ⟨B, p, List.mem_cons_of_mem _ hm, he⟩
        | block B accepted =>
          cases accepted with
          | false =>
            rcases ih s h with h | ⟨B, p, hm, he⟩
            · exact Or.inl h
            · exact Or.inr ⟨B, p, List.mem_cons_of_mem _ hm, he⟩
          | true =>
            rcases ih (queueAccepted s B) h with h | ⟨B', p, hm, he⟩
            · rcases queueAccepted_forward_origin s B q h with h | ⟨root, p, _, _, he⟩
              · exact Or.inl h
              · exact Or.inr ⟨B, p, List.mem_cons_self, he⟩
            · exact Or.inr ⟨B', p, List.mem_cons_of_mem _ hm,
                by simpa only [queueAccepted_now] using he⟩
  exact hfold r.2 st hq

/-- Every fresh pending wrapper in a handler result comes from a block cut of that very result
that newly admits its block to `K`, with the handler's clock. Fold induction preserves the
original clock and retains list membership, including several admissions within one event. -/
theorem witnessedApply_forward_origin {sp : AC.ACParams}
    (st : State sp binding)
    (origin : Option (Wire sp.n binding))
    (r : NodeState (goldilocksNode sp) × List (Cut (goldilocksNode sp)))
    (q : Time × List (Wire sp.n binding)) (hq : q ∈ (witnessedApply st origin r).forwards) :
    q ∈ st.forwards ∨ ∃ B acc, ∃ (p : Option (Wire sp.n binding)) (ws : List _),
      .fg (.block B acc) ∈ r.2 ∧
      (st.node.fg.kept B.root).isNone ∧ (r.1.fg.kept B.root).isSome ∧
      q = (st.now, p.toList ++ ws ++ [blockObj sp B]) := by
  have hfold : ∀ (cs : List (Cut (goldilocksNode sp))) (s : State sp binding),
      q ∈ (cs.foldl (fun s c => match c with
        | .fg (.block B _) =>
            if (st.node.fg.kept B.root).isNone ∧ (r.1.fg.kept B.root).isSome then
              witnessedQueueAccepted s B
            else s
        | _ => s) s).forwards →
      q ∈ s.forwards ∨ ∃ B acc, ∃ (p : Option (Wire sp.n binding)) (ws : List _),
        .fg (.block B acc) ∈ cs ∧
        (st.node.fg.kept B.root).isNone ∧ (r.1.fg.kept B.root).isSome ∧
        q = (s.now, p.toList ++ ws ++ [blockObj sp B]) := by
    intro cs
    induction cs with
    | nil => intro s h; exact Or.inl h
    | cons c cs ih =>
      intro s h
      simp only [List.foldl_cons] at h
      have keep (s' : State sp binding) (hs' : s'.now = s.now)
          (h' : q ∈ s'.forwards ∨ ∃ B acc, ∃ (p : Option (Wire sp.n binding)) (ws : List _),
            .fg (.block B acc) ∈ cs ∧ (st.node.fg.kept B.root).isNone ∧
            (r.1.fg.kept B.root).isSome ∧ q = (s'.now, p.toList ++ ws ++ [blockObj sp B]))
          (hold : q ∈ s'.forwards → q ∈ s.forwards ∨ ∃ B acc,
            ∃ (p : Option (Wire sp.n binding)) (ws : List _),
            .fg (.block B acc) ∈ c :: cs ∧ (st.node.fg.kept B.root).isNone ∧
            (r.1.fg.kept B.root).isSome ∧ q = (s.now, p.toList ++ ws ++ [blockObj sp B])) :
          q ∈ s.forwards ∨ ∃ B acc, ∃ (p : Option (Wire sp.n binding)) (ws : List _),
            .fg (.block B acc) ∈ c :: cs ∧ (st.node.fg.kept B.root).isNone ∧
            (r.1.fg.kept B.root).isSome ∧ q = (s.now, p.toList ++ ws ++ [blockObj sp B]) := by
        rcases h' with h' | ⟨B, acc, p, ws, hm, h0, h1, he⟩
        · exact hold h'
        · exact Or.inr ⟨B, acc, p, ws, List.mem_cons_of_mem _ hm, h0, h1, hs' ▸ he⟩
      cases c with
      | ac _ => exact keep s rfl (ih s h) Or.inl
      | fg c =>
        cases c with
        | attest src signed => exact keep s rfl (ih s h) Or.inl
        | attestation a => exact keep s rfl (ih s h) Or.inl
        | block B accepted =>
          by_cases hc : (st.node.fg.kept B.root).isNone ∧ (r.1.fg.kept B.root).isSome
          · simp only [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
            refine keep (witnessedQueueAccepted s B) (witnessedQueueAccepted_now s B) (ih _ h)
                fun h => ?_
            rcases witnessedQueueAccepted_forward_origin s B q h with h | ⟨root, p, _, _, he⟩
            · exact Or.inl h
            · exact Or.inr ⟨B, accepted, p, _, List.mem_cons_self, hc.1, hc.2, he⟩
          · simp only [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
            exact keep s rfl (ih s h) Or.inl
  exact hfold r.2 st hq

/-- The durable wrapper-map invariant required at a block call: each kept non-genesis
root has an own wrapper. This local invariant is to be proved along execution, never
added to the generic `ShapeObligations` or network premises. -/
def WrappersCover {sp : AC.ACParams}
    (st : State sp binding) : Prop :=
  ∀ root, root ≠ sp.genesisRoot → (st.node.fg.kept root).isSome →
    (st.wrappers root).isSome

/-- Coverage depends only on kept roots and the durable wrapper map. -/
theorem wrappersCover_iff {sp : AC.ACParams}
    (st : State sp binding) :
    WrappersCover st ↔ ∀ root, root ≠ sp.genesisRoot →
      (st.node.fg.kept root).isSome → (st.wrappers root).isSome := by rfl

/-- A covered kept parent has a wrapper lookup. -/
private theorem parent_lookup {sp : AC.ACParams} (st : State sp binding)
    (hcover : WrappersCover st) {root : Nat} (hk : (st.node.fg.kept root).isSome) :
    ∃ p : Option (Wire sp.n binding),
      (if root = sp.genesisRoot then some none else (st.wrappers root).map some) = some p := by
  by_cases hg : root = sp.genesisRoot
  · exact ⟨none, ite_eq_left hg⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hcover root hg hk)
    exact ⟨some p, by simp only [hg, ↓reduceIte, hp, Option.map_some]⟩

/-- Retain the exact parent lookup together with the appended queue and updated map, for a
block call that newly admits its block to `K`. The parent is kept, so the covering map has its
wrapper (genesis needs none). This lets a provenance invariant follow the selected parent. -/
theorem onBlock_queues_acceptance_parent {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp)
    (hcover : WrappersCover st)
    (hf : (st.node.fg.kept B.root).isNone ∧
      ((Node.onBlock st.self st.node st.now B).1.fg.kept B.root).isSome) :
    ∃ root p, B.parent = some root ∧
      (if root = sp.genesisRoot then some none else (st.wrappers root).map some) = some p ∧
      (witnessedApply st none (Node.onBlock st.self st.node st.now B)).wrappers =
        Function.update st.wrappers B.root (some (witnessedForwardObj sp st.self st.now p
          ((witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers) B)) ∧
      (witnessedApply st none (Node.onBlock st.self st.node st.now B)).forwards =
        st.forwards ++ [(st.now, p.toList ++
          (witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers ++
            [blockObj sp B])] := by
  obtain ⟨-, -, root, hr, hk⟩ := (node_onBlock_fresh_iff st.self st.node st.now B).1 hf
  obtain ⟨p, hp⟩ := parent_lookup st hcover hk
  have hq := witnessedQueueAccepted_of_parent st B root p hr hp
  have hpub := (witnessedApply_onBlock_publications st B).1 hf
  exact ⟨root, p, hr, hp, hpub.1.trans hq.1, hpub.2.trans hq.2⟩

/-- A block call that newly admits its block to `K` appends exactly one wrapper. -/
theorem onBlock_queues_acceptance {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp)
    (hcover : WrappersCover st)
    (hf : (st.node.fg.kept B.root).isNone ∧
      ((Node.onBlock st.self st.node st.now B).1.fg.kept B.root).isSome) :
    ∃ (p : Option (Wire sp.n binding)) (ws : List (Wire sp.n binding)),
      (witnessedApply st none (Node.onBlock st.self st.node st.now B)).forwards =
        st.forwards ++ [(st.now, p.toList ++ ws ++ [blockObj sp B])] := by
  obtain ⟨root, p, hr, hp, hw, h⟩ := onBlock_queues_acceptance_parent st B hcover hf
  exact ⟨p, _, h⟩

/-- **The gate of a fresh admission.** A block call that newly admits its block to `K` finds
every block its gate names (against the kept parent's state) in `K` before the call. -/
theorem node_onBlock_fresh_gate {sp : AC.ACParams} (self : Fin sp.n)
    (nd : NodeState (goldilocksNode sp)) (t : Time) (B : Blk sp)
    (hr : nd.fg.Reachable (goldilocksNode sp).genesisPayload)
    (hf : (nd.fg.kept B.root).isNone ∧ ((Node.onBlock self nd t B).1.fg.kept B.root).isSome)
    {pr : Nat} (hp : B.parent = some pr) :
    ∀ w ∈ Store.gated (nd.fg.keptσ pr) B.fgView, (nd.fg.kept w).isSome := by
  obtain ⟨h0, h1⟩ := hf
  rw [Option.isNone_iff_eq_none] at h0
  unfold Node.onBlock at h1
  split at h1
  · simp only [h0, Option.isSome_none, Bool.false_eq_true] at h1
  · split at h1
    · cases hk : nd.fg.keep B with
      | none =>
        simp only [hk, Option.getD_none, h0, Option.isSome_none, Bool.false_eq_true] at h1
      | some st' =>
        obtain ⟨pr', -, hp', -, -, hgate, -, -⟩ := Store.keep_eq_some hk
        obtain rfl : pr' = pr := Option.some.inj (hp'.symm.trans hp)
        exact hgate
    · rename_i fg' hfg
      obtain ⟨-, -, hgate⟩ := Store.onBlock_kept_guards hfg hp
      obtain ⟨pr', -, hp', -, hheld, -⟩ := Store.onBlock_eq_some hfg
      rw [Option.some.inj (hp'.symm.trans hp)] at hheld
      obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hheld
      rw [← hr.keptσ_eq (r := pr) hQ] at hgate
      exact hgate

/-- `mapM` of a partial lookup succeeds, with the `filterMap` of the lookup, once every element
has a value. -/
private theorem mapM_eq_some_filterMap {α β : Type} (f : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, (f a).isSome) → l.mapM f = some (l.filterMap f)
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    have ih := mapM_eq_some_filterMap f l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    simp [List.mapM_cons, hb, ih]

/-- **The collected witness wrappers are complete at an admission.** At a block call that newly
admits its block to `K`, every witness root of the block has a stored wrapper: the gate keeps every
witness root in `K` before the admission and the covering wrapper map has a wrapper for every kept
non-genesis root. So `witnessedQueueAccepted`'s `filterMap` of the witness roots' wrappers drops
nothing: it
is the `mapM` lookup that refuses on a missing wrapper, and that lookup succeeds. -/
theorem witnessWrappers_mapM {sp : AC.ACParams} (st : State sp binding) (B : Blk sp)
    (hcover : WrappersCover st)
    (hr : st.node.fg.Reachable (goldilocksNode sp).genesisPayload)
    (hf : (st.node.fg.kept B.root).isNone ∧
      ((Node.onBlock st.self st.node st.now B).1.fg.kept B.root).isSome)
    {root : Nat} (hp : B.parent = some root) :
    (witnessRoots sp (st.node.fg.keptσ root) B).mapM st.wrappers =
      some ((witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers) := by
  apply mapM_eq_some_filterMap
  intro w hw
  simp only [witnessRoots, List.mem_filter, List.mem_eraseDups, decide_eq_true_eq] at hw
  exact hcover w hw.2 (node_onBlock_fresh_gate st.self st.node st.now B hr hf hp w hw.1)

/-- The forwarding queue after a block call: the old queue, plus, when the call newly admits its
block to `K`, the entry `witnessedQueueAccepted` builds from the pre-call state, with the parent's
lookup
and the witness roots' stored wrappers. -/
theorem witnessedApply_onBlock_forward_entry {sp : AC.ACParams} (st : State sp binding) (B : Blk sp)
    (q : Time × List (Wire sp.n binding))
    (hq : q ∈ (witnessedApply st none (Node.onBlock st.self st.node st.now B)).forwards) :
    q ∈ st.forwards ∨ ((st.node.fg.kept B.root).isNone ∧
      ((Node.onBlock st.self st.node st.now B).1.fg.kept B.root).isSome) ∧
      ∃ root p, B.parent = some root ∧
        (if root = sp.genesisRoot then some none else (st.wrappers root).map some) = some p ∧
        q = (st.now, p.toList ++
          (witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers ++
            [blockObj sp B]) := by
  by_cases hf : (st.node.fg.kept B.root).isNone ∧
      ((Node.onBlock st.self st.node st.now B).1.fg.kept B.root).isSome
  · rw [((witnessedApply_onBlock_publications st B).1 hf).2] at hq
    rcases witnessedQueueAccepted_forward_origin st B q hq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hf, h⟩
  · rw [((witnessedApply_onBlock_publications st B).2 hf).2] at hq
    exact Or.inl hq

/-- A block call grows `K` and the wrapper map at the same root; all other roots keep their
existing wrappers, and a call that admits nothing leaves both maps unchanged. -/
private theorem wrappersCover_onBlock {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp)
    (hcover : WrappersCover st) :
    WrappersCover (witnessedApply st none (Node.onBlock st.self st.node st.now B)) := by
  intro r hrg hk
  change ((Node.onBlock st.self st.node st.now B).1.fg.kept r).isSome at hk
  by_cases hf : (st.node.fg.kept B.root).isNone ∧
      ((Node.onBlock st.self st.node st.now B).1.fg.kept B.root).isSome
  · obtain ⟨root, p, -, -, hw, -⟩ := onBlock_queues_acceptance_parent st B hcover hf
    obtain ⟨-, he, -⟩ := (node_onBlock_fresh_iff st.self st.node st.now B).1 hf
    rw [hw]
    rw [he] at hk
    by_cases hr : r = B.root
    · subst r; simp
    · rw [Function.update_of_ne hr] at hk ⊢
      exact hcover r hrg hk
  · rw [((witnessedApply_onBlock_publications st B).2 hf).1]
    rcases node_onBlock_kept st.self st.node st.now B with he | ⟨h0, he, -⟩
    · rw [he] at hk; exact hcover r hrg hk
    · exact absurd ⟨by rw [h0]; rfl, by rw [he, Function.update_self]; rfl⟩ hf

private theorem wrappersCover_recordOwn {sp : AC.ACParams}
    (st : State sp binding) o hs
    (h : WrappersCover st) : WrappersCover (recordOwn st o hs) := by
  rw [AsChainShape.recordOwn_eq]
  split
  · exact h
  · split
    · exact wrappersCover_onBlock _ _ h
    · exact h
  · exact h

/-- Each receipt call preserves coverage of held non-genesis roots by own wrappers. -/
theorem wrappersCover_processOne {sp : AC.ACParams}
    (io : VoteAuth sp.n binding)
    (st : State sp binding) o hs
    (h : WrappersCover st) : WrappersCover (processOne io hs st o) := by
  rw [AsChainShape.processOne_eq]
  split
  · unfold relayIf
    dsimp only
    split <;> exact wrappersCover_onBlock _ _ h
  · exact h
  · rename_i a _
    obtain ⟨atts, he⟩ := Store.onAttestation_eq st.node.fg a
    simpa only [WrappersCover, ne_eq, relayIf, ↓reduceIte, witnessedApply, Node.onAttestation, he,
      List.foldl_cons, List.foldl_nil, not_and_self, decide_false, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.dedup_nil, List.filter_nil, List.map_nil] using h
  · exact h

private theorem wrappersCover_fgUpdate {sp : AC.ACParams}
    {release : Fin sp.n → Time → Bool}
    (st : State sp binding) (h : WrappersCover st) : WrappersCover (fgUpdate st release) := by
  rw [fgUpdate_eq st release]
  dsimp only
  split
  · exact h
  · split
    · exact h
    · rename_i a record _
      obtain ⟨atts, he⟩ := Store.onAttestation_eq st.node.fg a
      split <;> simpa only [WrappersCover, ne_eq, Node.onAttestation, Node.acToFG, he] using h

private theorem wrappersCover_poll {sp : AC.ACParams}
    {release : Fin sp.n → Time → Bool}
    (st : State sp binding) t (h : WrappersCover st) :
    WrappersCover (pollBatch st t release).1 := by
  refine pollBatch_pres (fun st h => ?_)
    (fun x h => by obtain ⟨atts, he⟩ := heldDrain_eq x; rw [he]; exact h) h
  unfold poll
  split <;> dsimp only <;> split
  all_goals first | exact h | exact wrappersCover_fgUpdate st h

private theorem wrappersCover_propose {sp : AC.ACParams}
    (st : State sp binding) s
    (h : WrappersCover st) : WrappersCover (propose st s).1 := by
  rw [propose_eq]
  dsimp only
  split <;> exact h

private theorem wrappersCover_nodeTick {sp : AC.ACParams}
    {sign : Fin sp.n → Time → Bool}
      (st : State sp binding)
    (h : WrappersCover st) : WrappersCover (nodeTick st sign) := by
  rw [nodeTick_eq (sign := _)]
  split <;> exact h

/-- Every actual duty prefix preserves coverage, including an own block's recording. -/
theorem runDuties_wrappersCover {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (v : V) (nd : Model.Node (protoOf (compiled (goldilocks S)) E))
    (ds : List (protoOf (compiled (goldilocks S)) E).Duty)
    (h : WrappersCover (shapeOf S hn nd)) :
    WrappersCover (shapeOf S hn (rho.runDuties v nd ds).1) := by
  exact runDuties_pres S rho hn WrappersCover wrappersCover_recordOwn wrappersCover_propose
    wrappersCover_nodeTick wrappersCover_poll v nd ds h

/-- The actual runtime's durable map covers every held non-genesis root at every event
boundary. Initially only genesis is held. Block acceptance updates both maps together;
all other handlers preserve them, including restart. No execution-validity assumption is
needed for this structural invariant. -/
theorem stateAt_wrappersCover {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (v : V) : ∀ i, WrappersCover (stateAt S rho hn v i)
  | 0 => by
    rw [stateAt_zero]
    intro root hg hh
    change (if root = S.genesisRoot then some _ else none).isSome at hh
    simp only [show root ≠ S.genesisRoot from hg, ↓reduceIte, Option.isSome_none] at hh
    contradiction
  | i + 1 => by
    have ih := stateAt_wrappersCover S rho hn v i
    cases he : rho.events[i]? with
    | none => rw [stateAt_succ_none S rho hn v he]; exact ih
    | some ev =>
      by_cases hnode : ev.node = v
      · cases ev with
        | tick w t =>
          simp only [Model.Event.node] at hnode
          subst w
          rw [stateAt_tick S rho hn v he]
          rw [stateAt_eq] at ih
          exact tick_pres S rho hn WrappersCover wrappersCover_recordOwn
            wrappersCover_propose wrappersCover_nodeTick wrappersCover_poll v _ t ih
        | deliver w o t =>
          simp only [Model.Event.node] at hnode
          subst w
          rw [stateAt_deliver S rho hn v he]
          rw [stateAt_eq] at ih
          apply deliver_pres S rho hn WrappersCover wrappersCover_poll
            (fun st m cs hs h => wrappersCover_recordOwn st _ hs h)
          have hf : ∀ io (xs : List (Wire (Fintype.card V) S.vote))
              (st : State (S.params (pubOf E) hn) S.vote),
              WrappersCover st →
                WrappersCover (xs.foldl (processOne io (digests rho.hash o)) st) := by
            intro io xs
            induction xs with
            | nil => exact fun _ h => h
            | cons x xs hx => exact fun st h => hx _ (wrappersCover_processOne io st x _ h)
          exact hf _ _ _ ih
        | restart w t =>
          simp only [Model.Event.node] at hnode
          subst w
          rw [stateAt_restart S rho hn v he]
          exact ih
      · rw [state_of_other S rho hn v i ev he hnode]
        exact ih

end Consensus.Goldilocks.Simulation
