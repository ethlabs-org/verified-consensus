module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.WitnessedWrappersDecoded
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ForwardingInvariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts

public section

/-! # Forwarding decoder correspondence: state invariants

The kept-block correspondence of decoded durable wrappers (`WrappersKept`: a decoded
wrapper names the block of the dependency store `K` at its key) and its preservation,
together with `WrappersDecoded`, by every engine state transition. Their consequences along a run
(every engine state of a node satisfies both, and every admission to `K`, in particular every
acceptance, has a decoded forwarding publication) are in `Obligations/ForwardingChain`, with
the fault-model facts as premises.
-/

namespace Consensus.Goldilocks.Obligations
open AsChainShape Simulation

open Shape Blocks
open Consensus.Model

variable {binding : VoteBinding}

/-- Every successfully decoded durable wrapper names the block actually kept (in `K`) at its map
key. Existence of a decoding is supplied separately by `WrappersDecoded`. -/
structure WrappersKept {sp : AC.ACParams}
    (tables : Wire sp.n binding → List (Header Info × Nat)) (st : State sp binding) : Prop where
  kept : ∀ root o t p B, st.wrappers root = some o →
    witnessedDecodeForward sp (tables o) o = some (st.self, t, p, B) →
      st.node.fg.kept root = some B

/-- Empty wrapper maps have no correspondence obligations. -/
theorem wrappersKept_empty {sp : AC.ACParams}
    (tables : Wire sp.n binding → List (Header Info × Nat)) (st : State sp binding)
    (hm : ∀ root, st.wrappers root = none) : WrappersKept tables st := by
  constructor
  intro root o t p B ho _
  rw [hm root] at ho
  cases ho

/-- State transitions which leave both maps unchanged preserve their correspondence. -/
theorem WrappersKept.preserve {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} {st st' : State sp binding}
    (h : WrappersKept tables st) (hs : st'.self = st.self)
    (hw : st'.wrappers = st.wrappers) (hb : st'.node.fg.kept = st.node.fg.kept) :
    WrappersKept tables st' := by
  constructor
  intro root o t p B ho hd
  rw [hw] at ho
  rw [hs] at hd
  rw [hb]
  exact h.kept root o t p B ho hd

/-- Synchronized insertion of a block admitted to `K` and its decoded wrapper preserves
correspondence, including all other roots. No hash-injectivity assumption is needed. -/
theorem WrappersKept.insert {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} {st st' : State sp binding}
    (h : WrappersKept tables st) (B : Blk sp) (o : Wire sp.n binding) (t : Time)
    (p : Option (Wire sp.n binding)) (hs : st'.self = st.self)
    (hw : st'.wrappers = Function.update st.wrappers B.root (some o))
    (hb : st'.node.fg.kept = Function.update st.node.fg.kept B.root (some B))
    (hd : witnessedDecodeForward sp (tables o) o = some (st.self, t, p, B)) :
    WrappersKept tables st' := by
  constructor
  intro root q u parent A hq hdec
  rw [hw] at hq
  rw [hs] at hdec
  rw [hb]
  by_cases hr : root = B.root
  · subst root
    simp only [Function.update_self, Option.some.injEq] at hq
    subst q
    have he := Option.some.inj (hd.symm.trans hdec)
    have hBA : B = A := congrArg (fun z => z.2.2.2) he
    simp only [Function.update_self, hBA]
  · rw [Function.update_of_ne hr] at hq ⊢
    exact h.kept root q u parent A hq hdec

/-- The selected decoded parent is strictly earlier in slot than a child admitted to `K`.
The actual kept-block correspondence, not equality of roots alone, supplies this fact: the
parent's kept state has the parent's slot, and the child's transition from it needs a later
slot. -/
private theorem WrappersKept.parent_slot_lt {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} {st : State sp binding}
    (h : WrappersKept tables st)
    (hreach : st.node.fg.Reachable (goldilocksNode sp).genesisPayload)
    (B : Blk sp) (root : Nat) {σ' : FG.ChainState sp.n}
    (hσ : sp.toParams.fg.stateTransition (st.node.fg.keptσ root) B.fgView = some σ')
    (parent : Wire sp.n binding) (pt : Time) (pp : Option (Wire sp.n binding)) (A : Blk sp)
    (hp : st.wrappers root = some parent)
    (hd : witnessedDecodeForward sp (tables parent) parent = some (st.self, pt, pp, A)) :
    A.slot < B.slot := by
  have hk := h.kept root parent pt pp A hp hd
  have hroot := hreach.kept_root hk
  have hA : A ∈ st.node.fg.keptSet := by
    change st.node.fg.kept A.root = some A
    rwa [hroot]
  have hAs : (st.node.fg.keptσ A.root).s = A.slot := by
    rcases hreach.kept_step hA with rfl | ⟨Z, -, -, ht⟩
    · have hg := (Store.accepted_tree sp.toParams _ _ _ hreach).2.2.1
      rw [hreach.keptσ_eq (r := (sp.toParams.genesisBlock _).root) hg,
        show (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload).root =
          sp.toParams.genesisRoot from rfl, hreach.σ_genesis]
      rfl
    · exact (sp.toParams.fg.stateTransition_L_s ht).2.1
  rw [← hroot] at hσ
  have := (sp.toParams.fg.stateTransition_L_s hσ).2.2
  have hv : (Block.fgView B).slot = B.slot := rfl
  omega

/-- The block call of `B` at `st` newly admits `B` to `K`. -/
abbrev NewlyKept {sp : AC.ACParams} (st : State sp binding) (B : Blk sp) : Prop :=
  (st.node.fg.kept B.root).isNone ∧
    ((Node.onBlock st.self st.node st.now B).1.fg.kept B.root).isSome

/-- The handler that admits a block to `K` updates kept blocks and durable wrappers together.
The selected wrapper's decoding is supplied by the decoder preservation proof. -/
theorem WrappersKept.admit {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} {st : State sp binding}
    (h : WrappersKept tables st) (B : Blk sp) (root : Nat) (p : Option (Wire sp.n binding))
    (hr : B.parent = some root)
    (hp : (if root = sp.genesisRoot then some none else
      (st.wrappers root).map some) = some p)
    (hf : NewlyKept st B) {u : Time} {q : Option (Wire sp.n binding)}
    (hd : witnessedDecodeForward sp
      (tables (witnessedForwardObj sp st.self st.now p
        ((witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers) B))
      (witnessedForwardObj sp st.self st.now p
        ((witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers) B) =
        some (st.self, u, q, B)) :
    WrappersKept tables (witnessedApply st none (Node.onBlock st.self st.node st.now B)) := by
  obtain ⟨-, hk, -⟩ := (node_onBlock_fresh_iff st.self st.node st.now B).1 hf
  apply h.insert B _ u q
  · exact witnessedApply_self _ _ _
  · exact ((witnessedApply_onBlock_publications st B).1 hf).1.trans
      (witnessedQueueAccepted_of_parent st B root p hr hp).1
  · exact hk
  · exact hd

/-- A child admitted to `K` cannot be stamped before its slot starts. -/
theorem admitted_slotTime_le {sp : AC.ACParams}
    (st : State sp binding) (B : Blk sp) (ht : 0 ≤ st.now)
    (hreach : st.node.fg.Reachable (goldilocksNode sp).genesisPayload) (hf : NewlyKept st B) :
    sp.toParams.slotTime B.slot ≤ st.now := by
  have hs := (node_onBlock_fresh_facts st.self st.node st.now B hreach hf).1
  exact (sp.toParams.slotTime_strictMono.monotone hs).trans
    (Nat.findGreatest_spec (P := fun s => sp.toParams.slotTime s ≤ st.now)
      (Nat.zero_le _) (by rw [sp.toParams.slotTime_zero]; exact ht))

/-- A block handler that admits its block to `K` queues a decoded wrapper from the actual kept
parent. Only child wire validity and time bounds remain local inputs; parent slot order follows
from the reachable FG store and durable-map correspondence. -/
private theorem decoded_admission_enqueue {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hdec : WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash)
    st)
    (hkept : WrappersKept (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hcover : WrappersCover st)
    (hreach : st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (B : Blk (S.params (pubOf E) hn)) (hf : NewlyKept st B)
    (hb : decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
      (blockObj _ B) = some B)
    (ht : 0 ≤ st.now) :
    WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash)
      (witnessedQueueAccepted st B) := by
  obtain ⟨root, p, hr, hp, _, _⟩ := onBlock_queues_acceptance_parent st B hcover hf
  obtain ⟨-, pr, σ', hpr, -, hσ⟩ := node_onBlock_fresh_facts st.self st.node st.now B hreach hf
  obtain rfl : pr = root := Option.some.inj (hpr.symm.trans hr)
  exact hdec.engine_enqueue S rho hn st B pr p hr hp hb ht
    (admitted_slotTime_le st B ht hreach hf)
    (fun parent pt pp A hp hd => hkept.parent_slot_lt hreach B pr hσ parent pt pp A hp hd)

/-- Transfer the queue decoder invariant to the full handler state that admits a block to `K`. -/
theorem _root_.Consensus.Goldilocks.Simulation.WitnessedWrappersDecoded.admit {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding) (B : Blk sp)
    (h : WitnessedWrappersDecoded tables (witnessedQueueAccepted st B))
    (hcover : WrappersCover st) (hf : NewlyKept st B) :
    WitnessedWrappersDecoded tables (witnessedApply st none (Node.onBlock st.self st.node st.now
    B)) := by
  obtain ⟨root, p, hr, hp, hm, hq⟩ := onBlock_queues_acceptance_parent st B hcover hf
  have hs : (witnessedQueueAccepted st B).self = st.self := witnessedQueueAccepted_self st B
  exact h.mono ((witnessedApply_self _ _ _).trans hs.symm)
    (hm.trans (witnessedQueueAccepted_of_parent st B root p hr hp).1.symm)
    (hq.trans (witnessedQueueAccepted_of_parent st B root p hr hp).2.symm)
    (by rw [witnessedApply_now, witnessedQueueAccepted_now])

/-- A canonical child decoded during a receipt also decodes under its own digest table.
This discharges child wire validity for delivery acceptances without any payload premise. -/
private theorem received_child_decodes {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (receipt o : Wire (Fintype.card V) S.vote) (B : Blk (S.params (pubOf E) hn))
    (hc : Obj.Contains receipt o)
    (hd : decodeBlock (S.params (pubOf E) hn) (digests rho.hash receipt) o = some B) :
    decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
      (blockObj _ B) = some B := by
  obtain rfl := eq_blockObj_of_decodeBlock hd
  apply decodeBlock_transport hd
  exact (rootOf_digests_blockObj S rho hn B).trans
    (rootOf_digests_of_mem S rho _ _ (List.mem_filterMap.mpr ⟨_, hc, rfl⟩)).symm

/-- Own proposals obtain wire validity from reachable node execution, rather than from
a receipt guard (which own-block recording does not run). From an AC start `s₀` up to the vote
permission. -/
theorem own_proposal_decodes {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (proposer : Nat → Fin (Fintype.card V)) (self : Fin (Fintype.card V))
    (cfg cfg' : Node.Config (goldilocksNode (S.params (pubOf E) hn)))
    (t : Time) (x : Nat)
    (hg : ((S.params (pubOf E) hn).toParams.genesisBlock
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload).RootOk (digestOf S rho))
    {s₀ : (goldilocksNode (S.params (pubOf E) hn)).State}
    (hr : Node.Reachable proposer (digestOf S rho) self cfg s₀)
    (h₀ : AC.VoteStart (S.params (pubOf E) hn).genesisRoot s₀)
    {fgDue : Bool}
    (hs : Node.Step proposer (digestOf S rho) self cfg (.tick x fgDue) t cfg')
    (hp : Node.Proposes (P := (S.params (pubOf E) hn).toParams) proposer self t) :
    let r := Node.acProposal
      (Node.tickStep proposer (digestOf S rho) self cfg.st t x .acTick).1 t
    ∀ d p, r.2.2 = some (d, p) →
      let B := Node.witnessedMkBlock (digestOf S rho) self r.1.fg t x d.head p
      decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
        (blockObj _ B) = some B := by
  dsimp only
  intro d p hdp
  have h := Compose.honest_block_accepted_from
    (A := goldilocksNode (S.params (pubOf E) hn)) proposer (digestOf S rho) self (s₀ := s₀)
    (Compose.requirements_from _ h₀) hg cfg cfg' t x fgDue hr hs hp d p hdp
  exact canonical_block_decodes S rho hn _ (by simp only [Node.witnessedMkBlock, ne_eq,
      reduceCtorEq, not_false_eq_true]) h.2.2.2.2.2.1
    (fun a ha => (h.2.2.2.1 a ha).1) h.2.2.2.2.1

/-- Admission to `K` preserves both decoder inventory and kept-block correspondence together. -/
private theorem decoded_kept_admit {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hd : WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hh : WrappersKept (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hc : WrappersCover st)
    (hr : st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (B : Blk (S.params (pubOf E) hn)) (hf : NewlyKept st B)
    (hb : decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
      (blockObj _ B) = some B) (ht : 0 ≤ st.now) :
    let st' := witnessedApply st none (Node.onBlock st.self st.node st.now B)
    WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' ∧
    WrappersKept (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' := by
  have hq := decoded_admission_enqueue S rho hn st hd hh hc hr B hf hb ht
  refine ⟨hq.admit st B hc hf, ?_⟩
  obtain ⟨root, p, hpar, hp, _, _⟩ := onBlock_queues_acceptance_parent st B hc hf
  have hm := (witnessedQueueAccepted_of_parent st B root p hpar hp).1
  obtain ⟨u, q, C, hdec, _, _⟩ := hq.stored B.root (witnessedForwardObj _ st.self st.now p
    ((witnessRoots (S.params (pubOf E) hn) (st.node.fg.keptσ root) B).filterMap st.wrappers) B)
    (by rw [hm]; simp)
  have hs : (witnessedQueueAccepted st B).self = st.self := witnessedQueueAccepted_self st B
  rw [hs] at hdec
  set ws := (witnessRoots (S.params (pubOf E) hn) (st.node.fg.keptσ root) B).filterMap
    st.wrappers with hws
  have contains : Obj.Contains (witnessedForwardObj (S.params (pubOf E) hn) st.self st.now p ws B)
      (blockObj _ B) :=
    Obj.Contains.step (List.mem_append_right _ (List.mem_singleton_self _)) (Obj.Contains.refl _)
  have hb' := decodeBlock_transport hb (show
      rootOf (digests rho.hash (witnessedForwardObj (S.params (pubOf E) hn) st.self st.now p ws B))
        (headerOf _ B) = rootOf (digests rho.hash (blockObj _ B)) (headerOf _ B) by
    exact (rootOf_digests_of_mem S rho _ _ (List.mem_filterMap.mpr ⟨_, contains, rfl⟩)).trans
      (rootOf_digests_blockObj S rho hn B).symm)
  obtain ⟨-, hCB⟩ := witnessed_decoded_forward_stamp_child _ _ _ _ _ _ hb' hdec
  rw [hCB] at hdec
  exact hh.admit B root p hpar hp hf hdec

/-- Block handling preserves the joint invariant whether or not it admits the block to `K`.
Only the admitting branch needs a valid child wire. -/
private theorem decoded_kept_onBlock {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hd : WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hh : WrappersKept (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hc : WrappersCover st)
    (hr : st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (B : Blk (S.params (pubOf E) hn))
    (hb : NewlyKept st B →
      decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
        (blockObj _ B) = some B) (ht : 0 ≤ st.now) :
    let st' := witnessedApply st none (Node.onBlock st.self st.node st.now B)
    WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' ∧
    WrappersKept (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' := by
  by_cases hf : NewlyKept st B
  · exact decoded_kept_admit S rho hn st hd hh hc hr B hf (hb hf) ht
  · obtain ⟨hw, hq⟩ := (witnessedApply_onBlock_publications st B).2 hf
    have hk : (witnessedApply st none (Node.onBlock st.self st.node st.now B)).node.fg.kept =
        st.node.fg.kept := by
      rcases node_onBlock_kept st.self st.node st.now B with he | ⟨h0, he, -⟩
      · exact he
      · exact absurd ⟨by rw [h0]; rfl, by rw [he, Function.update_self]; rfl⟩ hf
    exact ⟨hd.mono (witnessedApply_self _ _ _) hw hq (le_of_eq (witnessedApply_now _ _ _).symm),
      hh.preserve (witnessedApply_self _ _ _) hw hk⟩

/-- Processing a child carried by a receipt preserves decoding and kept correspondence.
The decoder guard supplies the child's wire validity in the block branch. -/
theorem decoded_kept_processOne {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (io : VoteAuth (S.params (pubOf E) hn).n S.vote)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hd : WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hh : WrappersKept (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hc : WrappersCover st)
    (hr : st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (receipt o : Wire (Fintype.card V) S.vote) (ho : Obj.Contains receipt o) (ht : 0 ≤ st.now) :
    let st' := processOne io (digests rho.hash receipt) st o
    WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' ∧
    WrappersKept (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' := by
  rw [AsChainShape.processOne_eq io (digests rho.hash receipt) st o]
  split
  · rename_i B he
    have h := decoded_kept_onBlock S rho hn st hd hh hc hr B
      (fun _ => received_child_decodes S rho hn receipt o B ho (decodeBlock_of_canonEvent he)) ht
    unfold relayIf
    dsimp only
    split
    · exact ⟨h.1.mono rfl rfl rfl le_rfl, h.2.preserve rfl rfl rfl⟩
    · exact h
  · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩
  · rename_i a _
    obtain ⟨atts, he⟩ := Store.onAttestation_eq st.node.fg a
    unfold relayIf
    split
    · refine ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl ?_⟩
      simpa only [witnessedApply, Node.onAttestation] using congrArg Store.kept he
    · refine ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl ?_⟩
      simpa only [witnessedApply, Node.onAttestation] using congrArg Store.kept he
  · exact ⟨hd, hh⟩

/-- A complete parent-first receipt traversal preserves both wrapper invariants. -/
theorem decoded_kept_process {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hd : WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hh : WrappersKept (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hc : WrappersCover st)
    (hr : st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (receipt : Wire (Fintype.card V) S.vote) (ht : 0 ≤ st.now) :
    let st' := process st receipt (digests rho.hash receipt)
    WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' ∧
    WrappersKept (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' := by
  let tables := digests (P := protoOf (compiled (goldilocks S)) E) rho.hash
  refine Eq.mpr (congrArg (fun s => WitnessedWrappersDecoded tables s ∧ WrappersKept tables s)
    (AsChainShape.process_eq st receipt (tables receipt))) ?_
  let io := st.voteIO
  have fold : ∀ (os : List (Wire (Fintype.card V) S.vote)),
      (∀ o ∈ os, Obj.Contains receipt o) → ∀ st,
      WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st →
      WrappersKept (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st →
      WrappersCover st → st.node.fg.Reachable
        (goldilocksNode (S.params (pubOf E) hn)).genesisPayload → 0 ≤ st.now →
      WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash)
        (os.foldl (processOne io (digests rho.hash receipt)) st) ∧
      WrappersKept (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash)
        (os.foldl (processOne io (digests rho.hash receipt)) st) := by
    intro os
    induction os with
    | nil => exact fun _ _ hd hh _ _ _ => ⟨hd, hh⟩
    | cons o os ih =>
      intro ho st hd hh hc hr ht
      have h := decoded_kept_processOne S rho hn io st hd hh hc hr receipt o
        (ho o (List.mem_cons_self)) ht
      exact ih (fun q hq => ho q (List.mem_cons_of_mem _ hq)) _ h.1 h.2
        (wrappersCover_processOne io _ _ _ hc) (processOne_reachable io _ _ _ hr)
        ((processOne_now io (digests rho.hash receipt) st o).symm ▸ ht)
  exact fold _ (fun _ ho => mem_delivered io _ ho) st hd hh hc hr ht

/-- FG attestation work changes neither decoded wrapper inventory nor `K`. -/
private theorem decoded_kept_fgUpdate {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding)
    (hd : WitnessedWrappersDecoded tables st) (hh : WrappersKept tables st)
    (release : Fin sp.n → Time → Bool := fun _ _ => true) :
    WitnessedWrappersDecoded tables (fgUpdate st release) ∧ WrappersKept tables (fgUpdate st
    release) := by
  rw [fgUpdate_eq st release]
  dsimp only
  split
  · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩
  · split
    · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩
    · rename_i a record _
      obtain ⟨atts, he⟩ := Store.onAttestation_eq st.node.fg a
      have hb : (Node.onAttestation { (Node.acToFG st.node st.now).1 with record := record }
          a).1.fg.kept = st.node.fg.kept := by
        simpa only [Node.acToFG, Node.onAttestation] using congrArg Store.kept he
      split
      · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl hb⟩
      · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩

/-- Polling drains pending wrappers without losing durable decoding or kept correspondence. -/
private theorem decoded_kept_poll {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding) (t : Time)
    (hd : WitnessedWrappersDecoded tables st) (hh : WrappersKept tables st)
    (release : Fin sp.n → Time → Bool := fun _ _ => true) :
    WitnessedWrappersDecoded tables (poll st t release).1 ∧ WrappersKept tables (poll st t
    release).1 := by
  have clear (s : State sp binding) (h : WitnessedWrappersDecoded tables s) (g : WrappersKept tables
      s)
      (outbox : List Body) :
      WitnessedWrappersDecoded tables { s with outbox := outbox, forwards := [], voteForwards := []
      } ∧
      WrappersKept tables { s with outbox := outbox, forwards := [], voteForwards := [] } :=
    ⟨h.drain rfl rfl (by simp [pendingWrappers_eq]) le_rfl, g.preserve rfl rfl rfl⟩
  unfold poll
  split <;> dsimp only <;> split
  all_goals first
    | exact clear _ hd hh _
    | exact clear _ (decoded_kept_fgUpdate st hd hh release).1
        (decoded_kept_fgUpdate st hd hh release).2 _

/-- The batch poll preserves both wrapper invariants (emptying `held` touches neither). -/
theorem decoded_kept_pollBatch {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding) (t : Time)
    (hd : WitnessedWrappersDecoded tables st) (hh : WrappersKept tables st)
    (release : Fin sp.n → Time → Bool) :
    WitnessedWrappersDecoded tables (pollBatch st t release).1 ∧
      WrappersKept tables (pollBatch st t release).1 :=
  pollBatch_pres (Q := fun s => WitnessedWrappersDecoded tables s ∧ WrappersKept tables s)
    (fun s h => decoded_kept_poll s t h.1 h.2 release)
    (fun x h => by
      obtain ⟨_, hx⟩ := heldDrain_eq x
      rw [hx]
      exact ⟨h.1.mono rfl rfl rfl le_rfl, h.2.preserve rfl rfl rfl⟩) ⟨hd, hh⟩

/-- AC tick preparation preserves both wrapper invariants. -/
private theorem decoded_kept_nodeTick {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding)
    (hd : WitnessedWrappersDecoded tables st) (hh : WrappersKept tables st)
    (sign : Fin sp.n → Time → Bool := fun _ _ => true) :
    WitnessedWrappersDecoded tables (nodeTick st sign) ∧ WrappersKept tables (nodeTick st
    sign) := by
  rw [nodeTick_eq st sign]
  split
  · exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩
  · exact ⟨hd, hh⟩

/-- Proposal preparation changes AC state, not wrapper or kept-block correspondence. -/
theorem decoded_kept_propose {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding) (s : Slot)
    (hd : WitnessedWrappersDecoded tables st) (hh : WrappersKept tables st) :
    WitnessedWrappersDecoded tables (propose st s).1 ∧ WrappersKept tables (propose st s).1 := by
  rw [propose_eq]
  dsimp only
  split <;> exact ⟨hd.mono rfl rfl rfl le_rfl, hh.preserve rfl rfl rfl⟩

/-- Restart at a later clock preserves wrappers for the same node identity. -/
theorem decoded_kept_restore {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)} (st : State sp binding) (t : Time)
    (hd : WitnessedWrappersDecoded tables st) (hh : WrappersKept tables st) (ht : st.now ≤ t) :
    WitnessedWrappersDecoded tables (restore st.self st t) ∧
    WrappersKept tables (restore st.self st t) := by
  exact ⟨hd.mono rfl rfl rfl ht, hh.preserve rfl rfl rfl⟩

/-- The entire engine delivery, including its poll drain and gossip, preserves the joint
wrapper invariant. This does not assume that a refused candidate was published. -/
theorem decoded_kept_deliver {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (v : V) (nd : Model.Node (protoOf (compiled (goldilocks S)) E))
    (hd : WitnessedWrappersDecoded (digests rho.hash) (shapeOf S hn nd))
    (hh : WrappersKept (digests rho.hash) (shapeOf S hn nd))
    (hc : WrappersCover (shapeOf S hn nd))
    (hr : (shapeOf S hn nd).node.fg.Reachable
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (o : Wire (Fintype.card V) S.vote) (t : Time) (ht : 0 ≤ (shapeOf S hn nd).now) :
    let st' := shapeOf S hn (rho.deliver nd v o t).1
    WitnessedWrappersDecoded (digests rho.hash) st' ∧ WrappersKept (digests rho.hash) st' := by
  apply deliver_pres S rho hn
    (fun st => WitnessedWrappersDecoded (digests rho.hash) st ∧ WrappersKept (digests rho.hash) st)
  · exact fun st t h => decoded_kept_pollBatch st t h.1 h.2 _
  · intro st m cs hs h
    rw [AsChainShape.recordOwn_eq]
    split
    · exact ⟨h.1.mono rfl rfl rfl le_rfl, h.2.preserve rfl rfl rfl⟩
    · rename_i k s header carried heq
      cases heq
    · exact h
  · exact decoded_kept_process S rho hn (shapeOf S hn nd) hd hh hc hr o ht

/-- The actual tick prefix up to proposal preserves the joint wrapper invariant. -/
theorem decoded_kept_atProposal {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (v : V) (nd : Model.Node (protoOf (compiled (goldilocks S)) E)) (t : Time)
    (hd : WitnessedWrappersDecoded (digests rho.hash) (shapeOf S hn nd))
    (hh : WrappersKept (digests rho.hash) (shapeOf S hn nd))
    (ht : (shapeOf S hn nd).now ≤ t) (hsel : rho.ownKey v ∈ rho.sel .poll) :
    let st' := shapeOf S hn (atProposal S rho v nd t)
    WitnessedWrappersDecoded (digests rho.hash) st' ∧ WrappersKept (digests rho.hash) st' := by
  dsimp only
  rw [atProposal_shape S rho hn v nd t hsel]
  have hc :
      WitnessedWrappersDecoded (digests rho.hash)
        { shapeOf S hn nd with now := t, ticked := false } ∧
      WrappersKept (digests rho.hash) { shapeOf S hn nd with now := t, ticked := false } :=
    ⟨hd.mono rfl rfl rfl ht, hh.preserve rfl rfl rfl⟩
  have h1 := decoded_kept_pollBatch _ t.toNat hc.1 hc.2 (S.release (pubOf E))
  have h2 := decoded_kept_pollBatch _ t.toNat h1.1 h1.2 (S.release (pubOf E))
  have h3 := decoded_kept_nodeTick _ h2.1 h2.2 (S.sign (pubOf E))
  exact ⟨h3.1.mono rfl rfl rfl le_rfl, h3.2.preserve rfl rfl rfl⟩

/-- Recording a valid canonical own block preserves the joint wrapper invariant. -/
private theorem decoded_kept_recordOwn_block {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hd : WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hh : WrappersKept (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (hc : WrappersCover st)
    (hr : st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (B : Blk (S.params (pubOf E) hn)) (hpar : B.parent ≠ none)
    (hroot : B.RootOk (digestOf S rho))
    (hb : decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
      (blockObj _ B) = some B) (ht : 0 ≤ st.now) :
    let st' := recordOwn st (blockObj (S.params (pubOf E) hn) B)
      (digests rho.hash (blockObj _ B))
    WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' ∧
    WrappersKept (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st' := by
  dsimp only
  rw [recordOwn_canonical_block S rho hn st B hpar hroot]
  exact decoded_kept_onBlock S rho hn st hd hh hc hr B (fun _ => hb) ht

/-- A selected proposal with a canonical singleton candidate preserves both invariants,
whether the engine releases it or rejects it. -/
theorem decoded_kept_proposal_candidate {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (v : V) (nd : Model.Node (protoOf (compiled (goldilocks S)) E)) (s : Slot) (hs : 0 < s)
    (hd : WitnessedWrappersDecoded (digests rho.hash) (shapeOf S hn nd))
    (hh : WrappersKept (digests rho.hash) (shapeOf S hn nd))
    (hc : WrappersCover (propose (shapeOf S hn nd) s).1)
    (hr : (propose (shapeOf S hn nd) s).1.node.fg.Reachable
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload)
    (B : Blk (S.params (pubOf E) hn)) (hpar : B.parent ≠ none)
    (hroot : B.RootOk (digestOf S rho))
    (hb : decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
      (blockObj _ B) = some B) (ht : 0 ≤ (shapeOf S hn nd).now)
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hcs : rho.signedCandidate v (.propose s hs)
      ((protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)).2 = [blockObj _ B]) :
    let st' := shapeOf S hn (rho.dutyStep v nd (.propose s hs)).1
    WitnessedWrappersDecoded (digests rho.hash) st' ∧ WrappersKept (digests rho.hash) st' := by
  have hp := decoded_kept_propose (shapeOf S hn nd) s hd hh
  dsimp only
  simp only [Model.Run.dutyStep,
    show (protoOf (compiled (goldilocks S)) E).role (.propose s hs) = .proposer s from rfl,
    hsel, ↓reduceIte, hcs]
  erw [Model.releaseAll]
  split
  · change WitnessedWrappersDecoded (digests rho.hash) (recordOwn
        (((protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)).1.1 hn)
        (blockObj _ B) (digests rho.hash (blockObj _ B))) ∧
      WrappersKept (digests rho.hash) (recordOwn
        (((protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)).1.1 hn)
        (blockObj _ B) (digests rho.hash (blockObj _ B)))
    rw [shapeOf_act_propose S hn]
    exact decoded_kept_recordOwn_block S rho hn _ hp.1 hp.2 hc hr B hpar hroot hb
      ((propose_now (shapeOf S hn nd) s).symm ▸ ht)
  · change WitnessedWrappersDecoded (digests rho.hash)
      (((protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)).1.1 hn) ∧
      WrappersKept (digests rho.hash)
      (((protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)).1.1 hn)
    rw [shapeOf_act_propose S hn]
    exact hp

/-- The engine's selected proposal candidate is the node's canonical constructed block. -/
theorem proposal_candidate_block {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (v : V) (nd : Model.Node (protoOf (compiled (goldilocks S)) E)) (s : Slot) (hs : 0 < s)
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hslot : (S.params (pubOf E) hn).toParams.slotOf (shapeOf S hn nd).now = s) :
    let r := Node.acProposal (shapeOf S hn nd).node (shapeOf S hn nd).now
    ∀ d p, r.2.2 = some (d, p) →
      rho.signedCandidate v (.propose s hs)
        ((protoOf (compiled (goldilocks S)) E).act nd.st (.propose s hs)).2 =
      [blockObj (S.params (pubOf E) hn) (Node.witnessedMkBlock (digestOf S rho) (rho.ownKey v)
        r.1.fg (shapeOf S hn nd).now (encodeTxs nd.st.2) d.head p)] := by
  dsimp only
  intro d p hp
  rw [act_propose_snd S hn nd s hs]
  simp only [propose_eq, hp, Option.map_some, Option.toList_some]
  erw [signedCandidate_of_default_mem S rho v (.propose s hs) _ (fun mc hmc => by
    rw [List.mem_singleton.mp hmc]
    exact propose_candidateRole_item S s hs _)]
  simp only [show (protoOf (compiled (goldilocks S)) E).role (.propose s hs) = .proposer s
    from rfl, hsel, ↓reduceIte]
  simp only [blockObj_eq, Node.witnessedMkBlock, headerOf_eq, hslot]
  rfl

/-- The engine clock is nonnegative and never exceeds the next event's time. -/
theorem stateAt_clock_bounds {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (v : V) (i : Nat) :
    0 ≤ (stateAt S rho hn v i).now ∧
      ∀ j e, i ≤ j → rho.events[j]? = some e → (stateAt S rho hn v i).now ≤ e.time := by
  rw [now_eq_lastClock S rho hn hv]
  induction i with
  | zero =>
    rw [lastClock_zero]
    exact ⟨le_rfl, fun _ e _ he => (hv.in_horizon e (List.mem_of_getElem? he)).1⟩
  | succ i ih =>
    have old : 0 ≤ lastClock S rho v i ∧
        ∀ j e, i + 1 ≤ j → rho.events[j]? = some e → lastClock S rho v i ≤ e.time :=
      ⟨ih.1, fun j e hij he => ih.2 j e (by omega) he⟩
    cases he : rho.events[i]? with
    | none => rw [lastClock_succ_none S rho v he]; exact old
    | some e =>
      have current : 0 ≤ e.time ∧
          ∀ j f, i + 1 ≤ j → rho.events[j]? = some f → e.time ≤ f.time := by
        refine ⟨(hv.in_horizon e (List.mem_of_getElem? he)).1, ?_⟩
        intro j f hij hf
        rcases keyLe_of_lt S rho hv he hf (by omega) with h | h
        · exact h.le
        · exact h.1.le
      cases e with
      | tick w t =>
        by_cases hw : w = v
        · subst w; rw [lastClock_succ_tick S rho v he]; exact current
        · rw [lastClock_succ_other S rho v he hw]; exact old
      | restart w t =>
        by_cases hw : w = v
        · subst w; rw [lastClock_succ_restart S rho v he]; exact current
        · rw [lastClock_succ_other S rho v he hw]; exact old
      | deliver w o t =>
        by_cases hw : w = v
        · subst w; rw [lastClock_succ_deliver S rho v he]; exact old
        · rw [lastClock_succ_other S rho v he hw]; exact old

/-- A queued canonical wrapper decodes to its exact child and acceptance stamp, and is the
constructed wrapper of the parent reference and witness wrappers it decodes with. The child decoder
fixes identity without any root-injectivity assumption. -/
theorem pending_forward_decodes {V : Type} [Fintype V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (st : State (S.params (pubOf E) hn) S.vote)
    (hd : WitnessedWrappersDecoded (digests (P := protoOf (compiled (goldilocks S)) E) rho.hash) st)
    (t : Time) (p : Option (Wire (Fintype.card V) S.vote))
    (ws : List (Wire (Fintype.card V) S.vote))
    (B : Blk (S.params (pubOf E) hn))
    (hp : witnessedForwardObj _ st.self t p ws B ∈ pendingWrappers st)
    (hb : decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
      (blockObj _ B) = some B) :
    ∃ q ws', witnessedForwardObj _ st.self t p ws B = witnessedForwardObj _ st.self t q ws' B ∧
      witnessedDecodeForward (S.params (pubOf E) hn)
        (digests rho.hash (witnessedForwardObj _ st.self t p ws B)) (witnessedForwardObj _ st.self t
        p ws B) =
          some (st.self, t, q, B) := by
  obtain ⟨u, q, C, hc, _⟩ := hd.pending _ hp
  have hcontains : Obj.Contains (witnessedForwardObj (S.params (pubOf E) hn) st.self t p ws B)
      (blockObj _ B) :=
    Obj.Contains.step (List.mem_append_right _ (List.mem_singleton_self _)) (Obj.Contains.refl _)
  have hb' := decodeBlock_transport hb (show
      rootOf (digests rho.hash (witnessedForwardObj (S.params (pubOf E) hn) st.self t p ws B))
        (headerOf _ B) = rootOf (digests rho.hash (blockObj _ B)) (headerOf _ B) by
    exact (rootOf_digests_of_mem S rho _ _ (List.mem_filterMap.mpr ⟨_, hcontains, rfl⟩)).trans
      (rootOf_digests_blockObj S rho hn B).symm)
  obtain ⟨hut, hCB⟩ := witnessed_decoded_forward_stamp_child _ st.self t p ws B hb' hc
  rw [hut, hCB] at hc
  obtain ⟨ws', hws'⟩ := witnessedForwardObj_of_witnessedDecodeForward _ _ _ _ _ _ hc
  exact ⟨q, ws', hws', hc⟩

end Consensus.Goldilocks.Obligations

end
