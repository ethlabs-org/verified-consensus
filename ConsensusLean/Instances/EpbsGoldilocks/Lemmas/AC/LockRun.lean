module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep


/-! # The lock chain at every cut of a run

Every node of an ePBS run keeps, at every event cut, a reachable FG store whose parent edges all
bind a status, lock targets named by held blocks, and the lock chain in its erased frame. The
frame is then well formed for the one-frame lemmas of `LockChain`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

section Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Goldilocks.Store P ACP}

/-- A held block's parent root names a held block. -/
theorem Store.parent_held (hr : st.Reachable acp₀) {C : NodeBlock P ACP} (hC : C ∈ st.tree)
    {r : Nat} (hp : C.parent = some r) : ∃ Q ∈ st.tree, Q.root = r := by
  have h := (Store.accepted_tree P ACP acp₀ st hr).2.2.2 C hC
  cases h with
  | refl => cases hp
  | tail _ he =>
    obtain ⟨hQ, -, hQC⟩ := he
    exact ⟨_, hQ, Option.some.inj (hQC.symm.trans hp)⟩

end Store

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The node-level chain: a reachable store with bound parent edges, lock targets named by held
blocks, and the lock chain in the erased frame. -/
def NodeChain (nd : Goldilocks.NodeState (epbsAC sp)) : Prop :=
  nd.fg.Reachable (epbsAC sp).genesisPayload ∧ BoundTree nd.fg.tree ∧
    (∀ l ∈ nd.ac.locks, ∃ X ∈ nd.fg.tree, X.root = l.target.root) ∧
    LockChain (eraseFrame (Goldilocks.Node.frame nd)) nd.ac

theorem nodeChain_iff {nd : Goldilocks.NodeState (epbsAC sp)} :
    NodeChain nd ↔ nd.fg.Reachable (epbsAC sp).genesisPayload ∧ BoundTree nd.fg.tree ∧
      (∀ l ∈ nd.ac.locks, ∃ X ∈ nd.fg.tree, X.root = l.target.root) ∧
      LockChain (eraseFrame (Goldilocks.Node.frame nd)) nd.ac := Iff.rfl

section Frame

variable {st : Goldilocks.Store sp.toParams (Header sp.n)}
  (hr : st.Reachable (epbsAC sp).genesisPayload)
include hr

/-- The erased frame of a reachable store is finite. -/
theorem erase_finite : (eraseFrame st.toFrame).tree.Finite :=
  ((Store.accepted_tree _ _ _ st hr).1.subset (fun _ h => h.1)).image _

/-- Roots are injective on the erased frame of a reachable store. -/
theorem erase_injOn : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame st.toFrame).tree := by
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ he
  rw [(Store.accepted_tree _ _ _ st hr).2.1.1 hX.1 hY.1 he]

/-- The root is in the erased frame of a reachable store. -/
theorem erase_F_mem : (eraseFrame st.toFrame).F ∈ (eraseFrame st.toFrame).tree :=
  ⟨st.F, ⟨(Store.cache_invariants _ _ _ st hr).1, .refl⟩, rfl⟩

omit hr in
/-- **The erased frame of a reachable bound store is anchored.** -/
theorem erase_anchored (hb : BoundTree st.tree) (y : Node)
    (hy : ∃ B ∈ (eraseFrame st.toFrame).tree, B.root = y.root) :
    Extends (eraseFrame st.toFrame) ⟨(eraseFrame st.toFrame).F.root, .pending⟩ y := by
  refine anchored_of_bound ?_ ?_ hy
  · rintro _ ⟨C, ⟨hC, hFC⟩, rfl⟩
    exact anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict .refl hFC)
  · exact boundTree_erase (boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hb C hC.1 P hP.1)

end Frame

/-- **An AC call keeps the node chain.** -/
theorem nodeChain_acCall {nd : Goldilocks.NodeState (epbsAC sp)} (h : NodeChain nd)
    (self : Fin sp.n) (t : Time) (c : (epbsAC sp).Call) :
    NodeChain (Goldilocks.Node.acCall self nd t c).1 := by
  obtain ⟨hr, hb, hheld, hc⟩ := h
  refine ⟨hr, hb, ?_, ?_⟩
  · exact step_targets (R := fun r => ∃ X ∈ nd.fg.tree, X.root = r)
      (fun _ ⟨X, hX, he⟩ => ⟨X, hX.1, he ▸ rfl⟩) (erase_F_mem hr) hheld self c
  · exact lockChain_step (erase_finite hr) (erase_injOn hr) (erase_anchored hb) hc self c

/-- **An accepted block keeps the node chain** when it binds its parent's payload status. -/
theorem nodeChain_fgBlock {nd : Goldilocks.NodeState (epbsAC sp)} (h : NodeChain nd)
    {B : Beacon sp.n} {fg' : Goldilocks.Store sp.toParams (epbsAC sp).Payload}
    (hB : nd.fg.onBlock B = some fg')
    (hbind : ∀ Q ∈ nd.fg.tree, B.parent = some Q.root →
      B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some Q.acPayload.bid.digest) :
    NodeChain { nd with fg := fg' } := by
  obtain ⟨hr, hb, hheld, hc⟩ := h
  have hr' : fg'.Reachable (epbsAC sp).genesisPayload := hr.tail (Or.inl ⟨B, hB⟩)
  have hT' : fg'.tree = insert B nd.fg.tree :=
    (Store.tree_grows _ _ _ nd.fg hr).1 B fg' hB
  have hnew : nd.fg.blocks B.root = none := (store_onBlock_blocks hB).1
  have hnotin : ∀ X ∈ nd.fg.tree, X.root ≠ B.root := by
    intro X hX he
    have : nd.fg.blocks X.root = some X := hX
    rw [he, hnew] at this
    cases this
  have hcoh := (Store.accepted_tree _ _ _ fg' hr').2.1
  refine ⟨hr', ?_, ?_, ?_⟩
  · refine boundTree_iff.mpr ?_
    intro C hC Q hQ hpar
    rw [hT'] at hC hQ
    have hslot := hcoh.2 Q (hT' ▸ hQ) C (hT' ▸ hC) hpar
    rcases hC with rfl | hC
    · rcases hQ with rfl | hQ
      · exact ((Nat.lt_irrefl _) hslot).elim
      rcases hbind Q hQ hpar with h0 | h1
      · exact ⟨.empty, hpar, hslot, h0⟩
      · exact ⟨.full, hpar, hslot, h1⟩
    · rcases hQ with rfl | hQ
      · obtain ⟨Q', hQ', hQr⟩ := Store.parent_held hr hC hpar
        exact (hnotin Q' hQ' hQr).elim
      · exact boundTree_iff.mp hb C hC Q hQ hpar
  · intro l hl
    obtain ⟨X, hX, he⟩ := hheld l hl
    exact ⟨X, hT' ▸ Set.mem_insert_of_mem _ hX, he⟩
  · have hs := (Store.accept_is_frame_step _ _ _ nd.fg hr).1 B fg' hB
    refine lockChain_frameStep (Φ := nd.fg.toFrame) (Ψ := fg'.toFrame) hs ?_ ?_ hc
    · intro X hX Y hY he
      have sub : insert B nd.fg.toFrame.tree ⊆ fg'.tree := by
        rw [hT']; exact Set.insert_subset_insert (fun _ h => h.1)
      exact hcoh.1 (sub hX) (sub hY) he
    · intro l hl he
      obtain ⟨X, hX, hXr⟩ := hheld l hl
      exact hnotin X hX (hXr.trans he)

/-- A processed attestation keeps the node chain. -/
theorem nodeChain_fgAttestation {nd : Goldilocks.NodeState (epbsAC sp)} (h : NodeChain nd)
    (a : Goldilocks.FG.Att sp.n) : NodeChain { nd with fg := nd.fg.onAttestation a } := by
  obtain ⟨hr, hb, hheld, hc⟩ := h
  have hT : (nd.fg.onAttestation a).tree = nd.fg.tree :=
    (Store.tree_grows _ _ _ nd.fg hr).2 a
  have hΦ : (nd.fg.onAttestation a).toFrame = nd.fg.toFrame :=
    (Store.accept_is_frame_step _ _ _ nd.fg hr).2 a
  refine ⟨hr.tail (Or.inr ⟨a, rfl⟩), hT ▸ hb, hT ▸ hheld, ?_⟩
  change LockChain (eraseFrame (nd.fg.onAttestation a).toFrame) nd.ac
  rw [hΦ]
  exact hc

/-- The node chain reads only the store and the locks. -/
theorem nodeChain_keep {nd nd' : Goldilocks.NodeState (epbsAC sp)} (h : NodeChain nd)
    (hf : nd'.fg = nd.fg) (hl : nd'.ac.locks = nd.ac.locks) : NodeChain nd' := by
  obtain ⟨hr, hb, hheld, hc⟩ := h
  refine ⟨hf ▸ hr, hf ▸ hb, fun l hlk => hf ▸ hheld l (hl ▸ hlk), ?_⟩
  change LockChain (eraseFrame nd'.fg.toFrame) nd'.ac
  rw [hf]
  exact lockChain_of_locks_eq hl hc

/-- **A node block call keeps the node chain** when the block binds its parent's payload
status. -/
theorem nodeChain_onBlock {nd : Goldilocks.NodeState (epbsAC sp)} (h : NodeChain nd)
    (self : Fin sp.n) (t : Time) (B : Beacon sp.n)
    (hbind : ∀ Q ∈ nd.fg.tree, B.parent = some Q.root →
      B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some Q.acPayload.bid.digest) :
    NodeChain (Goldilocks.Node.onBlock self nd t B).1 := by
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  split
  · exact h
  · rename_i fg' hfg
    exact nodeChain_acCall (nodeChain_fgBlock h hfg hbind) self t _

/-- An initial node has the node chain. -/
theorem nodeChain_init (a : State sp.n) (ha : a.locks = []) :
    NodeChain (Goldilocks.Node.initWith (epbsAC sp) a) := by
  refine ⟨.refl, ?_, ?_, ?_⟩
  · refine boundTree_iff.mpr ?_
    intro C hC Q hQ hpar
    obtain ⟨-, -, -, hg⟩ := Store.accepted_tree _ _ _ _ (Relation.ReflTransGen.refl :
      (Goldilocks.Store.init (P := sp.toParams) (epbsAC sp).genesisPayload).Reachable
        (epbsAC sp).genesisPayload)
    have hC' : (Goldilocks.Store.init (P := sp.toParams) (epbsAC sp).genesisPayload).blocks
        C.root = some C := hC
    unfold Goldilocks.Store.init at hC'
    dsimp only at hC'
    split at hC'
    · obtain rfl := Option.some.inj hC'
      cases hpar
    · cases hC'
  · intro l hl
    change l ∈ a.locks at hl
    rw [ha] at hl
    cases hl
  · refine lockChain_iff.mpr (locksComparable_iff.mpr ?_)
    intro l hl
    change l ∈ a.locks at hl
    rw [ha] at hl
    cases hl

end AC

namespace Family

open Goldilocks Model Wire

variable {ep : EpbsParams} {p : Public}

/-- What `Carries` checked of the parent: the carried block binds its payload status. -/
theorem Carries.binds {L : Local ep p} {o : Object p.n} {ds : List (Item p.n × Nat)}
    {B : Beacon p.n} {d} (h : Carries L o ds B d) : ∀ Q ∈ L.node.fg.tree,
      B.parent = some Q.root → B.acPayload.parentPayload = none ∨
        B.acPayload.parentPayload = some Q.acPayload.bid.digest := by
  obtain ⟨i, k, s, dg, -, -, -, rfl, -, -, -, ⟨P, -, hP, hpp, -⟩, -⟩ := h
  intro Q hQ hpar
  have hr : parentRoot ep.genesisRoot i.parent = Q.root := Option.some.inj hpar
  rw [hr, show L.node.fg.blocks Q.root = some Q from hQ] at hP
  exact Option.some.inj hP ▸ hpp

/-- **The handlers and the duties keep the node chain.** -/
theorem nodeChain_inv : DutyInv (ep := ep) (p := p) AnyObj
    fun L => AC.NodeChain (sp := params L) L.node where
  pending _ _ _ := trivial
  step s h := by
    cases s with
    | receipts r => exact AC.nodeChain_keep h rfl rfl
    | message o m => exact AC.nodeChain_acCall h _ _ (.message m)
    | attestation o a => exact AC.nodeChain_fgAttestation h a
    | block o ds B d _ _ hc =>
      exact AC.nodeChain_onBlock (nd := (declared _ d).node) (AC.nodeChain_keep h rfl rfl) _ _ _
        hc.binds
    | _ => exact h
  own {L _ _ _} s h := by
    cases s with
    | tick t => exact AC.nodeChain_acCall h L.key t .tick
    | proposal => exact AC.nodeChain_acCall h L.key L.time .proposal
    | toFG => exact AC.nodeChain_acCall h L.key L.time .toFG
    | record r => exact AC.nodeChain_keep h rfl rfl
    | offer => exact h

/-- **A node invariant liftable through node events.** `Q` holds initially and is kept, at every
node with the lock chain whose seen objects satisfy `ok`, by each place where an event changes the
node: a change of the other local fields; a node change that keeps the store and every AC field
except tallies (which grow by a prefix), declarations, proposal receipts, input and blocks (and
the record); a received AC message held in `seen` with its authentic object, or a local
observation; a node block call whose block binds its parent's payload status; a processed
attestation; the tick call; and a restart.
In a run, `ok x` says that `x` is a part of an object released or received in the run
(`nodeLift_atCut`). -/
structure NodeLift (ok : Object p.n → Prop) (Q : Local ep p → Prop) : Prop where
  init : ∀ k own, Q (Family.init ep p k own)
  frame : ∀ L U : Local ep p, AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L →
    U.key = L.key → U.node = L.node → Q U
  keep : ∀ L U : Local ep p, AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L → U.key = L.key →
    U.node.fg = L.node.fg → (∃ tal dec rcp inp,
      ∃ blk : {b // b = L.node.ac.blocks ∨ b = (eraseState L.node.ac).blocks},
      U.node.ac = { L.node.ac with
        tallies := List.map (fun q : Tally _ => {q with emittedHead := none}) tal ++
          L.node.ac.tallies
        declarations := dec
        proposalReceipts := rcp
        input := inp
        blocks := blk.1 }) → Q U
  message : ∀ (L : Local ep p) (m : Message p.n), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) →
    Q L → ((∃ o ∈ L.seen, o.msg = .data (.ac m) ∧ authentic o m) ∨ ∃ x, m = .observation x) →
    Q (transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
  block : ∀ (L : Local ep p) (B : Beacon p.n), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) →
    Q L → (∀ P ∈ L.node.fg.tree, B.parent = some P.root → B.acPayload.parentPayload = none ∨
      B.acPayload.parentPayload = some P.acPayload.bid.digest) →
    Q {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1}
  attestation : ∀ (L : Local ep p) (a : FG.Att p.n), AC.NodeChain L.node →
    (∀ o ∈ L.seen, ok o) → Q L → Q {L with node := (Goldilocks.Node.onAttestation L.node a).1}
  tick : ∀ (L : Local ep p) (t : Time), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L →
    Q {L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1}
  restart : ∀ (L : Local ep p) (k : Fin p.n) (t : Time), AC.NodeChain L.node →
    (∀ o ∈ L.seen, ok o) → Q L →
    Q { L with
      time := t
      pending := []
      inbox := []
      outbox := []
      atTick := false
      node := (Goldilocks.Node.restart k L.node t).1 }

/-- **A node invariant liftable through node events while a time guard holds.** As `NodeLift`,
but the sites that process a message, a block or an attestation at the node's clock, and the tick
call at its time, may also assume `G` of that time. In a run, `G` holds at the times of the
node's ticks and deliveries before the cut (`nodeLiftOn_atCut`); restarts are unguarded. -/
structure NodeLiftOn (ok : Object p.n → Prop) (G : Time → Prop) (Q : Local ep p → Prop) :
    Prop where
  init : ∀ k own, Q (Family.init ep p k own)
  frame : ∀ L U : Local ep p, AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L →
    U.key = L.key → U.node = L.node → Q U
  keep : ∀ L U : Local ep p, AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L → U.key = L.key →
    U.node.fg = L.node.fg → (∃ tal dec rcp inp,
      ∃ blk : {b // b = L.node.ac.blocks ∨ b = (eraseState L.node.ac).blocks},
      U.node.ac = { L.node.ac with
        tallies := List.map (fun q : Tally _ => {q with emittedHead := none}) tal ++
          L.node.ac.tallies
        declarations := dec
        proposalReceipts := rcp
        input := inp
        blocks := blk.1 }) → Q U
  message : ∀ (L : Local ep p) (m : Message p.n), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) →
    Q L → G L.time →
    ((∃ o ∈ L.seen, o.msg = .data (.ac m) ∧ authentic o m) ∨ ∃ x, m = .observation x) →
    Q (transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
  block : ∀ (L : Local ep p) (B : Beacon p.n), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) →
    Q L → G L.time → (∀ P ∈ L.node.fg.tree, B.parent = some P.root →
      B.acPayload.parentPayload = none ∨
      B.acPayload.parentPayload = some P.acPayload.bid.digest) →
    Q {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1}
  attestation : ∀ (L : Local ep p) (a : FG.Att p.n), AC.NodeChain L.node →
    (∀ o ∈ L.seen, ok o) → Q L → G L.time →
    Q {L with node := (Goldilocks.Node.onAttestation L.node a).1}
  tick : ∀ (L : Local ep p) (t : Time), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L →
    G t → Q {L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1}
  restart : ∀ (L : Local ep p) (k : Fin p.n) (t : Time), AC.NodeChain L.node →
    (∀ o ∈ L.seen, ok o) → Q L →
    Q { L with
      time := t
      pending := []
      inbox := []
      outbox := []
      atTick := false
      node := (Goldilocks.Node.restart k L.node t).1 }

/-- **The step fields of `NodeLiftOn`**, without the initial state and the restart: they carry an
invariant, or a relation to a fixed earlier state, through one node event other than a restart
(`nodeStepOn_succ`). A restart clears the pool and the queues, so a relation that mentions them is
handled there directly. -/
structure NodeStepOn (ok : Object p.n → Prop) (G : Time → Prop) (Q : Local ep p → Prop) :
    Prop where
  frame : ∀ L U : Local ep p, AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L →
    U.key = L.key → U.node = L.node → Q U
  keep : ∀ L U : Local ep p, AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L → U.key = L.key →
    U.node.fg = L.node.fg → (∃ tal dec rcp inp,
      ∃ blk : {b // b = L.node.ac.blocks ∨ b = (eraseState L.node.ac).blocks},
      U.node.ac = { L.node.ac with
        tallies := List.map (fun q : Tally _ => {q with emittedHead := none}) tal ++
          L.node.ac.tallies
        declarations := dec
        proposalReceipts := rcp
        input := inp
        blocks := blk.1 }) → Q U
  message : ∀ (L : Local ep p) (m : Message p.n), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) →
    Q L → G L.time →
    ((∃ o ∈ L.seen, o.msg = .data (.ac m) ∧ authentic o m) ∨ ∃ x, m = .observation x) →
    Q (transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
  block : ∀ (L : Local ep p) (B : Beacon p.n), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) →
    Q L → G L.time → (∀ P ∈ L.node.fg.tree, B.parent = some P.root →
      B.acPayload.parentPayload = none ∨
      B.acPayload.parentPayload = some P.acPayload.bid.digest) →
    Q {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1}
  attestation : ∀ (L : Local ep p) (a : FG.Att p.n), AC.NodeChain L.node →
    (∀ o ∈ L.seen, ok o) → Q L → G L.time →
    Q {L with node := (Goldilocks.Node.onAttestation L.node a).1}
  tick : ∀ (L : Local ep p) (t : Time), AC.NodeChain L.node → (∀ o ∈ L.seen, ok o) → Q L →
    G t → Q {L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1}

/-- A guarded lift has the step fields. -/
theorem NodeLiftOn.toStep {ok : Object p.n → Prop} {G : Time → Prop} {Q : Local ep p → Prop}
    (H : NodeLiftOn ok G Q) : NodeStepOn ok G Q :=
  ⟨H.frame, H.keep, H.message, H.block, H.attestation, H.tick⟩

/-- A step lift under a guard is a step lift under every stronger guard. -/
theorem NodeStepOn.mono {ok : Object p.n → Prop} {G G' : Time → Prop} {Q : Local ep p → Prop}
    (H : NodeStepOn ok G Q) (hG : ∀ τ, G' τ → G τ) : NodeStepOn ok G' Q :=
  ⟨H.frame, H.keep, fun L m hc hs hq hg => H.message L m hc hs hq (hG _ hg),
    fun L B hc hs hq hg => H.block L B hc hs hq (hG _ hg),
    fun L a hc hs hq hg => H.attestation L a hc hs hq (hG _ hg),
    fun L t hc hs hq hg => H.tick L t hc hs hq (hG _ hg)⟩

/-- An unguarded lift is a lift under any guard. -/
theorem NodeLift.on {ok : Object p.n → Prop} {Q : Local ep p → Prop} (H : NodeLift ok Q)
    (G : Time → Prop) : NodeLiftOn ok G Q :=
  ⟨H.init, H.frame, H.keep, fun L m hc hs hq _ => H.message L m hc hs hq,
    fun L B hc hs hq _ => H.block L B hc hs hq, fun L a hc hs hq _ => H.attestation L a hc hs hq,
    fun L t hc hs hq _ => H.tick L t hc hs hq, H.restart⟩

private theorem proposal_ac (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) : ∃ tal, ∃ blk : {b // b = A.blocks ∨ b = (eraseState A).blocks},
      (AC.proposal sp (eraseState A) Φ t).1 = { A with
      tallies := List.map (fun q : Tally _ => {q with emittedHead := none}) tal ++ A.tallies
      declarations := A.declarations
      proposalReceipts := A.proposalReceipts
      input := A.input
      blocks := blk.1 } := by
  unfold AC.proposal
  dsimp only
  split
  · exact ⟨[], ⟨_, Or.inr rfl⟩, rfl⟩
  · exact ⟨(AC.walk sp (eraseState A) Φ t true).1.tallies.take 1, ⟨_, Or.inr rfl⟩, rfl⟩

section Seen

variable {ok : Object p.n → Prop}

/-- Seen objects satisfy `ok`, and so do the parts of every queued object. -/
def SeenOk (ok : Object p.n → Prop) (L : Local ep p) : Prop :=
  (∀ o ∈ L.seen, ok o) ∧ ∀ e ∈ L.pending ++ L.inbox, ∀ x ∈ e.1.parts, ok x

theorem seenOk_iff {L : Local ep p} : SeenOk ok L ↔
    (∀ o ∈ L.seen, ok o) ∧ ∀ e ∈ L.pending ++ L.inbox, ∀ x ∈ e.1.parts, ok x := Iff.rfl

end Seen

section Lift

variable {ok : Object p.n → Prop} {G : Time → Prop} {Q : Local ep p → Prop}
  (H : NodeStepOn ok G Q)
include H

omit H in
/-- The lifted invariant between events: `Q`, the node chain and the seen provenance. -/
private def Inv (ok : Object p.n → Prop) (Q : Local ep p → Prop) (L : Local ep p) : Prop :=
  (Q L ∧ AC.NodeChain (sp := params L) L.node) ∧ SeenOk ok L

/-- The lifted invariant inside a guarded event: the clock satisfies the guard. -/
def InvG (ok : Object p.n → Prop) (G : Time → Prop) (Q : Local ep p → Prop)
    (L : Local ep p) : Prop :=
  ((Q L ∧ AC.NodeChain (sp := params L) L.node) ∧ SeenOk ok L) ∧ G L.time

omit H in
theorem invG_iff {L : Local ep p} : InvG ok G Q L ↔
    ((Q L ∧ AC.NodeChain (sp := params L) L.node) ∧ SeenOk ok L) ∧ G L.time := Iff.rfl

/-- A step of handling keeps `Q`. -/
private theorem lift_step {Ok} {L U : Local ep p} {ℓ} (s : LocalStep Ok L U ℓ)
    (h : InvG ok G Q L) : Q U := by
  obtain ⟨⟨⟨hQ, hc⟩, hs, -⟩, hG⟩ := h
  have hc' := nodeChain_inv.step s.any hc
  cases s with
  | receipts r =>
    exact H.keep L _ hc hs hQ rfl rfl ⟨[], _, _, _, ⟨_, .inl rfl⟩, rfl⟩
  | message origin m hm =>
    obtain ⟨o, _, ho, hm', ha, -⟩ := hm.object
    exact H.frame (transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) _ hc' hs
      (H.message L m hc hs hQ hG (.inl ⟨o, hm.seen o ho, hm', ha⟩)) rfl rfl
  | attestation o a => exact H.attestation L a hc hs hQ hG
  | block o ds B d _ _ hB =>
    have hcU := AC.nodeChain_keep (nd' := (declared L d).node) hc rfl rfl
    exact H.frame {L with node := (Goldilocks.Node.onBlock L.key (declared L d).node L.time B).1} _
      hc' hs (H.block (declared L d) B hcU hs
        (H.keep L _ hc hs hQ rfl rfl ⟨[], _, _, _, ⟨_, .inl rfl⟩, rfl⟩) hG hB.binds) rfl rfl
  | _ => exact H.frame L _ hc hs hQ rfl rfl

/-- A step of an own duty keeps `Q` if the guard holds at the time of a tick. -/
private theorem lift_own {L U : Local ep p} {d ℓ} (s : OwnStep L U d ℓ)
    (h : InvG ok G Q L) (ht : ∀ t, d = .tick t → G t) : Q U := by
  obtain ⟨⟨⟨hQ, hc⟩, hs, -⟩, -⟩ := h
  have hc' := nodeChain_inv.own s hc
  cases s with
  | tick t =>
    exact H.frame {L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1} _ hc' hs
      (H.tick L t hc hs hQ (ht t rfl)) rfl rfl
  | proposal =>
    obtain ⟨tal, blk, he⟩ := proposal_ac (params L) L.node.ac
      (eraseFrame (show Frame p.n from Goldilocks.Node.frame L.node)) L.time
    exact H.keep L _ hc hs hQ rfl rfl ⟨tal, _, _, _, blk, he⟩
  | toFG => exact H.keep L _ hc hs hQ rfl rfl ⟨[], _, _, _, ⟨_, .inr rfl⟩, rfl⟩
  | record r => exact H.keep L _ hc hs hQ rfl rfl ⟨[], _, _, _, ⟨_, .inl rfl⟩, rfl⟩
  | offer => exact H.frame L _ hc hs hQ rfl rfl

/-- Handling objects whose parts satisfy `ok` keeps the lifted invariant. -/
theorem invG_inv : LocalInv (ep := ep) (p := p) (fun o _ => ∀ x ∈ o.parts, ok x) (InvG ok G Q) where
  pending h e he := h.1.2.2 e (List.mem_append_left _ he)
  step {L _ _} s h := by
    classical
    refine ⟨⟨⟨lift_step H s h, nodeChain_inv.step s.any h.1.1.2⟩, ?_⟩, by cases s <;> exact h.2⟩
    replace h := h.1.2
    cases s with
    | defer o ds pd ho _ hpd =>
      refine ⟨h.1, fun e he => (List.mem_append.mp he).elim (fun he => ?_)
        fun he => h.2 e (List.mem_append_right _ he)⟩
      rcases (hpd e).mp he with he | rfl
      · exact h.2 e (List.mem_append_left _ he)
      · exact ho
    | drop e =>
      exact ⟨h.1, fun x hx => h.2 x ((List.mem_append.mp hx).elim
        (fun hx => List.mem_append_left _ (List.erase_subset hx)) (List.mem_append_right _))⟩
    | take o ds pd ho _ hpd =>
      exact ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ ho o (Obj.Contains.refl _)) (h.1 x),
        fun x hx => h.2 x ((List.mem_append.mp hx).elim
          (fun hx => List.mem_append_left _ (hpd hx)) (List.mem_append_right _))⟩
    | _ => exact h

/-- The duties at guarded times keep the lifted invariant. -/
private theorem invG_duty (L₀ : Local ep p) :
    LogDutyInv L₀ (fun d => ∀ t, d = .receive t ∨ d = .tick t → G t)
      (fun o _ => ∀ x ∈ o.parts, ok x) fun L _ => InvG ok G Q L where
  step := (invG_inv H).step
  pending := (invG_inv H).pending
  own s hd h :=
    ⟨⟨⟨lift_own H s h fun t ht => hd t (.inr ht), nodeChain_inv.own s h.1.1.2⟩,
      by cases s <;> exact h.1.2⟩, by cases s <;> exact h.2⟩
  start {L _} t hd h := ⟨⟨⟨H.frame L _ h.1.1.2 h.1.2.1 h.1.1.1 rfl rfl, h.1.1.2⟩, h.1.2.1,
    fun e he => h.1.2.2 e (List.mem_append_left _ (by simpa using he))⟩, hd t (.inl rfl)⟩
  drain {L _} h := ⟨⟨⟨H.frame L _ h.1.1.2 h.1.2.1 h.1.1.1 rfl rfl, h.1.1.2⟩, h.1.2⟩, h.2⟩
  inbox h e he x hx _ hy :=
    h.1.2.2 e (List.mem_append_right _ he) _ (Obj.Contains.trans hx hy)

theorem invAct {L : Local ep p} (h : InvG ok G Q L) (d : Duty)
    (hd : ∀ t, d = .receive t ∨ d = .tick t → G t) : InvG ok G Q (Family.act L d).1 :=
  CallLog.actLog_state L d ▸ (invG_duty H L).act (ℓ := []) h hd

end Lift

/-- The run's communicated parts. -/
private def RunOk {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (x : Object (Fintype.card V)) : Prop :=
  ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts

open CallLog in
/-- Inside event `i`, the lifted invariant holds as long as what was released is what the event
releases. -/
private theorem invG_event {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
    {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop} {v : V}
    (H : NodeStepOn (RunOk r) G Q) {i : Nat} {τ : Time}
    (hs : r.2.SendsAt v i τ) (nd₀ : EngineNode ep r.1) :
    EventInd r.2 v (fun d => ∀ t, d = .receive t ∨ d = .tick t → G t) nd₀ fun nd R _ _ =>
      R ⊆ r.2.releasesAt i → InvG (RunOk r) G Q nd.st where
  record nd R _ c _ d h hR := by
    have hc : c ∈ r.2.releasesAt i := hR (List.mem_append_right _ List.mem_cons_self)
    rw (config := {transparency := .default}) [recordOwnLog_state]
    exact (invG_inv H).recordOwn (h fun _ hx => hR (List.mem_append_left _ hx))
      fun x hx => ⟨v, τ, c, .inl ⟨i, hs, hc⟩, hx⟩
  skip _ _ _ _ _ _ h := h
  act nd _ _ d hd h hR := by
    rw (config := {transparency := .default}) [actLog_state]
    exact invAct H (h hR) d hd
  gossip _ _ _ _ h := h

/-- The node of a tick after the clock update. -/
private theorem invG_clock {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
    {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (RunOk r) G Q) {L : Local ep (pubOf r.1)}
    (h : Inv (RunOk r) Q L) {t : Time} (hG : G t) (tx) :
    InvG (RunOk r) G Q ((protoOf (epbsFamily ep) r.1).clock L t tx) :=
  ⟨⟨⟨H.keep L _ h.1.2 h.2.1 h.1.1 rfl rfl ⟨[], _, _, _, ⟨_, .inl rfl⟩, rfl⟩,
    AC.nodeChain_keep h.1.2 rfl rfl⟩, h.2⟩, hG⟩

/-- The node of a delivery that has queued the object. -/
private theorem inv_queued {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
    {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop} {v : V}
    (H : NodeStepOn (RunOk r) G Q) {L : Local ep (pubOf r.1)}
    (h : Inv (RunOk r) Q L) {i : Nat} {o : (protoOf (epbsFamily ep) r.1).Object} {t : Time}
    (he : r.2.events[i]? = some (.deliver v o t)) :
    Inv (RunOk r) Q ((protoOf (epbsFamily ep) r.1).process L o (digests r.2.hash o)) := by
  refine ⟨⟨H.frame L _ h.1.2 h.2.1 h.1.1 rfl rfl, h.1.2⟩, h.2.1, fun e he' => ?_⟩
  rcases List.mem_append.mp he' with he' | he'
  · exact h.2.2 e (List.mem_append_left _ he')
  rcases List.mem_append.mp he' with he' | he'
  · exact h.2.2 e (List.mem_append_right _ he')
  · obtain rfl := List.mem_singleton.mp he'
    exact fun x hx => ⟨v, t, o, .inr ⟨i, he⟩, hx⟩

open CallLog in
/-- An awake tick carries the lifted invariant from its clocked start to its end. -/
private theorem inv_tick {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
    {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop} {v : V}
    (H : NodeStepOn (RunOk r) G Q) {i : Nat} {t : Time}
    (he : r.2.events[i]? = some (.tick v t)) (hG : G t)
    (h : Inv (RunOk r) Q (r.2.stateBefore i v).st) :
    Inv (RunOk r) Q (r.2.tick (r.2.stateBefore i v) v t).1.st := by
  have h₀ := invG_clock H h hG (mempool r.2.inbox v t)
  rw [← tickLog_state]
  by_cases hw : r.1.awake v t = true
  · refine ((invG_event H (.inl he) _).tick hw (fun d hd u hu =>
      duty_time (.inl hd) hu ▸ hG) (fun _ => h₀) fun x hx => ?_).1
    simp only [Run.releasesAt, he]
    exact congrArg Prod.snd (tickLog_state r.2 _ v t) ▸ hx
  · rw [tickLog_of_asleep hw]
    exact h₀.1

open CallLog in
/-- One node event carries the lifted invariant, by what a delivery to the node does. -/
private theorem inv_next {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
    {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop} {v : V}
    (H : NodeStepOn (RunOk r) G Q) (i : Nat)
    (hTi : ∀ t, r.2.events[i]? = some (.tick v t) → G t)
    (deliver : ∀ o t, r.2.events[i]? = some (.deliver v o t) →
      Inv (RunOk r) Q (r.2.deliver (r.2.stateBefore i v) v o t).1.st)
    (hR : ∀ t, r.2.events[i]? = some (.restart v t) → ∀ (L : Local ep (pubOf r.1))
      (k : Fin (pubOf r.1).n), AC.NodeChain L.node → (∀ o ∈ L.seen, RunOk r o) → Q L →
      Q { L with
        time := t
        pending := []
        inbox := []
        outbox := []
        atTick := false
        node := (Goldilocks.Node.restart k L.node t).1 })
    (ih : Inv (RunOk r) Q (Reads.atCut r v i)) : Inv (RunOk r) Q (Reads.atCut r v (i + 1)) := by
  refine next_cut_cases (r := r) (y := v) (k := i) (I := fun L _ => Inv (RunOk r) Q L) ih
    (fun t he => ?_) (fun o t he => ?_) fun t he => ?_
  · rw [tickLog_state]
    exact inv_tick H he (hTi t he) ih
  · rw [deliverLog_state]
    exact deliver o t he
  · exact ⟨⟨hR t he _ (r.2.ownKey v) ih.1.2 ih.2.1 ih.1.1, AC.nodeChain_acCall ih.1.2 _ _ _⟩,
      ih.2.1, List.forall_mem_nil _⟩

open CallLog in
/-- What a delivery releases, as its log has it. -/
private theorem deliverLog_releases {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} {v : V} {i : Nat}
    {o : (protoOf (epbsFamily ep) r.1).Object} {t : Time}
    (he : r.2.events[i]? = some (.deliver v o t)) :
    (deliverLog r.2 (r.2.stateBefore i v) v o t).1.2 ⊆ r.2.releasesAt i := by
  simp only [Run.releasesAt, he]
  exact fun x hx => congrArg Prod.snd (deliverLog_state r.2 _ v o t) ▸ hx

open CallLog in
/-- One node event carries the lifted invariant. -/
private theorem inv_succ {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
    {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop} {v : V}
    (H : NodeStepOn (RunOk r) G Q) (i : Nat)
    (hTi : ∀ e, r.2.events[i]? = some e → e.node = v → e.phase ≠ 0 →
      G e.time ∧ G (Reads.atCut r v i).time)
    (hR : ∀ t, r.2.events[i]? = some (.restart v t) → ∀ (L : Local ep (pubOf r.1))
      (k : Fin (pubOf r.1).n), AC.NodeChain L.node → (∀ o ∈ L.seen, RunOk r o) → Q L →
      Q { L with
        time := t
        pending := []
        inbox := []
        outbox := []
        atTick := false
        node := (Goldilocks.Node.restart k L.node t).1 })
    (ih : Inv (RunOk r) Q (Reads.atCut r v i)) : Inv (RunOk r) Q (Reads.atCut r v (i + 1)) := by
  refine inv_next H i (fun t he => (hTi _ he rfl (by simp [Event.phase])).1)
    (fun o t he => ?_) hR ih
  have hG := hTi _ he rfl (by simp [Event.phase])
  rw [← deliverLog_state]
  exact ((invG_event H (.inr ⟨o, he⟩) _).deliver (fun d hd u hu => duty_time (.inr hd) hu ▸ hG.1)
    (fun _ => ⟨inv_queued H ih he, hG.2⟩) (deliverLog_releases he)).1

open CallLog in
/-- One node event carries the lifted invariant, with the guard only at the event's time: a
delivery processes its object at the receive duty, after the clock is set. -/
private theorem inv_succ_exact {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
    {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop} {v : V}
    (hv : (epbsSystem ep V).Valid r) (H : NodeStepOn (RunOk r) G Q)
    (i : Nat) (hTi : ∀ e, r.2.events[i]? = some e → e.node = v → G e.time)
    (hnr : ∀ t, r.2.events[i]? ≠ some (.restart v t))
    (ih : Inv (RunOk r) Q (Reads.atCut r v i)) : Inv (RunOk r) Q (Reads.atCut r v (i + 1)) := by
  refine inv_next H i (fun t he => hTi _ he rfl) (fun o t he => ?_)
    (fun t h => absurd h (hnr t)) ih
  have hG : G t := hTi _ he rfl
  have hq := inv_queued H ih he
  have hE := invG_event H (.inr ⟨o, he⟩) (r.2.stateBefore i v)
  let start : EngineNode ep r.1 := ⟨(protoOf (epbsFamily ep) r.1).process (r.2.stateBefore i v).st o
    (digests r.2.hash o), (r.2.stateBefore i v).seen ++ [o]⟩
  have hsel : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role (.receive t)) := by
    change r.2.ownKey v ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from
      (show r.2.ExecutionValid from hv).selValid .localDuty]
    exact Finset.mem_univ _
  have h₁ : (dutyStepLog r.2 v start (.receive t)).1.2 ⊆ r.2.releasesAt i →
      InvG (RunOk r) G Q (dutyStepLog r.2 v start (.receive t)).1.1.st := by
    unfold dutyStepLog
    dsimp only
    rw [ite_eq_left hsel]
    refine hE.releaseAll _ _ ⟨_, start.seen⟩ [] [] fun _ => ?_
    rw (config := {transparency := .default}) [actLog_state]
    exact invAct H (L := {start.st with time := t})
      ⟨⟨⟨H.frame _ _ hq.1.2 hq.2.1 hq.1.1 rfl rfl, hq.1.2⟩, hq.2⟩, hG⟩ (.receive t)
      (by rintro u (hu | hu) <;> cases hu; exact hG)
  have h₂ : (deliverLog r.2 (r.2.stateBefore i v) v o t).1.2 ⊆ r.2.releasesAt i →
      InvG (RunOk r) G Q (deliverLog r.2 (r.2.stateBefore i v) v o t).1.1.st := by
    unfold deliverLog
    exact hE.releaseAll none _ _ _ [] (hE.duties [.release] (by simp) ((_, _), _) h₁)
  rw [← deliverLog_state]
  exact (h₂ (deliverLog_releases he)).1

/-- The lifted invariant at every cut. -/
private theorem inv_atCut {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
    {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop} {v : V}
    (H : NodeLiftOn (RunOk r) G Q) (i : Nat)
    (hT : ∀ j < i, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      G e.time ∧ G (Reads.atCut r v j).time) :
    Inv (RunOk r) Q (Reads.atCut r v i) := by
  induction i with
  | zero =>
    exact ⟨⟨H.init (r.2.ownKey v) (r.2.holds v), AC.nodeChain_init _ rfl⟩, List.forall_mem_nil _,
      List.forall_mem_nil _⟩
  | succ i ih =>
    exact inv_succ H.toStep i (hT i (Nat.lt_succ_self i)) (fun t _ L k => H.restart L k t)
      (ih fun j hj => hT j (Nat.lt_succ_of_lt hj))

/-- **The guarded lift through node events.** A node invariant `Q` liftable while `G` holds, with
`ok` "a part of an object released or received in the run", holds, together with the node chain,
at cut `i` of node `v` when `G` holds at the time of every tick and delivery of `v` before the
cut and at the node's clock just before it. -/
theorem nodeLiftOn_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeLiftOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q)
    (v : V) (i : Nat)
    (hT : ∀ j < i, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      G e.time ∧ G (Reads.atCut r v j).time) :
    Q (Reads.atCut r v i) ∧
      AC.NodeChain (sp := params (Reads.atCut r v i)) (Reads.atCut r v i).node :=
  (inv_atCut H i hT).1

/-- **The lift through node events.** A node invariant `Q` liftable through node events, with
`ok` "a part of an object released or received in the run", holds, together with the node chain,
at every cut of every node of a run. -/
theorem nodeLift_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeLift (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts) Q)
    (v : V) (i : Nat) :
    Q (Reads.atCut r v i) ∧
      AC.NodeChain (sp := params (Reads.atCut r v i)) (Reads.atCut r v i).node :=
  nodeLiftOn_atCut r (H.on fun _ => True) v i fun _ _ _ _ _ _ => ⟨trivial, trivial⟩

/-- `NodeChain` itself lifts, with the trivial invariant. -/
theorem nodeLift_true (ok : Object p.n → Prop) : NodeLift (ep := ep) ok (fun _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩

/-- Every seen or queued object of a node is communicated in the run. -/
private theorem seenOk_atCut {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (v : V) (i : Nat) : SeenOk (RunOk r) (Reads.atCut r v i) :=
  (inv_atCut ((nodeLift_true _).on fun _ => True) i fun _ _ _ _ _ _ => ⟨trivial, trivial⟩).2

/-- **The node chain at every cut.** Every node of an ePBS run has, at every event cut, a
reachable FG store with bound parent edges, lock targets named by held blocks, and the lock chain
in its erased frame. -/
theorem nodeChain_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    AC.NodeChain (sp := params (Reads.atCut r v i)) (Reads.atCut r v i).node :=
  (nodeLift_atCut r (Q := fun _ => True) (nodeLift_true _) v i).2

/-- **The erased frame at every cut is anchored, finite, root-injective and rooted**, and the
node's locks form a chain in it. -/
theorem frame_wellFormed_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    let L := Reads.atCut r v i
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    Φ.tree.Finite ∧ Set.InjOn (fun B : Beacon (params L).n => B.root) Φ.tree ∧ Φ.F ∈ Φ.tree ∧
      (∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y) ∧
      AC.LockChain Φ L.node.ac := by
  intro L Φ
  obtain ⟨hr, hb, -, hc⟩ := AC.nodeChain_iff.mp (nodeChain_atCut r v i)
  exact ⟨AC.erase_finite hr, AC.erase_injOn hr, AC.erase_F_mem hr, AC.erase_anchored hb, hc⟩

/-- **The guarded lift between two cuts.** A node invariant `Q` carried by every engine step under
the guard `G` (`NodeStepOn`), with `ok` "a part of an object released or received in the run",
holds at cut `i` of node `v` once it holds at an earlier cut `i₀`, when `G` holds at the time of
every event of `v` in between and none of them is a restart of `v`. This is the event walk
(ticks and deliveries through every duty, own record and release) for invariants that start in
the middle of a run. -/
theorem nodeStepOn_between {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) {G : Time → Prop}
    {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q)
    (v : V) {i₀ i : Nat} (hle : i₀ ≤ i) (hQ : Q (Reads.atCut r v i₀))
    (hT : ∀ j, i₀ ≤ j → j < i → ∀ e, r.2.events[j]? = some e → e.node = v → G e.time)
    (hno : ∀ j, i₀ ≤ j → j < i → ∀ w, r.2.events[j]? ≠ some (.restart v w)) :
    Q (Reads.atCut r v i) := by
  suffices h : Inv (RunOk r) Q (Reads.atCut r v i) from h.1.1
  induction i, hle using Nat.le_induction with
  | base => exact ⟨⟨hQ, nodeChain_atCut r v i₀⟩, seenOk_atCut r v i₀⟩
  | succ i hi ih =>
    exact inv_succ_exact hv H i (hT i hi (Nat.lt_succ_self i)) (hno i hi (Nat.lt_succ_self i))
      (ih (fun j h1 h2 => hT j h1 (h2.trans (Nat.lt_succ_self i)))
        fun j h1 h2 => hno j h1 (h2.trans (Nat.lt_succ_self i)))

/-- **One node event under a step lift.** The step fields carry `Q` from cut `i` of `v` to cut
`i + 1` when event `i` is not a restart of `v` and `G` holds at the time of event `i` (if it is a
tick or delivery of `v`) and at the node's clock at cut `i`. With `Q` a relation to the state at
cut `i`, this is a one-event analysis. -/
theorem nodeStepOn_succ {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q) (v : V) (i : Nat)
    (hTi : ∀ e, r.2.events[i]? = some e → e.node = v → e.phase ≠ 0 →
      G e.time ∧ G (Reads.atCut r v i).time)
    (hnr : ∀ t, r.2.events[i]? ≠ some (.restart v t))
    (hQ : Q (Reads.atCut r v i)) : Q (Reads.atCut r v (i + 1)) :=
  (inv_succ H i hTi (fun t h => absurd h (hnr t))
    ⟨⟨hQ, nodeChain_atCut r v i⟩, seenOk_atCut r v i⟩).1.1

/-- The node of `v` after the duties `pre` of its tick at `t` at event `j`, from the post-clock
node. With `pre` the duties before `.attest`, this is the state the attestation reads
(`released_fg_attest`). -/
noncomputable def tickPre {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (v : V) (j : Nat) (t : Time) (pre : List Duty) :
    Model.Node (protoOf (epbsFamily ep) r.1) × List (protoOf (epbsFamily ep) r.1).Object :=
  r.2.runDuties v ⟨(protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j v).st t
    (mempool r.2.inbox v t), (r.2.stateBefore j v).seen⟩ pre

theorem tickPre_eq {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (v : V) (j : Nat) (t : Time) (pre : List Duty) :
    tickPre r v j t pre = r.2.runDuties v ⟨(protoOf (epbsFamily ep) r.1).clock
      (r.2.stateBefore j v).st t (mempool r.2.inbox v t), (r.2.stateBefore j v).seen⟩ pre := by
  rfl

/-- The node before a tick's duties is the node at the cut, with the clock's transaction input. -/
theorem tickPre_nil {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)
    (v : V) (j : Nat) (t : Time) :
    (tickPre r v j t []).1.st.key = (Reads.atCut r v j).key ∧
      ∃ inp, (tickPre r v j t []).1.st.node =
        {(Reads.atCut r v j).node with ac := {(Reads.atCut r v j).node.ac with input := inp}} :=
  ⟨rfl, _, rfl⟩


/-- What a duty prefix of an awake tick, the rest of its duties and its gossip release, the tick
releases. -/
private theorem tickPre_releases {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true)
    {pre post : List Duty} (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ post) :
    (∀ o ∈ (tickPre r v j t pre).2, o ∈ r.2.releasesAt j) ∧
    (∀ o ∈ (r.2.runDuties v (tickPre r v j t pre).1 post).2, o ∈ r.2.releasesAt j) ∧
    ∀ o ∈ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v)
      (r.2.runDuties v (tickPre r v j t pre).1 post).1
      (gossipCandidates (protoOf (epbsFamily ep) r.1)
        (r.2.runDuties v (tickPre r v j t pre).1 post).1.st t)).2, o ∈ r.2.releasesAt j := by
  have hrel : r.2.releasesAt j = (r.2.tick (r.2.stateBefore j v) v t).2 := by
    simp only [Run.releasesAt, he]
  rw [hrel]
  rw (config := {transparency := .default})
    [r.2.tick_of_awake _ v t hw, hds, r.2.runDuties_append]
  exact ⟨fun o ho => List.mem_append_left _ (List.mem_append_left _ ho),
    fun o ho => List.mem_append_left _ (List.mem_append_right _ ho),
    fun o ho => List.mem_append_right _ ho⟩

open CallLog in
/-- The lifted invariant from a duty prefix of a tick through further duties `ds`, whose releases
the event releases. -/
private theorem inv_duties {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
    {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop} {v : V} (H : NodeStepOn (RunOk r) G Q)
    {j : Nat} {t : Time} (he : r.2.events[j]? = some (.tick v t)) (hG : G t) (ds : List Duty)
    (hds : ∀ d ∈ ds, d ∈ (protoOf (epbsFamily ep) r.1).duties t)
    (nd : Model.Node (protoOf (epbsFamily ep) r.1))
    (hrel : ∀ o ∈ (r.2.runDuties v nd ds).2, o ∈ r.2.releasesAt j)
    (h : InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q nd.st) :
    InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q (r.2.runDuties v nd ds).1.st := by
  have hE := invG_event (H.mono (G' := fun τ => G τ ∧ τ = t) fun _ h => h.1) (.inl he) nd
  rw [← runDutiesLog_state] at hrel ⊢
  exact hE.duties ds (fun d hd u hu => by
    obtain rfl := duty_time (.inl (hds d hd)) hu
    exact ⟨hG, rfl⟩) ((nd, []), []) (fun _ => h) hrel

/-- The lifted invariant at a duty prefix of a tick, with the clock at the tick's time. -/
private theorem inv_tickPre {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (RunOk r) G Q) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true) (hG : G t)
    {pre post : List Duty} (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ post)
    (hQ : Q (Reads.atCut r v j)) :
    InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q (tickPre r v j t pre).1.st :=
  inv_duties H he hG pre (fun _ hd => hds ▸ List.mem_append_left _ hd) _
    (tickPre_releases r v he hw hds).1
    (invG_clock (H.mono fun _ h => h.1) ⟨⟨hQ, nodeChain_atCut r v j⟩, seenOk_atCut r v j⟩
      ⟨hG, rfl⟩ _)

open CallLog in
/-- The lifted invariant from a duty prefix of a tick to the cut after the tick. -/
private theorem inv_tickPost {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (RunOk r) G Q) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true) (hG : G t)
    {pre post : List Duty} (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ post)
    (h : InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q (tickPre r v j t pre).1.st) :
    Q (Reads.atCut r v (j + 1)) := by
  obtain ⟨-, hrel₁, hrel₂⟩ := tickPre_releases r v he hw hds
  have hpost := inv_duties H he hG post (fun _ hd => hds ▸ List.mem_append_right _ hd) _ hrel₁ h
  have hE := invG_event (H.mono (G' := fun τ => G τ ∧ τ = t) fun _ h => h.1) (.inl he)
    (r.2.runDuties v (tickPre r v j t pre).1 post).1
  unfold Reads.atCut
  rw [r.2.stateBefore_succ he]
  simp only [Run.step, Function.update_self]
  rw (config := {transparency := .default})
    [r.2.tick_of_awake _ v t hw, hds, r.2.runDuties_append]
  dsimp only
  rw [← releaseAllLog_state r.2 v none] at hrel₂ ⊢
  exact (hE.releaseAll none _ _ [] [] (fun _ => hpost) hrel₂).1.1.1

/-- **A step lift at the duty prefix of a tick.** `Q` at cut `j` of `v`, with `G` at the time `t`
of `v`'s awake tick at event `j`, holds after any prefix `pre` of the tick's duties, together
with the node chain; the clock there is `t`. -/
theorem nodeStepOn_tickPre {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true) (hG : G t)
    {pre post : List Duty} (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ post)
    (hQ : Q (Reads.atCut r v j)) :
    let L := (tickPre r v j t pre).1.st
    Q L ∧ AC.NodeChain (sp := params L) L.node ∧ L.time = t :=
  have h := inv_tickPre r H v he hw hG hds hQ
  ⟨h.1.1.1, h.1.1.2, h.2.2⟩


/-- **A step lift from the duty prefix of a tick to the end of the tick.** `Q` at the node after
the duties `pre` of `v`'s awake tick at event `j` (with `G` at its time `t`) holds at cut
`j + 1`. With `Q` a relation to the prefix state, this carries it to the end of the event. -/
theorem nodeStepOn_tickPost {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) {G : Time → Prop} {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true) (hG : G t)
    {pre post : List Duty} (hds : (protoOf (epbsFamily ep) r.1).duties t = pre ++ post)
    (hQ : Q (tickPre r v j t pre).1.st) : Q (Reads.atCut r v (j + 1)) := by
  have h0 := inv_tickPre r ((nodeLift_true _).on G).toStep v he hw hG hds trivial
  exact inv_tickPost r H v he hw hG hds ⟨⟨⟨hQ, h0.1.1.2⟩, h0.1.2⟩, h0.2⟩

/-- **A step lift from the tick's own AC call to the end of the tick.** `Q` after the AC tick
call on the post-clock node of `v`'s awake tick at event `j` (the first duty) holds at cut
`j + 1`: the call's releases and the remaining duties are steps of the lift. -/
theorem nodeStepOn_tickCall {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) {G : Time → Prop}
    {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true) (hG : G t)
    (hQ : let L := (tickPre r v j t []).1.st
      Q { L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1 }) :
    Q (Reads.atCut r v (j + 1)) := by
  obtain ⟨post, hds⟩ : ∃ post, (protoOf (epbsFamily ep) r.1).duties t = [.tick t] ++ post :=
    ⟨_, rfl⟩
  have h0 := inv_tickPre r ((nodeLift_true _).on G).toStep v he hw hG (pre := [])
    (post := _) rfl trivial
  have H' := H.mono (G' := fun τ => G τ ∧ τ = t) fun _ h => h.1
  let L := (tickPre r v j t []).1.st
  have hc := AC.nodeChain_acCall h0.1.1.2 L.key t .tick
  have hA : InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q (Family.act L (.tick t)).1 :=
    ⟨⟨⟨H'.frame {L with node := (Goldilocks.Node.acCall L.key L.node t .tick).1} _ hc h0.1.2.1 hQ
      rfl rfl, hc⟩, h0.1.2⟩, h0.2⟩
  have hrel := (tickPre_releases r v he hw (pre := [.tick t]) hds).1
  have hsel : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role (.tick t)) := by
    change r.2.ownKey v ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from
      (show r.2.ExecutionValid from hv).selValid .localDuty]
    exact Finset.mem_univ _
  have hpre : InvG (RunOk r) (fun τ => G τ ∧ τ = t) Q (tickPre r v j t [.tick t]).1.st := by
    rw [tickPre_eq] at hrel ⊢
    rw (config := {transparency := .default}) [r.2.runDuties_cons, r.2.dutyStep_eq,
      ite_eq_left hsel] at hrel ⊢
    rw [← CallLog.releaseAllLog_state r.2 v none] at hrel ⊢
    exact (invG_event H' (.inl he) (tickPre r v j t []).1).releaseAll none _ _ [] [] (fun _ => hA)
      fun x hx => hrel x (List.mem_append_left _ hx)
  exact inv_tickPost r H v he hw hG hds hpre

/-- **One node event under a step lift, guarded at the event's time only.** As
`nodeStepOn_succ`, but `G` is required only at the time of event `i` (a tick or delivery of
`v`): in a valid run every node call of the event happens at that time. With `G τ := τ = t` this
pins the clock of every call to the event's time. -/
theorem nodeStepOn_succ_exact {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) {G : Time → Prop}
    {Q : Local ep (pubOf r.1) → Prop}
    (H : NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      G Q) (v : V) (i : Nat) (hTi : ∀ e, r.2.events[i]? = some e → e.node = v → G e.time)
    (hnr : ∀ t, r.2.events[i]? ≠ some (.restart v t))
    (hQ : Q (Reads.atCut r v i)) : Q (Reads.atCut r v (i + 1)) :=
  (inv_succ_exact hv H i hTi hnr ⟨⟨hQ, nodeChain_atCut r v i⟩, seenOk_atCut r v i⟩).1.1

end Family

end Consensus.EpbsGoldilocks

end
