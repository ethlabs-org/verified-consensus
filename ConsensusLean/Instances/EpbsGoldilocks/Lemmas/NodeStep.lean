module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Lemmas.Model.NodeInduction

public section

/-! # The steps of an ePBS node

Whatever a node processes, and in whatever order, its finality store, available-chain state and
signing record change only by the steps of `NodeStep`: an AC call, a block that it admits, an
attestation, or a write to one of three AC fields that no call makes. An invariant of these three
that every step keeps (`NodeInv`) holds at every cut of a run (`NodeInv.atCut`) and at every state
inside an event (`NodeInv.reach`).

A proof that uses `NodeInv` does not mention the handlers (`ingest`, `retry`, `recordOwn`, `act`),
so it does not depend on how a node queues, relays, retries or records objects. -/

namespace Consensus.EpbsGoldilocks

open Family Wire

variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n}

/-- The part of an ePBS node that its steps change: finality store, AC state, signing record. -/
abbrev NodeSt (ep : EpbsParams) (p : Model.Public) (hn : 0 < p.n) :=
  Goldilocks.NodeState (epbsAC (clock ep p hn))

/-- What a node checked of a block `B` before it passes it to its store: the block is new, its slot
is its bid's slot, it carries no payment evidence, its attestations are well formed, and its parent
is held. If `B` binds the parent's payload, that payload is ready. -/
structure Admits (st : NodeSt ep p hn) (B : Beacon p.n) : Prop where
  fresh : st.fg.blocks B.root = none
  slot : B.slot = B.acPayload.bid.slot
  erased : eraseBlock B = B
  atts : ∀ a ∈ B.fgPayload, a.WellFormed
  parent : ∃ ρ P, B.parent = some ρ ∧ st.fg.blocks ρ = some P ∧
    (B.acPayload.parentPayload = none ∨
      B.acPayload.parentPayload = some P.acPayload.bid.digest) ∧
    (B.acPayload.parentPayload = some P.acPayload.bid.digest →
      ReadyPayload P st.ac.holds st.ac.sampled id)

/-- The declaration that a node installs with a block: the previous slot's entries of its header. -/
def declOf {n : Nat} (B : Beacon n) : Declaration n Node :=
  ⟨B.acPayload.heads.held.filter fun v => v.slot + 1 = B.slot,
    B.acPayload.heads.support ∩ B.acPayload.heads.held.filter fun v => v.slot + 1 = B.slot⟩

theorem declOf_eq {n : Nat} (B : Beacon n) : declOf B =
    ⟨B.acPayload.heads.held.filter fun v => v.slot + 1 = B.slot,
      B.acPayload.heads.support ∩ B.acPayload.heads.held.filter fun v => v.slot + 1 = B.slot⟩ := by
  rfl

theorem declOf_erase {n : Nat} (B : Beacon n) : declOf (eraseBlock B) = declOf B := by rfl

open Classical in
/-- **One step of node `k`.** -/
inductive NodeStep (k : Fin p.n) : NodeSt ep p hn → NodeSt ep p hn → Prop
  /-- An AC call other than a block's. -/
  | call (st t) (c : (epbsAC (clock ep p hn)).Call) (hc : ∀ B, c ≠ .block B) :
      NodeStep k st (Goldilocks.Node.acCall k st t c).1
  /-- An admitted block, whose declaration is installed first. -/
  | block (st t) (B : Beacon p.n) (hB : Admits st B) :
      NodeStep k st (Goldilocks.Node.onBlock k {st with ac := {st.ac with
        declarations := Function.update st.ac.declarations B.root (declOf B)}} t B).1
  | attestation (st) (a : Goldilocks.FG.Att p.n) :
      NodeStep k st {st with fg := st.fg.onAttestation a}
  /-- Proposal receipts are noted without a call. -/
  | receipts (st) (r : List (Nat × Nat)) :
      NodeStep k st {st with ac := {st.ac with proposalReceipts := r}}
  /-- The engine supplies the transactions of the next proposal. -/
  | input (st) (x : Nat) : NodeStep k st {st with ac := {st.ac with input := x}}
  | record (st) (r : Goldilocks.FG.Record) : NodeStep k st {st with record := r}

/-- `I` is kept by every step of node `k`. -/
abbrev NodeInv (k : Fin p.n) (I : NodeSt ep p hn → Prop) : Prop :=
  ∀ st st', NodeStep k st st' → I st → I st'

namespace NodeInv

/-- `I` at the node state of `L`, whose key is `k`. -/
private def At (k : Fin p.n) (I : NodeSt ep p hn → Prop) (L : Local ep p) : Prop :=
  L.key = k ∧ I L.node

variable {k : Fin p.n} {I : NodeSt ep p hn → Prop}

private theorem ingest (h : NodeInv k I) {L : Local ep p} (hL : At k I L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : At k I (Family.ingest L o ds) := by
  obtain ⟨rfl, hI⟩ := hL
  refine ingest_ind (Q := fun U => U.key = L.key ∧ I U.node) ⟨rfl, hI⟩
    (fun _ _ _ _ _ => ⟨rfl, hI⟩) (fun _ _ => ⟨rfl, hI⟩)
    (fun _ m _ _ _ _ => ⟨rfl, h _ _ (.call L.node L.time (.message m) nofun) hI⟩)
    (fun _ a _ _ _ _ _ => ⟨rfl, h _ _ (.attestation L.node a) hI⟩)
    (fun hp B d hc _ _ _ => ⟨rfl, ?_⟩)
  obtain ⟨i, x, s, dg, hi, ha, -, rfl, hfresh, hs, hs', ⟨P, env, hP, hbind, hE, hcar, hb⟩, hatt,
    rfl⟩ := hc
  have hB : Admits (hn := hn) L.node (i.beacon ep.genesisRoot dg x) :=
    ⟨hfresh, hs.trans hs'.symm, rfl, hatt, _, P, rfl, hP, hbind, fun he => by
      by_contra hr
      exact hp.ready ⟨i, x, s, env, hi, ha, hE, hcar, by rw [hP]; exact ⟨hb, he, hr⟩⟩⟩
  subst hs
  exact h _ _ (.block L.node L.time _ hB) hI

private theorem release {L : Local ep p} (hL : At k I L) : At k I (Family.release L) := by
  unfold At
  rw [(release_fields L).1, release_node]
  exact hL

private theorem retry (h : NodeInv k I) (n : Nat) {L : Local ep p} (hL : At k I L) :
    At k I (Family.retry n L) :=
  retry_ind (Q := At k I) (fun _ _ _ hU => hU) (fun _ o ds hU => h.ingest hU o ds)
    (fun _ hU => release hU) n hL

private theorem note (h : NodeInv k I) {L : Local ep p} (hL : At k I L) (os : List (Object p.n))
    (ds : List (Item p.n × Nat)) : At k I (noteProposals L os ds) :=
  ⟨hL.1, h _ _ (.receipts L.node _) hL.2⟩

private theorem process (h : NodeInv k I) {L : Local ep p} (hL : At k I L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : At k I (Family.process L o ds) := by
  unfold Family.process
  exact List.foldlRecOn (motive := At k I) _ _ (h.note hL o.parts ds)
    fun _ hU x _ => h.retry _ (release (h.ingest hU x ds))

private theorem recordOwn (h : NodeInv k I) {L : Local ep p} (hL : At k I L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : At k I (Family.recordOwn L o ds) :=
  recordOwn_ind (h.ingest (h.note hL [o] ds) o ds) (fun _ hU => release hU)
    (fun n _ hU => h.retry n hU)
    fun U e _ _ _ hU => by
      obtain ⟨rfl, hU⟩ := hU
      exact ⟨rfl, h _ _ (.call U.node U.time (.message (.observation ⟨e.slot, e.root, e.payload⟩))
        nofun) hU⟩

private theorem act (h : NodeInv k I) {L : Local ep p} (hL : At k I L) (d : Duty) :
    At k I (Family.act L d).1 := by
  classical
  obtain ⟨rfl, hI⟩ := hL
  cases d with
  | retry => exact h.retry L.pending.length ⟨rfl, hI⟩
  | receive t =>
    exact List.foldlRecOn (motive := At L.key I) L.inbox _
      (show At L.key I {L with time := t, inbox := []} from ⟨rfl, hI⟩)
      fun _ hU e _ => h.process hU e.1 e.2
  | tick t => exact ⟨rfl, h _ _ (.call L.node t .tick nofun) hI⟩
  | propose s =>
    have := h _ _ (.call L.node L.time .proposal nofun) hI
    simp only [Family.act]
    split <;> exact ⟨rfl, this⟩
  | offer s => simp only [Family.act]; split <;> exact ⟨rfl, hI⟩
  | release => exact release ⟨rfl, hI⟩
  | attest =>
    have := h _ _ (.call L.node L.time .toFG nofun) hI
    simp only [Family.act]
    split
    · exact ⟨rfl, hI⟩
    split
    · exact ⟨rfl, this⟩
    split
    · exact ⟨rfl, this⟩
    · exact ⟨rfl, h _ _ (.record _ _) this⟩

/-- **An invariant holds inside an event**: at any state reached from `L₀` by duties, records of
own objects and clock updates. -/
theorem reach {L₀ L : Local ep p} (h : NodeInv (hn := hn) L₀.key I)
    (hr : ∀ Q : Local ep p → Prop, (∀ U d, Q U → Q (Family.act U d).1) →
      (∀ U o ds, Q U → Q (Family.recordOwn U o ds)) →
      (∀ U u tx, Q U → Q (((epbsFamily ep) p).clock U u tx)) → Q L₀ → Q L)
    (h₀ : I L₀.node) : I L.node :=
  (hr (At L₀.key I) (fun _ d hU => h.act hU d) (fun _ o ds hU => h.recordOwn hU o ds)
    (fun U _ _ hU => ⟨hU.1, h _ _ (.input U.node _) hU.2⟩) ⟨rfl, h₀⟩).2

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **An invariant that holds at the start of a node holds at every cut of a run.** -/
theorem stateBefore {rho : Model.Run (epbsFamily ep) E} {v : V}
    {hn : 0 < (Model.pubOf E).n} {I : NodeSt ep (Model.pubOf E) hn → Prop}
    (h : NodeInv (rho.ownKey v) I)
    (init : ∀ own, I (Family.init ep (Model.pubOf E) (rho.ownKey v) own).node) (i : Nat) :
    I (rho.stateBefore i v).st.node := by
  let A : Local ep (Model.pubOf E) → Prop := At (rho.ownKey v) I
  suffices A (rho.stateBefore i v).st from this.2
  refine rho.node_induction v (Q := fun _ nd => A nd.st) ⟨rfl, init _⟩
    (fun _ _ _ hU => hU) (fun i t _ hU => ?_) (fun i o t _ hU => ?_) (fun i t _ hU => ?_) i
  · exact rho.tick_invariant A _ _ _ (fun _ d _ hU => h.act hU d)
      (fun _ o ds _ hU => h.recordOwn hU o ds) ⟨hU.1, h _ _ (.input _ _) hU.2⟩
  · exact rho.deliver_invariant A _ _ _ _ (fun _ d _ hU => h.act hU d)
      (fun _ o ds _ hU => h.recordOwn hU o ds) hU
  · exact ⟨hU.1, h _ _ (.call _ t .restart nofun) hU.2⟩

end NodeInv

end Consensus.EpbsGoldilocks

end
