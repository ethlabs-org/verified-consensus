module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
public import ConsensusLean.Lemmas.Model.Candidates

public section

/-! # The steps of an ePBS node

Whatever a node processes, and in whatever order, its finality store, available-chain state and
signing record change only by the steps of `NodeStep`: an AC call, a block that it admits, an
attestation, or a write to one of three AC fields that no call makes. An invariant of these three
that every step keeps (`NodeInv`) holds at every cut of a run (`NodeInv.stateBefore`) and at every
state inside an event (`NodeInv.reach`).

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

variable {k : Fin p.n} {I : NodeSt ep p hn → Prop}

/-- The steps of the local state change the node state only by steps of `NodeStep`. -/
theorem toDuty (h : NodeInv k I) : DutyInv (ep := ep) AnyObj fun L => L.key = k ∧ I L.node where
  pending _ _ _ := trivial
  step {L _ _} s := by
    rintro ⟨rfl, hI⟩
    cases s with
    | receipts r => exact ⟨rfl, h _ _ (.receipts L.node r) hI⟩
    | message _ m => exact ⟨rfl, h _ _ (.call L.node L.time (.message m) nofun) hI⟩
    | attestation _ a => exact ⟨rfl, h _ _ (.attestation L.node a) hI⟩
    | block o ds B d _ _ hc hr =>
      obtain ⟨i, x, s, dg, hi, ha, -, rfl, hfresh, hs, hs', ⟨P, env, hP, hbind, hE, hcar, hb⟩,
        hatt, rfl⟩ := hc
      have hB : Admits (hn := hn) L.node (i.beacon ep.genesisRoot dg x) :=
        ⟨hfresh, hs.trans hs'.symm, rfl, hatt, _, P, rfl, hP, hbind, fun he => by
          by_contra hr'
          exact hr ⟨i, x, s, env, hi, ha, hE, hcar, by rw [hP]; exact ⟨hb, he, hr'⟩⟩⟩
      subst hs
      exact ⟨rfl, h _ _ (.block L.node L.time _ hB) hI⟩
    | _ => exact ⟨rfl, hI⟩
  own {L _ _ _} s := by
    rintro ⟨rfl, hI⟩
    cases s with
    | tick t => exact ⟨rfl, h _ _ (.call L.node t .tick nofun) hI⟩
    | proposal => exact ⟨rfl, h _ _ (.call L.node L.time .proposal nofun) hI⟩
    | toFG => exact ⟨rfl, h _ _ (.call L.node L.time .toFG nofun) hI⟩
    | record r => exact ⟨rfl, h _ _ (.record L.node r) hI⟩
    | offer => exact ⟨rfl, hI⟩

/-- An invariant of every node's steps is kept by the handlers and the duties. -/
theorem duty (h : ∀ k, NodeInv (ep := ep) (hn := hn) k I) : DutyInv AnyObj fun L => I L.node where
  pending _ _ _ := trivial
  step s hL := ((h _).toDuty.step s ⟨rfl, hL⟩).2
  own s hL := ((h _).toDuty.own s ⟨rfl, hL⟩).2

/-- **An invariant holds inside an event**: at any state reached from `L₀` by duties, records of
own objects and clock updates. -/
theorem reach {L₀ L : Local ep p} (h : NodeInv (hn := hn) L₀.key I)
    (hr : ∀ Q : Local ep p → Prop, (∀ U d, Q U → Q (Family.act U d).1) →
      (∀ U o ds, Q U → Q (Family.recordOwn U o ds)) →
      (∀ U u tx, Q U → Q (((epbsFamily ep) p).clock U u tx)) → Q L₀ → Q L)
    (h₀ : I L₀.node) : I L.node :=
  (hr (fun L => L.key = L₀.key ∧ I L.node) (fun _ d hU => h.toDuty.act_state (fun _ h => h) hU d
      fun _ _ => ⟨hU, fun _ _ _ _ => trivial⟩) (fun _ _ _ hU => h.toDuty.recordOwn hU trivial)
    (fun U _ _ hU => ⟨hU.1, h _ _ (.input U.node _) hU.2⟩) ⟨rfl, h₀⟩).2

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {rho : Model.Run (epbsFamily ep) E}
  {v : V} {hn : 0 < (Model.pubOf E).n} {I : NodeSt ep (Model.pubOf E) hn → Prop}

omit [DecidableEq V] in
private theorem toRun (h : NodeInv (rho.ownKey v) I) :
    RunInv rho v AnyObj fun L => L.key = rho.ownKey v ∧ I L.node where
  toDutyInv := h.toDuty
  digests _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h
  receive_start _ h := h
  clock {L} _ _ hL := ⟨hL.1, h _ _ (.input L.node _) hL.2⟩
  deliver _ h := h
  restart t hL := ⟨hL.1, h _ _ (.call _ t .restart nofun) hL.2⟩

/-- **From a cut to every later cut.** -/
theorem later (h : NodeInv (rho.ownKey v) I) {i j : Nat} (hij : i ≤ j)
    (hi : I (rho.stateBefore i v).st.node) : I (rho.stateBefore j v).st.node :=
  have hk : (rho.stateBefore i v).st.key = rho.ownKey v :=
    ((show NodeInv (ep := ep) (hn := hn) (rho.ownKey v) (fun _ => True) from
      fun _ _ _ _ => trivial).toRun.stateBefore ⟨rfl, trivial⟩ i).1
  (h.toRun.later hij ⟨hk, hi⟩).2

/-- **An invariant that holds at the start of a node holds at every cut of a run.** -/
theorem stateBefore (h : NodeInv (rho.ownKey v) I)
    (init : ∀ own, I (Family.init ep (Model.pubOf E) (rho.ownKey v) own).node) (i : Nat) :
    I (rho.stateBefore i v).st.node := (h.toRun.stateBefore ⟨rfl, init _⟩ i).2

end NodeInv

end Consensus.EpbsGoldilocks

end
