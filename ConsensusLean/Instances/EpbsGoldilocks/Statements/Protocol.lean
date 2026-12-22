module
public import ConsensusLean.Spec.Model.System
public import ConsensusLean.Spec.Blocks.Progress
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService

@[expose] public section

/-! # ePBS Goldilocks protocol claims

These are obligations on the direct family, not assumptions supplied to the node. -/

namespace Consensus.EpbsGoldilocks
open Blocks

/-- The stock four-delay contract, indexed by positive outer gap. Only final progress needs
four anchors spaced by the FG delay; available and stable progress need a singleton. -/
def epbsContract (ep : EpbsParams) : Contract ProgressReq where
  Idx := ℕ+
  idx_nonempty := inferInstance
  params := { Params.standard (Idx := ℕ+) 19 (4 * ep.k + 6) (4 * ep.k - 5)
    (fun _ X => 40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75)
    (fun cap X => if cap = .final then 4 * ((X : Nat) + 3 * ep.fgSlots) + 1
      else 4 * (X : Nat) + 6) with
    η := 12 * ep.k + 7, recovery := 9, fgDelay := ⟨4 * ep.fgSlots - 6, by
      have := ep.two_le_fgSlots; omega⟩, ahead := 5, committeeAhead := 5 }
  progress := fun cap X => .recur { gap := X, hold := 1, pattern := if cap = .final then
    ⟨[0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots], by simp⟩ else Pattern.single }

/-- Progress reads only the external roster and slot selection; it cannot inspect proposals,
payloads, local state, or submissions. Every offset requires a ready proposer. -/
noncomputable def epbsProgress (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] :
    Progress (epbsSystem ep V) ProgressReq where
  toExternal := Model.sysExternal epbsSchema (epbsFamily ep) V
  holds := fun π c a z p x => match π with
    | .recur ρ => PatternRecurrence p x.1 (fun s => x.2 (.proposer s))
        ⟨4 * p.env.ΔAC, Int.mul_pos (by decide) p.env.ΔAC_pos⟩ ρ c a z
    | .notReadyAtMost m => NotReadyOn p m c a z
  mono := by
    intro π c s s' e e' p x hs he h
    cases π <;> exact fun t ht hst hh => h t (le_trans (max_le_max hs le_rfl) ht) (hst.trans he) hh
  shrink := by
    intro π c s e p x b hb h
    cases π with
    | notReadyAtMost m => exact fun t ht hst hh => h t ht hst (hh.trans hb)
    | recur ρ =>
      intro t ht hst hh
      obtain ⟨u, h₁, h₂, h₃⟩ := h t ht hst (hh.trans hb)
      refine ⟨u, h₁, h₂, fun j hj => ?_⟩
      obtain ⟨hne, hk⟩ := h₃ j hj
      exact ⟨hne, fun k h => ⟨(hk k h).1, fun hf =>
        (hk k h).2 (p.faultyAt_mono (min_le_min_left _ hb) hf)⟩⟩
  submit_irrel := by intro π c a z p x σ h; cases π <;> exact h

variable {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams)

/-- The node's durable and volatile state at the last event cut through `t`, including
restarts and all events stamped at `t`, just like the L0 ledger read. -/
noncomputable def localAt (r : (epbsSystem ep V).Run) (v : V) (t : Time) :
    Family.Local ep (Model.pubOf r.1) :=
  Reads.atCut r v (((epbsSystem ep V).trace r).endCut t)

/-- Refined membership uses the protocol output chain itself; the status is not inferred
from an envelope or from presence of a beacon in the node's store. -/
def OnChain (r : (epbsSystem ep V).Run) (o : Output) (v : V) (t : Time)
    (B : Beacon (Fintype.card V)) (status : Status) : Prop :=
  (B, status) ∈ Family.chain (localAt ep r v t) o

variable {ep} {r : (epbsSystem ep V).Run}

/-- Honest awake read at a represented time (finite executions need not reach every deadline). -/
def HonestRead (r : (epbsSystem ep V).Run) (v : V) (t : Time) : Prop :=
  0 ≤ t ∧ t ≤ ((epbsSystem ep V).pt r).horizon ∧ ((epbsSystem ep V).pt r).HonestAt v t ∧
    ((epbsSystem ep V).pt r).AwakeOnClosed v t t

variable (ep)

/-- Exact signed proposal content, preserving the wire hash while erasing settlement data
as on admission. The signer may be Byzantine and need not have an engine tick. -/
def SignedProposal (r : (epbsSystem ep V).Run) (o : Wire.Object (Fintype.card V))
    (B : Beacon (Fintype.card V)) : Prop :=
  ∃ item : Wire.Item (Fintype.card V), o.msg = .item item ∧
    o.auth = .signed B.proposer (.proposer B.slot) ∧
    B = item.beacon ep.genesisRoot (r.2.hash item) B.proposer

/-- A block is proposed at the indicated event, with precisely its wire content, hash,
slot and signed proposer; observing it in an unrelated actor's pool is not a proposal. -/
def Proposed (r : (epbsSystem ep V).Run) (i : Nat) (B : Beacon (Fintype.card V)) : Prop :=
  let t : Time := 4 * r.1.ΔAC * B.slot
  r.2.events[i]? = some (.tick (r.2.key B.proposer) t) ∧
    ∃ o ∈ r.2.releasesAt i, SignedProposal ep r o B

/-- At the committee observation time, strictly fewer than one in `den` seats are faulty. -/
def HeadFaultBound (r : (epbsSystem ep V).Run) (s den : Nat) (t : Time) : Prop :=
  let seats := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
  den * (seats ∩ r.2.point.faultyAt t).card < seats.card

/-- Ready for a stock reader at a represented time. Recovery is measured in this run's delays. -/
def ReadyRead (r : (epbsSystem ep V).Run) (v : V) (t : Time) : Prop :=
  0 ≤ t ∧ t ≤ r.2.horizon ∧ r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v t

/-- Healthy through the duty, with the honest ready nodes agreeing on finalized root and
unlocked anchor at the start of the slot. Neither the new block nor its status is assumed.
Under the message rules, in which no message carries history, its `seen` clause promises little.
A signed object recorded even though refused can keep `AlignedStart` false at later slots: it
suffices that two nodes are ready at slot start, the first has recorded it by `t−ΔAC−1` and the
second still lacks it at `t−1`. The clause should be restricted to objects the node handled
before payments are revived. -/
def AlignedStart (r : (epbsSystem ep V).Run) (s : Nat) : Prop :=
  let t : Time := 4 * r.1.ΔAC * s
  (∃ gst, gst ≤ t-r.1.ΔAC ∧
    (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) gst r) ∧
  (∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) (t+r.1.ΔAC) →
    ReadyRead ep r (r.2.key k) t) ∧
  ∀ v w, ReadyRead ep r v t → ReadyRead ep r w t →
    (∀ o ∈ (localAt ep r v (t-r.1.ΔAC-1)).seen, o.auth ≠ .none →
      o ∈ (localAt ep r w (t-1)).seen) ∧
    let pins := fun (x : V) =>
      let L := localAt ep r x (t-1)
      let Φ := Goldilocks.Node.frame L.node
      let sp := Family.params L
      let u := AC.unlock sp L.node.ac Φ t (AC.views sp L.node.ac Φ t true)
      let anchor := AC.anchor sp u Φ t
      (Φ.F.root, anchor, {y : Node | Extends Φ y anchor})
    pins v = pins w

/-- Every honest assigned signer releases a HEAD extending the candidate by Δ in its signing
view. Only optimistic reads require the vote in every ready reader's support before 2Δ. -/
def PromptHeads (r : (epbsSystem ep V).Run) (s : Nat) (x : Node)
    (requireArrival : Bool := true) : Prop :=
  let t : Time := 4*r.1.ΔAC*s
  ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) (t+2*r.1.ΔAC) →
    ∃ i u o, ∃ a : HeadVote (Fintype.card V), t ≤ u ∧ u ≤ t+r.1.ΔAC ∧
      r.2.SendsAt (r.2.key k) i u ∧ o ∈ r.2.releasesAt i ∧ o.msg = .data (.ac (.head a)) ∧
      Wire.authentic o (.head a) ∧ a.signer = k ∧ a.slot = s ∧
      ∃ q ∈ Reads.talliesAt r (r.2.key k) i, q.kind = .voter ∧ q.emittedHead = some a ∧
        q.time = u ∧ Extends q.frame x a.target ∧
        (requireArrival = true → ∀ w, ReadyRead ep r w (t+2*r.1.ΔAC) →
          ∃ z, t ≤ z ∧ z < t+2*r.1.ΔAC ∧
            let L := localAt ep r w z
            a ∈ (L.node.ac.headView (Goldilocks.Node.frame L.node) s ⊤).support)

/-- C1 fault bound and prompt votes for the candidate, without a slot-start agreement premise. -/
def HealthyBatch (r : (epbsSystem ep V).Run) (s den : Nat) (x : Node)
    (requireArrival : Bool := true) : Prop :=
  HeadFaultBound ep r s den r.2.horizon ∧ PromptHeads ep r s x requireArrival

/-- Healthy synchrony covers every reader's catch-up window before this optimistic batch starts. -/
def RecoveredBatchStart (r : (epbsSystem ep V).Run) (j : Nat) : Prop :=
  let T : Time := 4*r.1.ΔAC*j
  ∃ gst, gst ≤ T - r.1.ΔAC ∧
    (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) gst r ∧
    max gst 0 ≤ max 0 (T - (epbsSystem ep V).cDur (epbsContract ep) r - 1)

/-- First protected slot after the signature at `a`, counting slots rather than delays. -/
def drainTime (r : (epbsSystem ep V).Run) (a : Time) : Nat :=
  (a / (4*r.1.ΔAC)).toNat + 2*ep.k + 5

/-- The reset and its service and restart premises are bounded by the last read.
The post-cut event prevents taking the reset-height measurement beyond the execution. -/
def ResetPremisesUpTo (r : (epbsSystem ep V).Run) (g a z : Time) : Prop :=
  NetService r g z ∧ IsReset r g a ∧ a ≤ z ∧
  (∃ k < r.2.events.length, resetCut r g < evtTime r k ∧ evtTime r k ≤ z) ∧
  CatchRun r g (2*r.1.ΔAC) ∧
  ∀ y k, r.2.point.HonestAt y (evtTime r k) → RestartAt r y k → evtTime r k ≤ z →
    evtTime r k ≤ max g 0

def DrainedAt (r : (epbsSystem ep V).Run) (g a : Time) (u : Nat) (z : Time) : Prop :=
  ep.fgSlots ≤ ep.timeout ∧ g ≤ 4*r.1.ΔAC*u - r.1.ΔAC ∧
  (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r ∧
  ResetPremisesUpTo ep r g a z ∧ drainTime ep r a ≤ u ∧ z ≤ r.2.horizon

/-- The reset and timing facts for inclusion. Healthy supplies the service facts of `DrainedAt`. -/
def DrainWindow (r : (epbsSystem ep V).Run) (g a : Time) (u : Nat) (z : Time) : Prop :=
  ep.fgSlots ≤ ep.timeout ∧ g ≤ 4*r.1.ΔAC*u - r.1.ΔAC ∧
  (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r ∧
  IsReset r g a ∧ a ≤ z ∧
  (∃ k < r.2.events.length, resetCut r g < evtTime r k ∧ evtTime r k ≤ z) ∧
  drainTime ep r a ≤ u ∧ z ≤ r.2.horizon

def FGDrained (r : (epbsSystem ep V).Run) (u : Nat) (z : Time) : Prop :=
  ∃ g a, DrainWindow ep r g a u z

def RecoveredDrained (r : (epbsSystem ep V).Run) (u : Nat) (z : Time) : Prop :=
  ∃ g a, DrainWindow ep r g a u z ∧
    max g 0 ≤ max 0 (4*r.1.ΔAC*u - (epbsSystem ep V).cDur (epbsContract ep) r - 1)

/-- The bid's honest builder released the binding signed envelope in the proposal's first delay. -/
def PromptRelease (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  let t : Time := 4 * r.1.ΔAC * b.slot
  let v := r.2.key b.acPayload.bid.builder
  ∃ P o u, t ≤ u ∧ u ≤ t+r.1.ΔAC ∧ r.2.point.HonestAt v u ∧
    r.2.releases v o u ∧ o.msg = .data (.ac (.envelope P)) ∧ Wire.authentic o (.envelope P) ∧
      P.Binds b id

/-- An honest node holds a binding envelope at a represented cut by the first deadline. -/
def PromptEnvelope (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  ∃ v i P, i ≤ r.2.events.length ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC ∧
    r.2.point.HonestAt v (r.2.cutTime i) ∧ (Reads.atCut r v i).node.ac.holds P ∧ P.Binds b id

/-- G4(a): the stock correctness statement, on every valid run of the direct family, with no
availability restriction. A payload is available to a node once the node has received its
envelope, so the availability facts the rows use hold on every valid run. -/
def EpbsGoldilocksCorrect : Prop :=
  3 * ep.fgSlots ≤ ep.timeout →
    CorrectProtocol (epbsSystem ep V) (epbsProgress ep V) (epbsContract ep)

/-- The always and any-network rows of `Behaviour` on every valid run of the direct family, for
every parameter set, including those outside G4(a)'s timeout bound: the laws, non-framing,
nesting of the provided outputs, final monotonicity from time zero, and accountable safety of the
final output up to the L0 excuse. -/
def EpbsSafetyUnrestricted : Prop :=
  let S := epbsSystem ep V
  S.Laws ∧
  S.HoldsAlways S.NonFraming ∧
  (∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → S.schema.output c₁ = some g₁ →
    S.schema.output c₂ = some g₂ → S.HoldsAlways (fun r => (S.trace r).Nested g₁ g₂)) ∧
  (∀ g, S.schema.output .final = some g → S.HoldsAlways (fun r => (S.trace r).Monotone g 0)) ∧
  (∀ g, S.schema.output .final = some g →
    S.Holds (fun _ => True) (fun r => S.AccountablySafe r (epbsContract ep).params.α g 0))

/-- A slot-(s+1) optimistic HEAD batch confirms the status strictly before its 2Δ cut.
The read is in that batch's slot, not a prior read of the same bid. -/
def OptimisticFullRead (r : (epbsSystem ep V).Run) (b : Beacon (Fintype.card V)) : Prop :=
  let Δ := r.1.ΔAC
  let t : Time := 4 * Δ * b.slot
  HealthyBatch ep r (b.slot+1) 4 ⟨b.root,.full⟩ → RecoveredDrained ep r (b.slot+1) (t+6*Δ) →
    r.2.point.HonestAt (r.2.key b.proposer) (t+Δ) →
    ∀ v, ReadyRead ep r v (t + 6*Δ) →
    (∀ d, t + 4*Δ ≤ d → d ≤ t + 6*Δ → r.1.awake v d = true ∧
      let L := localAt ep r v d
      AC.joined (Family.params L) L.node.ac d) →
    ∃ u, t + 4*Δ ≤ u ∧ u < t + 6*Δ ∧ HonestRead r v u ∧ OnChain ep r .confirmed v u b .full

/-- G4(b) for one run. Headers binding either parent status get stock beacon optimism.
The next batch need not contain a successor proposal; timeout HEADs can extend the status. -/
def ProposalReads (r : (epbsSystem ep V).Run) : Prop := ∀ i b, Proposed ep r i b →
  let Δ := r.1.ΔAC
  let t : Time := 4 * Δ * b.slot
  let beacon : Node := ⟨b.root,.pending⟩
  ReadyRead ep r (r.2.key b.proposer) t →
  (∀ z, t + 6*Δ ≤ z → FGDrained ep r b.slot z →
    r.2.point.HonestAt (r.2.key b.proposer) (t+Δ) →
    ∀ v, ReadyRead ep r v z → ∃ status, OnChain ep r .confirmed v z b status) ∧
  ((epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r →
    r.2.point.HonestAt (r.2.key b.proposer) (t+Δ) →
    ∀ v, ReadyRead ep r v (t + 6*Δ) →
    (∃ status, OnChain ep r .confirmed v (t + 6*Δ) b status)) ∧
  (HealthyBatch ep r b.slot 4 beacon → RecoveredDrained ep r b.slot (t+2*Δ) →
    r.2.point.HonestAt (r.2.key b.proposer) (t+Δ) →
    ∀ v, ReadyRead ep r v (t + 2*Δ) →
    (∀ d, t ≤ d → d ≤ t + 2*Δ → r.1.awake v d = true ∧
      let L := localAt ep r v d
      AC.joined (Family.params L) L.node.ac d) →
    ∃ u, t ≤ u ∧ u < t + 2*Δ ∧ HonestRead r v u ∧
      (∃ status, OnChain ep r .confirmed v u b status)) ∧
  (PromptEnvelope ep r b → OptimisticFullRead ep r b) ∧
  (PromptEnvelope ep r b → HealthyBatch ep r (b.slot+1) 3 ⟨b.root,.full⟩ false →
    FGDrained ep r (b.slot+1) (t+10*Δ) → r.2.point.HonestAt (r.2.key b.proposer) (t+Δ) →
    ∀ v, ReadyRead ep r v (t + 10*Δ) → OnChain ep r .confirmed v (t + 10*Δ) b .full)

/-- On every valid excuse-free run the proposer must be ready at slot start `t` and honest at
`t + Δ`. The beacon appears at every ready read from `t + 6Δ` covered by `FGDrained` (Healthy,
`fgSlots ≤ timeout`, GST by one delay before the slot and an FG reset at least `2k + 5` slots
earlier), or at `t + 6Δ` under Sleepy. Neither regular beacon row needs a prompt batch.

Both FULL rows require an honest holder of the binding envelope by `t + Δ` and prompt next-slot
HEADs extending FULL. The regular FULL read at `t + 10Δ` needs the drain for that next slot and
fewer than a third faulty C1 seats. Optimistic reads (beacon in the proposal slot, FULL in the
next) require a recovered drain, fewer than a quarter faulty C1 seats and prompt extending HEADs
in every ready reader's resolved support strictly before the slot's two-delay cutoff. The reader
must be ready at the cutoff and awake and AC-joined throughout the window. -/
def HonestProposalIncludedConfirmed : Prop := ∀ r,
  (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r → ProposalReads ep r

/-- Root-preserving erasure of payment evidence is invisible to every AC call, including
all emitted messages and proposal payloads, and to all three beacon projections. -/
def PaymentNonInterference : Prop := ∀ p hn,
  let sp := clock ep p hn
  let ac := epbsAC sp
  ∀ self (A : State sp.n) (Φ : Frame sp.n) t,
    (∀ c, ac.step self A Φ t c = ac.step self (eraseState A) (eraseFrame Φ) t (eraseCall sp c)) ∧
    ac.proposal A Φ t = ac.proposal (eraseState A) (eraseFrame Φ) t ∧
    ac.toFG A Φ t = ac.toFG (eraseState A) (eraseFrame Φ) t ∧
    ac.confirmed A Φ t = ac.confirmed (eraseState A) (eraseFrame Φ) t ∧
    ac.head A Φ t = ac.head (eraseState A) (eraseFrame Φ) t

/-- G4(c) quantifies over all PTC behavior via the two headline claims.
An adversary need not keep a PTC majority honest, and erasure is unconditional. -/
def OracleBoundedPtcImmunity : Prop := EpbsGoldilocksCorrect (V := V) ep ∧
  HonestProposalIncludedConfirmed (V := V) ep ∧ PaymentNonInterference ep

/-- G5(a). `confirmedFull` is prefix membership, not equality with the tip. An honest reader with
`(b, FULL)` on its confirmed chain at `t` has received an envelope binding `b` by `t`, and so holds
`b`'s payload. -/
def ConfirmedFullAncestorsAvailable : Prop := ∀ r,
  (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r →
  ∀ v t b, HonestRead r v t → OnChain ep r .confirmed v t b .full →
    let A := (localAt ep r v t).node.ac
    ReadyPayload b A.holds A.sampled id

/-- G5(b), next slot: an honest proposal binding its parent FULL is made by a proposer that has
received an envelope binding the exact parent, regardless of the PTC tiebreak. -/
def NextProposalFullAvailable : Prop := ∀ r,
  (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r →
  ∀ i (B C : Beacon (Fintype.card V)), Proposed ep r i C → C.slot = B.slot + 1 →
    let t : Time := 4*r.1.ΔAC*C.slot
    let v := r.2.key C.proposer
    r.2.point.HonestAt v t → ∀ q ∈ Reads.talliesAt r v i, q.kind = .proposer →
    C.parent = some B.root → B = AC.beacon (Family.params (Reads.atCut r v i)) q.frame
      ⟨B.root,.pending⟩ → ChildBinds B C .full →
    let A := (Reads.atCut r v (i + 1)).node.ac
    ReadyPayload B A.holds A.sampled id

/-- G5(b), later slots: for every FULL ancestor, in the honest proposer's frame, of a proposal at
least two slots later, the proposer has received an envelope binding it. Either the walk itself
chose FULL, which needs the binding envelope, or a held block binds it FULL, admitted only after
the envelope. -/
def LaterProposalRejectsUnavailableFull : Prop := ∀ r,
  (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r →
  ∀ i (B C : Beacon (Fintype.card V)), Proposed ep r i C → B.slot + 2 ≤ C.slot →
    let v := r.2.key C.proposer
    let t : Time := 4*r.1.ΔAC*C.slot
    ∀ q ∈ Reads.talliesAt r v i, q.kind = .proposer →
    let Φ := q.frame
    let full : Node := ⟨B.root,.full⟩
    r.2.point.HonestAt v t → B ∈ Φ.tree →
    Extends Φ full ⟨C.parent.getD ep.genesisRoot,
      if C.acPayload.parentPayload.isSome then .full else .empty⟩ →
    let A := (Reads.atCut r v (i + 1)).node.ac
    ReadyPayload B A.holds A.sampled id

end Consensus.EpbsGoldilocks
