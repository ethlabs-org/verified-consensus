module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.RefinedSubset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastLive
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Strict
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Accepted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

/-! # The deadline cast of a held proposal's slot, the proposer's old tree included

The deadline replay, with tree inclusion instead of equality and the walk-set condition on the
caster's extra old blocks (`deadline_walk_of_proposer_replay_of_subset`): a healthy run does not
give equality, since a faulty validator can show the caster alone a late block of an old slot.
Inclusion and the walk-set condition are read above both finalized blocks: the caster may have
finalized a newer block than the proposer. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The pre-cast locks of a cast witness** (`walkInput_of_head_cast_ptc_locks`): the witness
does not pool the cast's own ballot `h`, and each lock is a lock of the voter at the cut moved
down in the next cut's store (same slot, kind and expiry), or lies below a confirmation of a read
appended in the cast's event. -/
def CastLocks (r : (epbsSystem ep V).Run) (v : V) (j : Nat) (h : HeadVote (Fintype.card V))
    (A : State (Fintype.card V)) : Prop :=
  (∀ u, (h, u) ∉ A.heads) ∧ ∀ l ∈ A.locks,
    (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
      l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
    ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
      (∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) q' x ∧
        LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
      (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
        eraseBlock D = eraseBlock B) ∧
      ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads

theorem castLocks_iff {r : (epbsSystem ep V).Run} {v : V} {j : Nat}
    {h : HeadVote (Fintype.card V)} {A : State (Fintype.card V)} :
    CastLocks r v j h A ↔ (∀ u, (h, u) ∉ A.heads) ∧ ∀ l ∈ A.locks,
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j+1)) l.target l₀.target) ∨
      ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
        (∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) q' x ∧
          LocalExtends (Reads.atCut r v (j+1)) l.target x) ∧
        (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j+1)).node.fg.tree,
          eraseBlock D = eraseBlock B) ∧
        ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads :=
  Iff.rfl

/-- **The inputs of the deadline replay for a proposal `B` proposed at event `i`, at one cast**:
the honest deadline cast of `B`'s slot recorded by tally `q` of `y` at event `j`, with emitted
HEAD `h`, the proposer's old tree included in the caster's
(`deadline_walk_of_proposer_replay_of_subset`). The checkpoint `c` is a node of the proposer's walk
from its anchor on that the caster's walk reaches; the replay starts there. -/
def DeadlineCastInputsAt (r : (epbsSystem ep V).Run) (i : Nat) (B : Beacon (Fintype.card V))
    (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)) : Prop :=
    let sp := Family.params (Reads.atCut r y j)
    B ∈ q.frame.tree ∧
    (∃ A, WalkInput sp q false A ∧ CastState r y j q h A ∧
        (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc ∧ CastLocks r y j h A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      sp.slot q.time = B.slot ∧ AC.uniqueProposal sp A q.frame B.slot B ∧
      A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
      (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
        (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
        ReadyPayload C A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) ∧
    ∃ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 ∧
      p ∈ Reads.talliesAt r (r.2.key B.proposer) i ∧ p.kind = .proposer ∧
      Goldilocks.FrameOK p.frame ∧ Goldilocks.FrameOK q.frame ∧
      (∀ X ∈ p.frame.tree, X.slot ≤ k →
        (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree) ∧
      (∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
        (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
        (∀ A, WalkInput sp q false A →
          (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
            (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
          Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (k + 1)) ≤
            A.targetStamp ⟨X.root, .pending⟩) ∧
        ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C) ∧
      (q.frame.F ∈ p.frame.tree →
        ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y) ∧
      (∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads) ∧
      p.heads.participants.card = q.heads.participants.card ∧
      (∀ Y ∈ p.frame.tree, Y.slot ≤ k →
        (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
        (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ s : Status,
          p.heads.score (Extends p.frame ⟨Y.root, s⟩) true =
            q.heads.score (Extends q.frame ⟨Y.root, s⟩) true) ∧
      (∃ (R : Beacon (Fintype.card V)) (u : Status), R ∈ q.frame.tree ∧ ChildBinds R B u) ∧
      ((AC.walk sp (eraseState (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
        (∀ R ∈ p.frame.tree, ChildBinds R B .empty → R ∈ p.frame.viableHeads ∨
          ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) ∧
      B ∈ q.frame.viableHeads ∧
      let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
      ∀ A ap aq dp dq, WalkInput sp q false A →
        CastState r y j q h A →
        (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
        p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
        CastLiveBelow (sp := sp) A q ⟨B.root, .pending⟩ ∧
        ∃ c : Node, Extends p.frame ap c ∧
        Extends p.frame c (AC.walk sp P p.frame p.time true).2.1 ∧
        (∀ X ∈ p.frame.tree, X.slot ≤ k →
          (∃ C ∈ p.frame.tree, C.root = c.root ∧ p.frame.Anc C X) →
          X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) ∧
        (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
          Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ c →
          chooseStatus q.frame aq (sp.slot q.time) C q.heads
            (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
        (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
          Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ c →
          let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
          (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
            q.heads.participants.card < 2 * score D) ∧
          ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
        (∀ C ∈ q.frame.tree, c.root = C.root → c.status ≠ .pending →
          chooseStatus q.frame aq (sp.slot q.time) C q.heads
            (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = c.status) ∧
        (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
          Extends p.frame c ⟨C.root, .empty⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .full⟩ → C.slot = k →
          directMajority C (AC.splitCount sp A q.frame (k + 1) false C) → dp ⟨C.root, .full⟩) ∧
        (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
          Extends p.frame c ⟨C.root, .empty⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
          ReadyPayload C P.holds P.sampled id) ∧
        (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
          Extends p.frame c ⟨C.root, .full⟩ →
          Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
          dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) ∧
        (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
          t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
        (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v)

/-- **The inputs of the deadline replay for a proposal `B` proposed at event `i`**, at every
honest deadline cast of `B`'s slot (`DeadlineCastInputsAt`). -/
def DeadlineCastInputsSubset (r : (epbsSystem ep V).Run) (i : Nat) (B : Beacon (Fintype.card V)) :
    Prop :=
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
    q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
    DeadlineCastInputsAt r i B y j q h

theorem deadlineCastInputsSubset_iff {r : (epbsSystem ep V).Run} {i : Nat}
    {B : Beacon (Fintype.card V)} : DeadlineCastInputsSubset r i B ↔
      ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
        q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
        q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
        DeadlineCastInputsAt r i B y j q h := Iff.rfl

variable {r : (epbsSystem ep V).Run}

private theorem emitted_le_voted_atCut' (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {i j : Nat} (hij : i < j) (hj : j ≤ r.2.events.length)
    (ha : EmittedAt r a i) :
    (a.slot : Int) ≤ (Reads.atCut r (r.2.key a.signer) j).node.ac.voted := by
  obtain ⟨q, hq, ha, -⟩ := emittedAt_iff.mp ha
  have hmem : q ∈ (Reads.atCut r (r.2.key a.signer) (i + 1)).node.ac.tallies := by
    unfold Reads.talliesAt at hq
    exact List.mem_of_mem_take (List.mem_reverse.mp hq)
  have grow : ∀ k, i + 1 ≤ k → q ∈ (Reads.atCut r (r.2.key a.signer) k).node.ac.tallies := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hmem
    | succ k _ ih =>
      obtain ⟨qs, hqs, -⟩ := Compat.wMoved_iff.mp
        (wMoved_atCut_succ (r := r) (r.2.key a.signer) (j := k))
      rw [hqs]
      exact List.mem_append_right qs ih
  exact (Compat.emitOnce_iff.mp (emitOnce_atCut hv _ j hj)).2.1 q (grow j hij) a ha

/-- **The cast witness does not pool the cast's own ballot**, from its voting guard and pool
sources (the argument of `walkInput_of_head_cast_locks_own`): an authentic HEAD in the incoming
packet requires a strictly earlier release. -/
private theorem own_not_pooled (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hon : r.2.point.HonestAt v (r.2.cutTime (j + 1))) {A : State (Fintype.card V)}
    (hs : h.slot = (Family.params (Reads.atCut r v j)).slot q.time)
    (hne : A.voted ≠ ((Family.params (Reads.atCut r v j)).slot q.time : Int))
    (hlow : (Reads.atCut r v j).node.ac.voted ≤ A.voted)
    (hupp : A.voted ≤ ((Family.params (Reads.atCut r v j)).slot q.time : Int))
    (hsource : ∀ x ∈ A.heads, x ∈ (Reads.atCut r v j).node.ac.heads ∨
        (∃ o x', r.2.events[j]? = some (.deliver v o q.time) ∧ x' ∈ o.parts ∧
          x'.msg = .data (.ac (.head x.1)) ∧ Wire.authentic x' (.head x.1)) ∨
        (x.1.slot : Int) ≤ A.voted) :
    ∀ u, (h, u) ∉ A.heads := by
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, he] using ht
  have hk := emitted_signer_key hv hq hh
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    j (j + 1) (Nat.le_succ j) hj
  have hhj : r.2.point.HonestAt (r.2.key h.signer) (r.2.cutTime j) := by
    rw [hk]
    exact fun hf => hon (r.2.faultyAt_mono hmono hf)
  have bound : ∀ {i}, i < j → EmittedAt r h i → (h.slot : Int) ≤ A.voted := by
    intro i hi hem
    have hle := emitted_le_voted_atCut' hv hi (Nat.le_of_succ_le hj) hem
    rw [hk] at hle
    exact hle.trans hlow
  intro u hu
  apply hne
  apply le_antisymm hupp
  rw [← hs]
  rcases hsource (h, u) hu with hold | ⟨o, x, hd, hx, hm, ha⟩ | hguard
  · obtain ⟨i, hi, hem⟩ := pool_ballot_emitted hv (Nat.le_of_succ_le hj) hold hhj
    exact bound hi hem
  · have hsig : r.2.signerOf x = some v := by
      have hAuth : x.auth = .signed h.signer (.c1 h.slot) := ha
      obtain ⟨auth, msg, parts⟩ := x
      change auth = _ at hAuth
      subst auth
      exact congrArg some hk
    have hv' : r.2.ExecutionValid := hv
    obtain ⟨i, t, hi, hsend, hrel⟩ := hv'.unforgeable j v o q.time hd x hx v hsig (hcut ▸ hon)
    exact (Family.released_head_le_voted r hv (Nat.le_of_succ_le hj) hi hsend hrel h hm ha).trans
      hlow
  · exact hguard

/-- **The cast witness of the subset replay**: the caster's actual walk input, keeping its blocks
(up to erasure) in the next cut, with the proposal unique in it (`uniqueProposal_of_castReceipts`)
and its FULL ancestors ready, given a readiness supplier on every input that keeps the cut's payload
receipts. -/
theorem castWitness_of_ready (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hMem : B ∈ q.frame.tree)
    (hReady : let L := (Reads.atCut r y j).node.ac
      ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
        (∀ x ∈ L.observations, x ∈ A.observations) →
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, WalkInput sp q false A ∧ CastState r y j q h A ∧
      (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc ∧ CastLocks r y j h A ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      sp.slot q.time = B.slot ∧ AC.uniqueProposal sp A q.frame B.slot B ∧
      A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
      (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
        (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
        ReadyPayload C A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  obtain ⟨A, hpp, hState, hKeep, hne, hlow, hupp, hsource, hLocks⟩ :=
    walkInput_of_head_cast_ptc_locks r hv hq hh
  have ⟨hLower, _, hslot, _, _, _, hA, _, hPtc, _, _, hEmit, hRec, _⟩ := hState
  obtain ⟨⟨-, hj, -⟩, hjt, -⟩ := head_cast_sends hv hq hh
  have hyj : r.2.point.HonestAt y (r.2.cutTime (j + 1)) := honestAt_of_le hjt.le hy
  exact ⟨A, hA, castState_iff.mpr hState, hpp,
    castLocks_iff.mpr ⟨own_not_pooled hv hq hh hyj hslot hne hlow hupp hsource, hLocks⟩, hEmit,
    hslot.symm.trans hs,
    uniqueProposal_of_castReceipts (j := j + 1) hv hB hj hyj (hjt.trans ht).le hRec hMem, hPtc,
    hKeep, hReady A hLower.2.2.1 hLower.2.2.2⟩

/-- **A cast frame binds each block to its parent.** -/
theorem cast_frame_bound (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) : BoundTree q.frame.tree := by
  have hKeep := (tally_frame_retained r.2 hv y j (head_cast_sends hv hq hh).1.2.1 q hq).2
  have hBound := boundTree_erase (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
  exact boundTree_iff.mpr fun C hC D hD => boundTree_iff.mp hBound C (hKeep hC) D (hKeep hD)

/-- **An honest cast's frame holds honest blocks**, each equal to its erasure. -/
theorem cast_frame_honest (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hy : r.2.point.HonestAt y q.time) :
    q.frame.tree ⊆ HonestBlocks r := by
  obtain ⟨⟨-, hj, -⟩, hjt, -⟩ := head_cast_sends hv hq hh
  intro Z hZ
  obtain ⟨Z₀, hZ₀, rfl⟩ := (tally_frame_retained r.2 hv y j hj q hq).2 hZ
  exact (store_honest_erased hv ⟨hj, honestAt_of_le hjt.le hy⟩ hZ₀).1

/-- **The proposer's read frame is the erased frame of its store before the proposal.** -/
theorem deadline_proposer_frame_eq {i k : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) (hk : B.slot = k + 1) {p : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i) (hpk : p.kind = .proposer) :
    p.frame = eraseFrame (Reads.atCut r (r.2.key B.proposer) i).node.fg.toFrame := by
  rw [(proposed_read_walk r hk hB hp hpk).2.1, ← proposalRead_fg_eq_atCut r _ i k]
  rfl

/-- An honest proposer is honest at its cut before the proposal. -/
theorem proposer_honestCut (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) :
    HonestCut r (r.2.key B.proposer) i := by
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1.1).1
  exact ⟨hil.le, honestAt_of_le (((cutTime_le hv (Nat.le_succ i) hil).trans_eq
    (proposed_evtTime hB.1)).trans (le_add_of_nonneg_right r.1.ΔAC_pos.le)) hB.2⟩

/-- **An honest deadline cast frame of the proposal's slot does not finalize the proposal**:
the finalizer of a non-genesis finalized block strictly extends it (`F_lt_finalizer`), and the
cast frame holds no block above the proposal's slot. -/
theorem proposal_ne_cast_F (hv : (epbsSystem ep V).Valid r) {B : Beacon (Fintype.card V)}
    (hpos : 0 < B.slot) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = B.slot) : B ≠ q.frame.F := by
  intro hBF
  obtain ⟨p', e, ℓ, -, -, -, hf⟩ := cast_call_store hv hq hh
  set st := fgBeforeCall r y j p'
  have hreach := reachable_fgBeforeCall (r := r) y j p'
  have hFs : st.F.slot = B.slot := by rw [hBF, hf]; rfl
  by_cases hg : st.F = (Family.params (Reads.atCut r y j)).toParams.genesisBlock
      (epbsAC (Family.params (Reads.atCut r y j))).genesisPayload
  · rw [hg] at hFs
    exact absurd hFs (by simp [Goldilocks.Params.genesisBlock]; omega)
  obtain ⟨C, hC, -, hFC, hne⟩ := ProtocolBlocks.F_lt_finalizer hreach hg
  have hlt : st.F.slot < C.slot :=
    (Goldilocks.Anc.slot_le (Goldilocks.Store.accepted_tree _ _ _ st hreach).2.1 hFC).2 hne
  have hle := cast_frame_slot_le hv hq hh (eraseBlock C) (by rw [hf]; exact ⟨C, ⟨hC, hFC⟩, rfl⟩)
  change C.slot ≤ h.slot at hle
  omega

/-- **The deadline replay inputs at one cast from their non-routine parts.** The proposer's
tally comes from the proposal (`proposed_parent_status`), both frames are well formed (lane B's
`deadline_cast_frame_ok`, `deadline_proposer_frame_ok`), and the proposal's binding parent is
its parent in the caster's frame, whose finalized block is not the proposal
(`proposal_ne_cast_F`). -/
theorem deadlineCastInputsAt_of_parts (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hpos : 0 < B.slot)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (hparts :
      let sp := Family.params (Reads.atCut r y j)
      B ∈ q.frame.tree ∧
    (∃ A, WalkInput sp q false A ∧ CastState r y j q h A ∧
        (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc ∧ CastLocks r y j h A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = B.slot ∧ AC.uniqueProposal sp A q.frame B.slot B ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) ∧
      ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
        (∀ X ∈ p.frame.tree, X.slot ≤ k →
          (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree) ∧
        (∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
          (∀ A, WalkInput sp q false A →
            (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
              (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
            Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (k + 1)) ≤
              A.targetStamp ⟨X.root, .pending⟩) ∧
          ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C) ∧
        (q.frame.F ∈ p.frame.tree →
          ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y) ∧
        (∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads) ∧
        p.heads.participants.card = q.heads.participants.card ∧
        (∀ Y ∈ p.frame.tree, Y.slot ≤ k →
          (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ s : Status,
            p.heads.score (Extends p.frame ⟨Y.root, s⟩) true =
              q.heads.score (Extends q.frame ⟨Y.root, s⟩) true) ∧
        ((AC.walk sp (eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
          (∀ R ∈ p.frame.tree, ChildBinds R B .empty → R ∈ p.frame.viableHeads ∨
            ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) ∧
        B ∈ q.frame.viableHeads ∧
        let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          CastState r y j q h A →
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
          (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
            (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          CastLiveBelow (sp := sp) A q ⟨B.root, .pending⟩ ∧
          ∃ c : Node, Extends p.frame ap c ∧
          Extends p.frame c (AC.walk sp P p.frame p.time true).2.1 ∧
          (∀ X ∈ p.frame.tree, X.slot ≤ k →
            (∃ C ∈ p.frame.tree, C.root = c.root ∧ p.frame.Anc C X) →
            X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) ∧
          (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
            Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ c →
            chooseStatus q.frame aq (sp.slot q.time) C q.heads
              (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
          (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
            Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ c →
            let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
            (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
              q.heads.participants.card < 2 * score D) ∧
            ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
          (∀ C ∈ q.frame.tree, c.root = C.root → c.status ≠ .pending →
            chooseStatus q.frame aq (sp.slot q.time) C q.heads
              (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = c.status) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame c ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot = k →
            directMajority C (AC.splitCount sp A q.frame (k + 1) false C) → dp ⟨C.root, .full⟩) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame c ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
            ReadyPayload C P.holds P.sampled id) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
            Extends p.frame c ⟨C.root, .full⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) ∧
          (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
            t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
          (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v)) :
    DeadlineCastInputsAt r i B y j q h := by
  obtain ⟨hMem, hReady, hrest⟩ := hparts
  obtain ⟨k, hk⟩ : ∃ k, B.slot = k + 1 := ⟨B.slot - 1, by omega⟩
  obtain ⟨L, -, p, hp, hpk, -⟩ := proposed_parent_status r hB.1 hpos
  have hFQ := deadline_cast_frame_ok hv hq hh
  obtain ⟨hSub, hExtra, hRootPQ, hParentV, hCard, hScore, hResolved, hBV, hImp⟩ :=
    hrest k p hk hp hpk
  have hParent : ∃ R u, R ∈ q.frame.tree ∧ ChildBinds R B u := by
    rcases Relation.ReflTransGen.cases_tail (hFQ.rooted.2 B hMem) with he | ⟨R, _, hR, _, hPar⟩
    · exact (proposal_ne_cast_F hv hpos hq hh hs he).elim
    · obtain ⟨u, hBind⟩ := boundTree_iff.mp (cast_frame_bound hv hq hh) B hMem R hR hPar
      exact ⟨R, u, hR, hBind⟩
  exact ⟨hMem, hReady, k, p, hk, hp, hpk, deadline_proposer_frame_ok hk hB hp hpk, hFQ, hSub,
    hExtra, hRootPQ, hParentV, hCard, hScore, hParent, hResolved, hBV, hImp⟩

/-- **The proposer's anchor is on the proposer's walk**: the checkpoint of the deadline replay when
viability passes back to the proposer on its whole frame. -/
theorem proposer_anchor_extends_tip {i k : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hk : B.slot = k + 1) {p : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i) (hpk : p.kind = .proposer) {ap : Node}
    {dp : Node → Prop} (hd : p.walkDomain = some (ap, dp)) (y : V) (j : Nat) :
    Extends p.frame ap (AC.walk (Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key B.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1 :=
  recorded_anchor_extends (deadline_proposer_frame_ok hk hB hp hpk).rooted.1
    (by rw [show _ = _ from proposed_read_walkInput r hk hB.1 hp hpk]; exact hd)

/-- **A deadline HEAD of an honest proposal's slot targets its PENDING node, and the proposal
is a block the caster holds after the cast**, given the subset-form replay inputs at this cast. -/
theorem deadline_cast_target_of_at (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hin : DeadlineCastInputsAt r i B y j q h) :
    h.target = ⟨B.root, .pending⟩ ∧
      ∃ T ∈ (Reads.atCut r y (j + 1)).node.fg.tree, T.root = B.root ∧ T.slot = B.slot := by
  obtain ⟨hMem, hCast, k, p, hBs, hp, hpk, hFP, hFQ, hSub, hExtra, hRootPQ, hParentV,
    hCard, hScore, ⟨R, u, hR, hBind⟩, hResolved, hBV, hImp⟩ := hin
  obtain ⟨A', hA', hCS, hPL, hCL, hCast⟩ := hCast
  have hKeepA : ∀ e ∈ A'.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
      (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks := hCast.2.2.2.2.1
  obtain ⟨ap, aq, dp, dq, -, hPd, hQd, -, hRes⟩ :=
    deadline_walk_of_proposer_replay_of_subset hv hB hBs hp hpk hq hh hs ht hMem
      ⟨hA', hCast⟩ hFP hFQ hSub hExtra hRootPQ hParentV hCard hScore hR hBind
      hResolved
  obtain ⟨h2, c, hc, hcT, hViable, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    hImp A' ap aq dp dq hA' hCS hPL hCL hKeepA hPd hQd
  refine ⟨(hRes c hc hcT hViable hBV h2 h3 h4 h5 h6 h7 h8 h9 h10).2, ?_⟩
  obtain ⟨D, hD, rfl⟩ :=
    (tally_frame_retained r.2 hv y j (head_cast_sends hv hq hh).1.2.1 q hq).2 hMem
  exact ⟨D, hD, rfl, rfl⟩

/-- **A deadline HEAD of an honest proposal's slot targets its PENDING node, and the proposal
is a block the caster holds after the cast**, given the subset-form replay inputs. -/
theorem deadline_cast_target_of_subset (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hin : DeadlineCastInputsSubset r i B)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time) :
    h.target = ⟨B.root, .pending⟩ ∧
      ∃ T ∈ (Reads.atCut r y (j + 1)).node.fg.tree, T.root = B.root ∧ T.slot = B.slot :=
  deadline_cast_target_of_at hv hB hq hh hs ht (hin y j q h hq hh hs ht hy)

/-- **The proposer's read frame holds honest blocks**: it is the erased store of the proposer,
honest at the proposal. -/
theorem deadline_proposer_frame_honest (hv : (epbsSystem ep V).Valid r) {i k : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer) : p.frame.tree ⊆ HonestBlocks r := by
  rw [deadline_proposer_frame_eq hB.1 hk hp hpk]
  exact frame_honest hv (proposer_honestCut hv hB)

/-- **The parent of an honest proposal is in the proposer's store before it**, in the frame that the
proposer reads. -/
theorem proposal_parent_in_store {i k : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hk : B.slot = k + 1) {p : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i) (hpk : p.kind = .proposer) :
    ∃ S ∈ (Reads.atCut r (r.2.key B.proposer) i).node.fg.tree,
      B.parent = some S.root ∧ eraseBlock S ∈ p.frame.tree := by
  obtain ⟨hw, hpf, -, -, hpar, -⟩ := proposed_read_walk r hk hB.1 hp hpk
  have hOK := deadline_proposer_frame_ok hk hB hp hpk
  obtain ⟨a, d, hd⟩ := recorded_domain_exists (proposed_read_walkInput r hk hB.1 hp hpk)
  rw [hpf] at hOK
  obtain ⟨S, hS, hSh, -⟩ := proposer_walk_tip_status _ _ _ _ hOK.coherent.1 hOK.rooted.1 hw hd
  have hSp : S ∈ p.frame.tree := hpf ▸ hS
  rw [hSh] at hpar
  have h := hSp
  rw [deadline_proposer_frame_eq hB.1 hk hp hpk] at h
  obtain ⟨S₀, hS₀, rfl⟩ := h
  exact ⟨S₀, hS₀.1, hpar, hSp⟩

/-- **The proposer's and an honest caster's frames agree on roots** on an excuse-free run: both
are erased honest stores, and honest blocks are determined by their roots
(`honestBlocks_root_inj`). -/
theorem deadline_frames_root_inj (hclean : CleanRun r) {i k : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hy : r.2.point.HonestAt y q.time) :
    ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y := fun _ hX _ hY =>
  honestBlocks_root_inj hclean (deadline_proposer_frame_honest hclean.1 hB hk hp hpk hX)
    (cast_frame_honest hclean.1 hq hh hy hY)

/-- **The lag floor of the subset replay**: when the caster's finalized block is not in the
proposer's tree, it lies below the proposer's finalized block among the honest blocks. Both are
honest ancestors of the proposal through its parent, a block of the proposer's frame; a caster's
finalized block strictly above the proposer's would be in the proposer's tree. -/
theorem deadline_cast_lag_floor (hclean : CleanRun r) {i k : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = B.slot) (hy : r.2.point.HonestAt y q.time)
    (hBq : B ∈ q.frame.tree) :
    q.frame.F ∉ p.frame.tree → Goldilocks.Anc (HonestBlocks r) q.frame.F p.frame.F := by
  intro hqF
  have hv := hclean.1
  have hcoh := honestBlocks_coherent hclean
  have hFP := deadline_proposer_frame_ok hk hB hp hpk
  have hPH := deadline_proposer_frame_honest hv hB hk hp hpk
  have hQH := cast_frame_honest hv hq hh hy
  obtain ⟨S₀, -, hpar, hS⟩ := proposal_parent_in_store hB hk hp hpk
  have hSB : Goldilocks.ParentIn (HonestBlocks r) (eraseBlock S₀) B := ⟨hPH hS, hQH hBq, hpar⟩
  have hpB := (Goldilocks.Anc.mono hPH (hFP.rooted.2 _ hS)).tail hSB
  have hqB := Goldilocks.Anc.mono hQH ((deadline_cast_frame_ok hv hq hh).rooted.2 B hBq)
  rcases Goldilocks.Anc.total hcoh hqB hpB with h1 | h2
  · exact h1
  exfalso
  rcases hqB.cases_tail with heq | ⟨Y, hqY, hYB⟩
  · exact proposal_ne_cast_F hv (by omega) hq hh hs heq
  obtain rfl := hcoh.1 hYB.1 hSB.1 (Option.some.inj (hYB.2.2.symm.trans hSB.2.2))
  -- an honest ancestor of a proposer block above the proposer's floor is a proposer block
  have key : ∀ Z, Goldilocks.Anc (HonestBlocks r) q.frame.F Z → Z ∈ p.frame.tree →
      q.frame.F ∈ p.frame.tree := by
    intro Z hZ
    induction hZ with
    | refl => exact id
    | @tail Y' Z _ hY'Z ih =>
      intro hZp
      rcases (hFP.rooted.2 Z hZp).cases_tail with hFZ | ⟨Z', _, hZ'Z⟩
      · subst hFZ
        have := (Goldilocks.Anc.slot_le hcoh (h2.trans (by assumption))).1
        have := hcoh.2 _ hY'Z.1 _ hY'Z.2.1 hY'Z.2.2
        omega
      · obtain rfl := hcoh.1 hY'Z.1 (hPH hZ'Z.1) (Option.some.inj (hY'Z.2.2.symm.trans hZ'Z.2.2))
        exact ih hZ'Z.1
  exact hqF (key _ hqY hS)

/-- **The proposer's old tree above the caster's finalized block is in an honest deadline cast
frame** (the inclusion input of the subset replay, guarded above both finalized blocks), when the
relay (`hrelay`) brings each block that the proposer accepted before the proposal into every call
store of the cast event whose finalized block is below it. When the caster's finalized block is not
in the proposer's tree, it is below the proposer's finalized block (`deadline_cast_lag_floor`). -/
theorem deadline_sub_cast_of_relay (hclean : CleanRun r)
    {i k : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = B.slot) (hy : r.2.point.HonestAt y q.time)
    (hBq : B ∈ q.frame.tree)
    (hrelay : ∀ X, ∀ l < i, AcceptAt r (r.2.key B.proposer) l X →
      ∀ c < (eventLog r y j).length,
        Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j c).F X →
          X ∈ (fgBeforeCall r y j c).tree) :
    ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree := by
  intro X hX _ hguard
  have hv := hclean.1
  have hXF : Goldilocks.Anc (HonestBlocks r) q.frame.F X := by
    have hPH := deadline_proposer_frame_honest hv hB hk hp hpk
    by_cases hqF : q.frame.F ∈ p.frame.tree
    · exact Goldilocks.Anc.mono hPH (hguard hqF)
    · exact (deadline_cast_lag_floor hclean hB hk hp hpk hq hh hs hy hBq hqF).trans
        (Goldilocks.Anc.mono hPH ((deadline_proposer_frame_ok hk hB hp hpk).rooted.2 X hX))
  rw [deadline_proposer_frame_eq hB.1 hk hp hpk] at hX
  obtain ⟨X₀, hX₀, rfl⟩ := hX
  have hE := (store_honest_erased hv (proposer_honestCut hv hB) hX₀.1).2
  erw [hE] at hXF ⊢
  -- the caster's frame is its erased call store
  obtain ⟨c, e, ℓ, hce, -, -, hf⟩ := cast_call_store hv hq hh
  obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hq hh
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hreach := reachable_fgBeforeCall (r := r) y j c
  have hstF := (Goldilocks.Store.cache_invariants _ _ _ _ hreach).1
  have hEF := (store_honest_erased hv ⟨hjl, hjy⟩
    ((fgBeforeCall_tree_bounds (r := r) y j c).2 hstF)).2
  rw [show q.frame.F = (fgBeforeCall r y j c).F by rw [hf]; exact hEF] at hXF
  rw [hf]
  rcases held_atCut_source (r := r) (r.2.key B.proposer) i hX₀.1 with hgen | ⟨l, hl, hacc⟩
  · rcases hXF.cases_tail with heq | ⟨Y, -, hYX⟩
    · rw [heq]
      exact ⟨_, ⟨hstF, .refl⟩, hEF⟩
    · exact absurd hYX.2.2 (by rw [hgen]; simp [Goldilocks.Params.genesisBlock])
  · have hst := hrelay X₀ l hl hacc c (List.getElem?_eq_some_iff.mp hce).1 hXF
    exact ⟨X₀, ⟨hst, ProtocolBlocks.anc_of_anc_universe hreach (honestBlocks_coherent hclean)
      (fgBeforeCall_honestBlocks hv hjl hjy) hXF hst⟩, hE⟩

/-- **The guarded inclusion conjunct of the subset replay, supplied** in a healthy run served
through the cast: the proposer accepted its blocks before the proposal, so block service delivers
them to the caster's store by the cast (`deadline_sub_cast_of_relay`). -/
theorem deadline_sub_cast_of_served {g z : Time} (hh : RunHealthy r g) (hnet : NetService r g z)
    {i k : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hk : B.slot = k + 1)
    (hg : max g 0 ≤ slotStart r B.slot) {p : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key B.proposer) i) (hpk : p.kind = .proposer)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh' : q.emittedHead = some h) (hs : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) (hBq : B ∈ q.frame.tree) :
    ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree := by
  refine deadline_sub_cast_of_relay hh.clean hB hk hp hpk hq hh' hs hy hBq
    fun X l hl hacc c hc hXF => ?_
  have hv := hh.clean.1
  obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hq hh'
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hlt := (evtTime_mono hv hl.le (List.getElem?_eq_some_iff.mp hB.1.1).1).trans_eq
    (proposed_evtTime hB.1)
  have hdl : deadline r y j (max (evtTime r l) g) r.1.ΔAC ≤ evtTime r j := by
    refine (Family.deadline_le (S := max g 0) fun j' _ hj' => ?_).trans ?_
    · obtain ⟨t, ht'⟩ := Family.restart_event hv hj'
      rw [evtTime_of_getElem ht']
      exact restart_event_le_gst_of_healthy hv hh.healthy (List.mem_of_getElem? ht')
    · rw [hjt, ht]
      exact add_le_add_left (max_le (max_le hlt ((le_max_left g 0).trans hg)) hg) _
  obtain ⟨hsub₀, hF₀⟩ := fgBeforeCall_mono (r := r) y j (Nat.zero_le c)
  exact held_at_close_of_served_block hnet
    (honestAt_of_le (hlt.trans (le_add_of_nonneg_right r.1.ΔAC_pos.le)) hB.2) (.inl hacc) hjy hc
    (hjt ▸ hz) hdl ((Goldilocks.Anc.mono (fgBeforeCall_honestBlocks hv hjl hjy) hF₀).trans hXF)

end Consensus.EpbsGoldilocks

end
