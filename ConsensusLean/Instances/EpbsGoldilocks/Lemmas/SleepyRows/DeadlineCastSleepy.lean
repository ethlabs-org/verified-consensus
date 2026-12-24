module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadsTargetSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch

/-! # The Sleepy deadline replay inputs, by family

`SleepyReadInputs.deadlineCast` asks for `DeadlineCastInputsSubset r i B` for a ready, held proposal
`B`. Its non-routine parts (`deadlineCastInputsSubset_of_parts`) are split here into six families,
each quantified over the honest deadline casts of `B`'s slot whose earlier same-slot casts target
`⟨B, PENDING⟩` (and, from the third on, over the proposer's tally): the proposal in the cast frame,
the cast witness, the proposer's old tree in the caster's, viability, score agreement, and the
replay comparisons. Each family has its own Sleepy supplier (`SleepyDeadlineFamily`);
`deadlineCast_of_sleepy` assembles the field by strong induction over the cast events, as
`heads_target_proposal_of_drained`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **An honest deadline HEAD of the slot of `B`**: `h`, emitted through tally `q` of `y` at event
`j` at the slot's deadline, when every earlier honest HEAD of the slot targets `⟨B, PENDING⟩`. -/
structure DeadlineCast (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (y : V) (j : Nat)
    (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)) : Prop where
  tally : q ∈ Reads.talliesAt r y j
  emits : q.emittedHead = some h
  slot : h.slot = B.slot
  time : q.time = slotStart r B.slot + r.1.ΔAC
  honest : r.2.point.HonestAt y q.time
  earlier : ∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j → a.target = ⟨B.root, .pending⟩

/-- **The proposer's tally of `B`**, proposed at event `i` in slot `k + 1`. -/
structure ProposerRead (r : (epbsSystem ep V).Run) (i : Nat) (B : Beacon (Fintype.card V)) (k : Nat)
    (p : Tally (Fintype.card V)) : Prop where
  slot : B.slot = k + 1
  tally : p ∈ Reads.talliesAt r (r.2.key B.proposer) i
  kind : p.kind = .proposer

variable {r : (epbsSystem ep V).Run} in
/-- **What is sent by a slot's start is due at the slot's deadline casts**: the caster last
restarted before the slot. -/
theorem DeadlineCast.due (hv : (epbsSystem ep V).Valid r) {B : Beacon (Fintype.card V)} {y : V}
    {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (c : DeadlineCast r B y j q h) {τ : Time} (hτ : τ ≤ slotStart r B.slot) :
    deadline r y j τ r.1.ΔAC ≤ evtTime r j := by
  refine (Family.deadline_le (head_cast_restarts hv c.tally c.emits)).trans ?_
  rw [(head_cast_sends hv c.tally c.emits).2.1, c.time, c.slot]
  exact add_le_add_left (max_le hτ (slotStart_le (Nat.sub_le _ _))) _

/-- **The proposal is in the deadline cast frame.** -/
def DeadlineCastMem (r : (epbsSystem ep V).Run) (_i : Nat) (B : Beacon (Fintype.card V)) : Prop :=
  ∀ {y j q h}, DeadlineCast r B y j q h → B ∈ q.frame.tree

theorem deadlineCastMem_iff {r : (epbsSystem ep V).Run} {i : Nat} {B : Beacon (Fintype.card V)} :
    DeadlineCastMem r i B ↔ ∀ {y j q h}, DeadlineCast r B y j q h → B ∈ q.frame.tree := Iff.rfl

/-- **The cast witness**: an actual cast input with its cast state, PTC and lock facts, the
emission, the unique proposal of the slot, and FULL-ancestor readiness below `B`. -/
structure DeadlineCastWitness (r : (epbsSystem ep V).Run) (_i : Nat)
    (B : Beacon (Fintype.card V)) : Prop where
  at_cast : ∀ {y j q h}, DeadlineCast r B y j q h →
    let sp := Family.params (Reads.atCut r y j)
    (∃ A, WalkInput sp q false A ∧ CastState r y j q h A ∧
        (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc ∧ CastLocks r y j h A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = B.slot ∧ AC.uniqueProposal sp A q.frame B.slot B ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨B.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)

/-- **The proposer's old tree in the caster's**: guarded inclusion, the caster's extra old blocks
late and off the slot-`k + 1` line, and root agreement. -/
structure DeadlineOldTree (r : (epbsSystem ep V).Run) (i : Nat)
    (B : Beacon (Fintype.card V)) : Prop where
  at_cast : ∀ {y j q h k p}, DeadlineCast r B y j q h → ProposerRead r i B k p →
    let sp := Family.params (Reads.atCut r y j)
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
      ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y)

/-- **Viability**: `B`'s parent viable at the caster, the proposer
walk's tip (or its EMPTY parent split), and `B` a viable head of the cast frame. -/
structure DeadlineViable (r : (epbsSystem ep V).Run) (i : Nat)
    (B : Beacon (Fintype.card V)) : Prop where
  at_cast : ∀ {y j q h k p}, DeadlineCast r B y j q h → ProposerRead r i B k p →
    let sp := Family.params (Reads.atCut r y j)
    (∀ R ∈ q.frame.tree, B.parent = some R.root → R ∈ q.frame.viableHeads) ∧
    ((AC.walk sp (eraseState (proposalRead ep r i (r.2.key B.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
      (∀ R ∈ p.frame.tree, ChildBinds R B .empty → R ∈ p.frame.viableHeads ∨
        ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) ∧
    B ∈ q.frame.viableHeads

/-- **Score agreement**: equal participant counts and equal scores of the shared old nodes in the
proposer's and the caster's views. -/
structure DeadlineScoreAgree (r : (epbsSystem ep V).Run) (i : Nat)
    (B : Beacon (Fintype.card V)) : Prop where
  at_cast : ∀ {y j q h k p}, DeadlineCast r B y j q h → ProposerRead r i B k p →
    p.heads.participants.card = q.heads.participants.card ∧
    (∀ Y ∈ p.frame.tree, Y.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ s : Status,
        p.heads.score (Extends p.frame ⟨Y.root, s⟩) true =
          q.heads.score (Extends q.frame ⟨Y.root, s⟩) true)

/-- **The replay comparisons**: live locks below `B`, and, from a checkpoint `c` of the proposer's
walk on, the proposer's viable old heads, the cast walk's choices along the proposer's path, and the
prefix, rival-domain and PTC comparisons with the proposer. -/
structure DeadlineReplayCompare (r : (epbsSystem ep V).Run) (i : Nat)
    (B : Beacon (Fintype.card V)) : Prop where
  at_cast : ∀ {y j q h k p}, DeadlineCast r B y j q h → ProposerRead r i B k p →
    let sp := Family.params (Reads.atCut r y j)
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

variable {r : (epbsSystem ep V).Run} in
/-- An honest HEAD of `Q`'s slot targets `⟨Q, PENDING⟩` when the deadline casts at its own event
do: an earlier cast targets the block of its slot in its frame, which is `Q`. -/
theorem emitted_target_of_deadline_at (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (has : a.slot = Q.slot)
    (hdl : ∀ (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r (r.2.key a.signer) j → q.emittedHead = some h → h.slot = Q.slot →
      r.2.point.HonestAt (r.2.key a.signer) q.time → q.time = slotStart r Q.slot + r.1.ΔAC →
      h.target = ⟨Q.root, .pending⟩) :
    a.target = ⟨Q.root, .pending⟩ := by
  obtain ⟨q, hq, hqa, hah⟩ := emittedAt_iff.mp hE
  obtain ⟨⟨-, hjl, -⟩, hjt, -, hle⟩ := head_cast_sends hv hq hqa
  rw [hjt, has] at hle
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨T, hT, hTr, hTs⟩ := earlyCastSlot_iff.mp (earlyCastSlot_of_valid hv) _ j q a hq hqa
      (by rwa [(cast_times hv hq hqa (has ▸ hpos)).1, has])
    obtain ⟨s, hs⟩ : ∃ s, Q.slot = s + 1 := ⟨Q.slot - 1, by omega⟩
    have hTQ := slot_succ_tree_unique r hv hs hQ.1 hq hqa (honestAt_of_le hle hQ.2) T hT
      (hTs.trans (has.trans hs))
    obtain ⟨T', hT', rfl⟩ := (tally_frame_retained r.2 hv _ j hjl q hq).2 hT
    have hst := currentSlotPending_iff.mp (currentSlotPending_of_valid hv) a j hE T' hT' hTr hTs
    exact congrArg₂ Node.mk (hTr.symm.trans (congrArg (·.root) hTQ)) hst
  · exact hdl q a hq hqa has hah heq

variable (ep V) in
/-- **A Sleepy supplier of a deadline family**: the family holds for every ready, held proposal
after the start of a sleepy run served through its horizon. -/
def SleepyDeadlineFamily
    (F : (r : (epbsSystem ep V).Run) → Nat → Beacon (Fintype.card V) → Prop) : Prop :=
  ∀ {r st i B}, SleepyProposal r st i B → F r i B

theorem sleepyDeadlineFamily_iff
    {F : (r : (epbsSystem ep V).Run) → Nat → Beacon (Fintype.card V) → Prop} :
    SleepyDeadlineFamily ep V F ↔ ∀ {r st i B}, SleepyProposal r st i B → F r i B := Iff.rfl

/-- **`SleepyReadInputs.deadlineCast` from the six family suppliers.** -/
theorem deadlineCast_of_sleepy
    (mem : SleepyDeadlineFamily ep V DeadlineCastMem)
    (witness : SleepyDeadlineFamily ep V DeadlineCastWitness)
    (oldTree : SleepyDeadlineFamily ep V DeadlineOldTree)
    (viable : SleepyDeadlineFamily ep V DeadlineViable)
    (score : SleepyDeadlineFamily ep V DeadlineScoreAgree)
    (replay : SleepyDeadlineFamily ep V DeadlineReplayCompare) :
    ∀ (r : (epbsSystem ep V).Run) (st : Start), SleepyFrom r st →
      ACService r st.gst r.2.horizon →
      ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B → st.slot < B.slot →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      DeadlineCastInputsSubset r i B := by
  intro r st hrun hsvc i B hB hslot hready hhold
  have hP : SleepyProposal r st i B := ⟨hrun, hsvc, hB, hslot, hready, hhold⟩
  have hv := hrun.1.1
  have hpos := proposed_slot_pos hB
  have parts {y j q h} (c : DeadlineCast r B y j q h) : DeadlineCastInputsAt r i B y j q h := by
    refine deadlineCastInputsAt_of_parts hv hP.honest hpos c.tally c.emits c.slot
      ⟨mem hP c, (witness hP).at_cast c, fun k p hk hp hpk => ?_⟩
    have hp : ProposerRead r i B k p := ⟨hk, hp, hpk⟩
    obtain ⟨o1, o2, o3⟩ := (oldTree hP).at_cast c hp
    obtain ⟨v1, v2, v3⟩ := (viable hP).at_cast c hp
    obtain ⟨s1, s2⟩ := (score hP).at_cast c hp
    exact ⟨o1, o2, o3, v1, s1, s2, v2, v3, (replay hP).at_cast c hp⟩
  -- strong induction over cast events: each cast sees the earlier ones target `B`
  have hall (j : Nat) : ∀ a, EmittedAt r a j → a.slot = B.slot → a.target = ⟨B.root, .pending⟩ := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      exact fun a hE has => emitted_target_of_deadline_at hv hP.honest hpos hE has
        fun q h hq hh hs hy ht => (deadline_cast_target_of_at hv hP.honest hq hh hs ht
          (parts ⟨hq, hh, hs, ht, hy, fun a ja h1 h2 h3 => ih ja h3 a h1 h2⟩)).1
  exact deadlineCastInputsSubset_iff.mpr fun y j q h hq hh hs ht hy =>
    parts ⟨hq, hh, hs, ht, hy, fun a ja h1 h2 _ => hall ja a h1 h2⟩

end Consensus.EpbsGoldilocks

end
