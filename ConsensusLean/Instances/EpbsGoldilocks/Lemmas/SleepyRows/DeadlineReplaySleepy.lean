module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastLockLines
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlinePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ProposerWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineSameSlotCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportFollow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.OptimisticCastCoverSleepy
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.RecordLockSeedProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastRoot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineViableSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOlderEvents
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly

/-! # The Sleepy deadline replay comparisons

The live locks below the proposal (the first conjunct of `DeadlineReplayCompare`) by
`castLockLines`. Its raw lock lines come from the events before a deadline cast being compatible
with the proposal (`rawLockLines_of_events`): every lock of an honest cut before the proposal's slot
that can still be live is below the start or a node confirmed from the start on (`lock_from`), so it
is comparable with the proposal, and an older slow lock's target is below it, since a stored block
before the slot start is of an earlier slot. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **Raw lock lines from compatible early events**: if every event before an event `j` at or
after the proposal's slot start is compatible with `⟨Q, PENDING⟩`, every fast lock of an honest
cut before the slot start is comparable with it, and every slow lock's target there is below
it. -/
theorem rawLockLines_of_events {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : SleepyProposal r s₀ i Q) {j : Nat} (hjt : slotStart r Q.slot ≤ evtTime r j)
    (hP : ∀ x, EventFrom r s₀ j x → CompatibleNodes r x ⟨Q.root, .pending⟩) :
    FastLocksComparable r Q ∧ OlderSlowCarry r Q := by
  have hrun := hQ.run
  have ⟨hv, hnc⟩ := hrun.clean
  have hslot := hQ.after
  -- a lock of an honest cut before the slot start is anchored below an event before `j`
  have cmp : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r Q.slot → ∀ l ∈ (Reads.atCut r v n).node.ac.locks,
      Q.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot →
      RunExtends r l.target ⟨Q.root, .pending⟩ ∨
        (1 ≤ n ∧ RunExtends r ⟨Q.root, .pending⟩ l.target) := by
    intro v n hn hvn hcut l hl hlk
    have hnj : n ≤ j := by
      by_contra hc
      exact (hjt.trans (cutTime_le hv (show j + 1 ≤ n by omega) hn)).not_gt hcut
    have hlive : s₀.slot < l.slot + ep.k := by
      change Q.slot - ep.k ≤ l.slot at hlk
      omega
    obtain ⟨x, hx, hlx⟩ := lock_from hv hrun.start ⟨hn, hvn⟩ hl hlive
    rcases eventFrom_iff.mp hx with rfl | ⟨w, k, p, s, hk, -⟩
    · exact Or.inl (runExtends_trans hlx (start_le_heldProposal hQ))
    · rcases hP x (hx.mono hnj) with hxQ | hQx
      · exact Or.inl (runExtends_trans hlx hxQ)
      · rcases run_extends_total hrun.clean hQx hlx with h | h
        · exact Or.inr ⟨by omega, h⟩
        · exact Or.inl h
  refine ⟨fastLocksComparable_iff.mpr fun v n hn hvn hcut l hl _ hlk => ?_,
    olderSlowCarry_iff.mpr fun v n hn hvn hcut l hl _ hlk hls => ?_⟩
  · rcases cmp v n hn hvn hcut l hl hlk with h | ⟨-, h⟩
    · exact nodesComparable_iff.mpr (Or.inr h)
    · exact nodesComparable_iff.mpr (Or.inl h)
  · rcases cmp v n hn hvn hcut l hl hlk with h | ⟨hn1, h⟩
    · exact h
    exfalso
    -- the lock target's block is stored before the slot start, so of an earlier slot
    obtain ⟨T, hT, hTr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 l hl
    have hnl : n - 1 < r.2.events.length := by omega
    have hTs := store_slot_le hv v hnl (by omega) hT
    have hev : evtTime r (n - 1) = r.2.cutTime n := by
      rw [show n = n - 1 + 1 by omega]
      rfl
    have hlt : evtTime r (n - 1) < 4 * r.1.ΔAC * ((Q.slot - 1 + 1 : Nat) : Int) := by
      rw [hev, show Q.slot - 1 + 1 = Q.slot by omega]
      exact hcut
    have hTs' := hTs.trans (Family.slot_le_of_lt (Reads.atCut r v n) hlt)
    -- and above the proposal
    have hQT := honest_anc_of_runExtends hv hnc h
      (honestProposal_mem_honestBlocks hv hnc hQ.honest (by omega)) rfl
      (store_subset_honestBlocks hv hn hvn hT) hTr
    have := (Goldilocks.Anc.slot_le (honestBlocks_coherent hrun.clean) hQT).1
    omega

/-- **The live locks below the proposal at a Sleepy deadline cast** (the first conjunct of
`DeadlineReplayCompare`): `castLockLines` with the raw lock lines from the compatibility of
the events before the cast with the proposal (`rawLockLines_of_events`) and the fault charge of
the cast's committee at the cast plus five delays (`committee_half_at`). -/
theorem deadline_castLiveBelow_sleepy {i : Nat} {Q : Beacon (Fintype.card V)}
    (hB : SleepyProposal r s₀ i Q) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    {h : HeadVote (Fintype.card V)} (hc : DeadlineCast r Q y j q h) (hMem : Q ∈ q.frame.tree)
    (hP : ∀ x, EventFrom r s₀ j x → CompatibleNodes r x ⟨Q.root, .pending⟩)
    {A : State (Fintype.card V)} (hCL : CastLocks r y j h A) :
    CastLiveBelow (sp := Family.params (Reads.atCut r y j)) A q ⟨Q.root, .pending⟩ := by
  have ⟨hv, hnc⟩ := hB.run.clean
  have hΔ := r.1.ΔAC_pos
  obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hc.tally hc.emits
  have hjH := (evtTime_bounds hv hjl).2
  have ht := hc.time
  have hts : slotStart r Q.slot = 4 * r.1.ΔAC * (Q.slot : Int) := rfl
  obtain ⟨hFast, hSlow⟩ := rawLockLines_of_events hB (by rw [hjt, ht]; linarith) hP
  have hHalf := committee_half_at hB.run y (s := Q.slot) hB.after.le (t := q.time)
    (by rw [ht, hts]; linarith)
    (by rw [ht, hts]; push_cast; linarith) (hjt ▸ hjH)
  exact castLockLines hv hnc hB.honest (proposed_slot_pos hB.proposed) hHalf hc.tally hc.emits
    hc.slot ht hc.honest (le_min (by linarith) (hjt ▸ hjH)) hMem hCL hFast hSlow hc.earlier

/-- **A cover of `x` in the views of a cast**: a set `S` of participants, each an equivocator or
with a supported ballot above `x`, whose equivocators are in `E`, with `|P| + |E| < 2|S|`. -/
def AnchorCover (q : Tally (Fintype.card V)) (x : Node) : Prop :=
  ∃ S E : Finset (Fin (Fintype.card V)),
    (∀ k ∈ S, k ∈ q.heads.participants ∧
      (1 < (q.heads.held.filter fun a => a.signer = k).card ∨
        ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧ Extends q.frame x a.target)) ∧
    (∀ k ∈ S, 1 < (q.heads.held.filter fun a => a.signer = k).card → k ∈ E) ∧
    q.heads.participants.card + E.card < 2 * S.card

open Family Goldilocks Classical in
/-- **The deadline walk follows the proposer's prefix, given a cover of its checkpoint**: when a
node `ap` below the proposal is rooted in the cast frame, it is below `⟨Q, PENDING⟩` there
(`runExtends_in_cast`), the splits below it are eligible (`deadline_prefix_domain`), and a cover of
`ap` in the cast's views gives the status, child and end callbacks (`deadline_prefix_of_cover`);
otherwise the callbacks are vacuous. -/
theorem deadline_prefix_of_nodeCover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {Q : Beacon (Fintype.card V)}
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h)
    (hy : r.2.point.HonestAt y q.time)
    {A : State (Fintype.card V)} {ap aq : Node} {dq : Node → Prop}
    (hRun : RunExtends r ap ⟨Q.root, .pending⟩)
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hqd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q)
    (hQV : Q ∈ q.frame.viableHeads)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hcover : (∃ X ∈ q.frame.tree, X.root = ap.root) → AnchorCover q ap) :
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) := by
  intro sp
  by_cases hapq : ∃ X ∈ q.frame.tree, X.root = ap.root
  swap
  · -- the node is not rooted in the cast frame: every callback is vacuous
    refine ⟨fun C D st _ hD _ _ hDa => (hapq (root_of_extends ⟨D, hD, rfl⟩ hDa)).elim,
      fun C D st _ hD _ _ hDa => (hapq (root_of_extends ⟨D, hD, rfl⟩ hDa)).elim,
      fun C hC hr _ => (hapq ⟨C, hC, hr.symm⟩).elim⟩
  obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hq hqh
  have hLine : Extends q.frame ap ⟨Q.root, .pending⟩ :=
    runExtends_in_cast hv hnc hq hqh hjl (honestAt_of_le hjt.le hy) hRun hapq ⟨Q, hQu.1, rfl⟩
  obtain ⟨S, E, hS, hE, hCount⟩ := hcover hapq
  have hDomain := deadline_prefix_domain hA hqd hFrame hBound hQu hQV hLine fun C hC hCQ => by
    obtain ⟨E', hE', hb', τ, -, hτ⟩ := hReady C hC hCQ
    exact ⟨E', hE', hb', τ, hτ⟩
  exact deadline_prefix_of_cover hFrame.coherent.1 S E hS hE hCount hDomain

open Family Goldilocks Classical in
/-- **The proposer's anchor is anchored**: below the start or a node confirmed from the start on
before the proposal. The anchor is the proposer's finalized root (`finalized_atCut`) or the
domain-truncated target of a live lock (`anchor_cases`, `mem_live`, `unlock_target`), which is below
that finalized root or below a stored proposer lock, anchored by `live_lock_from`. -/
theorem proposer_anchor_anchored {i k : Nat} {Q : Beacon (Fintype.card V)}
    (hB : SleepyProposal r s₀ i Q) {p : Tally (Fintype.card V)} (hpp : ProposerRead r i Q k p)
    {ap : Node} {dp : Node → Prop} (hpd : p.walkDomain = some (ap, dp)) :
    ∃ x, EventFrom r s₀ i x ∧ RunExtends r ap x := by
  obtain ⟨hQk, hp, hpk⟩ := hpp
  have hrun := hB.run
  have hQ := hB.honest
  have hv := hrun.clean.1
  have hslot := hB.after
  have hil := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have hwi1 : r.2.point.HonestAt (r.2.key Q.proposer) (r.2.cutTime (i + 1)) := hB.ready.2.2.1
  have hcut := proposer_honestCut hv hQ
  have hev := hQ.1.1
  rw [hQk] at hev
  set w := r.2.key Q.proposer with hwdef
  have hP := proposed_read_walkInput r hQk hQ.1 hp hpk
  obtain ⟨-, hfrp, htp, -, -, -⟩ := proposed_read_walk r hQk hQ.1 hp hpk
  obtain ⟨-, hap, -, -⟩ := proposer_walk_head_eq hP hpd
  have hlocksP := locks_proposalRead (ep := ep) r hv rfl hev
  -- the proposer's finalized root is anchored
  have hFr : p.frame.F.root = (Reads.atCut r w i).node.fg.F.root := by
    rw [deadline_proposer_frame_eq hQ.1 hQk hp hpk]; rfl
  have hFa : ∃ x, EventFrom r s₀ i x ∧ RunExtends r ⟨p.frame.F.root, .pending⟩ x := by
    rw [hFr]
    exact hrun.finalized_atCut hcut
  rcases AC.anchor_cases (sp := Family.params (Reads.atCut r w i))
      (A := AC.unlock _ (eraseState (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac)
        p.frame p.time (AC.views _ (eraseState (proposalRead ep r i w
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true)
        ((Family.params (Reads.atCut r w i)).slot p.time - 1))
      (Φ := p.frame) (t := p.time) with hF | ⟨l', hl', hl'e⟩
  · rw [hap, hF]
    exact hFa
  obtain ⟨l₀', h₀', -, -, -, -, -, -, hx₀⟩ := AC.mem_live hl'
  obtain ⟨l₁, h₁, hl₁⟩ := AC.unlock_target h₀'
  rw [hap, ← hl'e]
  rcases hl₁ with hFp | h01
  · rw [hFp] at hx₀
    obtain ⟨x, hx, hFx⟩ := hFa
    exact ⟨x, hx, runExtends_trans (runExtends_of_tally hv hil hwi1 hp hx₀) hFx⟩
  obtain ⟨L, hL, hexp, -, -, -, -, -, h1L⟩ := AC.mem_live h₁
  have hapLr : RunExtends r l'.target L.target :=
    runExtends_of_tally hv hil hwi1 hp (hx₀.trans (h01.trans h1L))
  have hL0 : L ∈ (Reads.atCut r w i).node.ac.locks := by
    have : L ∈ (proposalRead ep r i w (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac.locks := hL
    rwa [hlocksP] at this
  obtain ⟨x, hx, hLx⟩ := hrun.live_lock_from hcut
    (Start.past_iff.mpr (.inr ((slotStart_le (E := r.1) (by omega : s₀.slot + 1 ≤ k + 1)).trans_eq
      htp.symm))) hL0 hexp
  exact ⟨x, hx, runExtends_trans hapLr hLx⟩

open Classical in
/-- **A cover of a line every honest predecessor HEAD carries**: at an honest cast of slot
`k + 1`, if every honest slot-`k` HEAD extends a node `ap` rooted in the cast frame, the honest
slot-`k` voters retained at the cast plus five delays are a strict majority of the cast view, each
holding one supported ballot above `ap` (`nextSlot_view_certificate`). Their targets are above the
frame's finalized root because `ap` is, so no floor premise enters. -/
theorem deadline_cover_of_carry (hrun : SleepyFrom r s₀)
    (hsvc : ACService r s₀.gst r.2.horizon) {k : Nat} (hσ : s₀.slot ≤ k) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh : q.emittedHead = some h) (hs : h.slot = k + 1)
    (hy : r.2.point.HonestAt y q.time) {ap : Node}
    (hapq : ∃ X ∈ q.frame.tree, X.root = ap.root)
    (hcarry : ∀ a e, EmittedAt r a e → a.slot = k → RunExtends r ap a.target) :
    AnchorCover q ap := by
  have hv := hrun.clean.1
  have hnc := hrun.clean.2
  have hky := emitted_signer_key hv hq hh
  rw [← hky] at hq hy
  obtain ⟨hsend, htime, hlo, _⟩ := head_cast_sends hv hq hh
  have hyj : r.2.point.HonestAt (r.2.key h.signer) (evtTime r j) := htime.symm ▸ hy
  have hjl := hsend.2.1
  have hFj := castFrame_root_above_cut hrun.clean hjl hyj hq hh
  have hjh := (evtTime_bounds hv hjl).2
  -- the frame's finalized root is below `ap`, hence below every honest slot-`k` HEAD
  have hFap : RunExtends r ⟨q.frame.F.root, .pending⟩ ap := by
    obtain ⟨st, -, hbt, hf, -, -, -, -, -⟩ := Family.castStore_in_cut hq hh
    have hanch : ∀ z : Node, (∃ X ∈ q.frame.tree, X.root = z.root) →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ z := by
      rw [hf]; exact AC.erase_anchored hbt
    exact runExtends_of_tally hv hjl hyj hq (hanch ap hapq)
  have floor {c i} (hc : EmittedAt r c i) (hcs : c.slot = k) :
      RunExtends r ⟨q.frame.F.root, .pending⟩ c.target :=
    runExtends_trans hFap (hcarry c i hc hcs)
  have ha := emittedAt_iff.mpr ⟨q, hq, hh, hy⟩
  have target {c i} (hc : EmittedAt r c i) (hcs : c.slot = k) :=
    cast_predecessor_target_stamp hrun.clean hsvc hq hh hyj hjh
      (hrun.start.gst.trans (slotStart_le (by omega))) hc (by omega) (floor hc hcs) hFj
  have hsH : 4 * r.1.ΔAC * k + r.1.ΔAC ≤ r.2.horizon := by
    rw [hs] at hlo
    push_cast at hlo
    linarith [r.1.ΔAC_pos]
  obtain ⟨H, hHP, hcount, hH⟩ := nextSlot_view_certificate hv hsvc
    (hrun.start.gst.trans (slotStart_le hσ)) hs hq hh hy hjh
    (fun hseats hheld _ => nextSlot_participant_margin hrun (r.2.key h.signer) hσ hsH hseats hheld)
    (x := ap)
    (fun c i hc hcs _ => by
      obtain ⟨B', hB', hBr, _⟩ := target hc hcs
      exact runExtends_in_cast hv hnc hq hh hjl hyj (hcarry c i hc hcs) hapq ⟨B', hB', hBr⟩)
    (fun W hblocks p e ℓ he hℓ hfr hjoin hrow henv c i hc hcs _ => by
      obtain ⟨B', hB', hBr, hBs, hpending, u, hu, hb⟩ := target hc hcs
      have hbW := hblocks hb
      refine ⟨⟨B', hB', hBr, hBs, hpending⟩, ⟨B', u, hbW, hBr, hu⟩, fun hfull => ?_⟩
      obtain ⟨P, v, hP, hv', hbind⟩ := cast_predecessor_envelope_stamp hrun.clean hsvc hq hh ha hjh
        (hrun.start.gst.trans (slotStart_le (by omega))) hc (by omega) hfull he hℓ hfr hjoin
        (tallyDelta_eq e ▸ hrow) hB' hBr
      exact ⟨P, v, B', u, henv hP, hv', hbW, hBr, hbind⟩)
  refine ⟨H, ∅, fun x hx => ?_, fun x hx hlt => ?_, by simpa using hcount⟩
  · obtain ⟨a, ha', hsig, hsup, hext, -⟩ := hH x hx
    exact ⟨hHP hx, Or.inr ⟨a, ha', hsig, hsup, hext⟩⟩
  · exfalso
    obtain ⟨a, ha', hsig, -, -, huniq⟩ := hH x hx
    have hle : (q.heads.held.filter fun a => a.signer = x).card ≤ 1 :=
      Finset.card_le_one.mpr fun b hb c hc =>
        (huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
          (huniq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).symm
    omega

/-- A strict-majority count with equivocators as bad members gives the equivocator-charged
cover count: if fewer participants are outside `S` or equivocating than `S` has members, then
`|P| + |E| < 2|S|` for `E` the equivocating members of `S ⊆ P`. -/
private theorem cover_count {α : Type} [DecidableEq α] (P S : Finset α) (bad : α → Prop)
    [DecidablePred bad] (hSP : S ⊆ P)
    (h : (P.filter fun x => x ∉ S ∨ bad x).card < S.card) :
    P.card + (S.filter bad).card < 2 * S.card := by
  have hsub : (P \ S) ∪ S.filter bad ⊆ P.filter fun x => x ∉ S ∨ bad x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_filter.mpr ⟨hp, Or.inl hn⟩
    · obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hSP hs, Or.inr hb⟩
  have hdis : Disjoint (P \ S) (S.filter bad) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mp hx').1
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at h1
  have h2 := Finset.card_sdiff_add_card_eq_card hSP
  omega

open Classical in
/-- **The cover of the proposer's anchor at a Sleepy deadline cast**, by the label of the event
anchoring it (`proposer_anchor_anchored`): below a label-`< k` event or the start, every honest
slot-`k` HEAD carries the anchor (`SleepyFrom.origin_le_vote`), and the honest cast view covers it
(`deadline_cover_of_carry`); below a slot-`k` optimistic confirmation, the relayed optimistic
quorum covers it (`optimistic_cast_cover_sleepy_of_event`). -/
theorem deadline_anchorCover_sleepy {i k : Nat} {Q : Beacon (Fintype.card V)}
    (hB : SleepyProposal r s₀ i Q) {p : Tally (Fintype.card V)} (hpp : ProposerRead r i Q k p)
    {ap : Node} {dp : Node → Prop} (hpd : p.walkDomain = some (ap, dp))
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hc : DeadlineCast r Q y j q h)
    {A : State (Fintype.card V)} (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hCS : CastState r y j q h A)
    (hNoEarly : ∀ {v₀ : V} {j' p' : Nat} {x : Node}, SlottedConfirmation r v₀ j' p' (k + 1) x →
      r.2.point.HonestAt v₀ (evtTime r j') → j' < i → False)
    (hapq : ∃ X ∈ q.frame.tree, X.root = ap.root) : AnchorCover q ap := by
  have hrun := hB.run
  have hsvc := hB.service
  have hv := hrun.clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hq, hh, hs, -, hy, -⟩ := hc
  have hQk := hpp.slot
  have hil := (List.getElem?_eq_some_iff.mp hB.proposed.1).1
  have hit := proposed_evtTime hB.proposed
  have hhs : h.slot = k + 1 := hs.trans hQk
  have hσ : s₀.slot ≤ k := by have := hB.after; omega
  -- the honest-carry cover
  have ofCarry := deadline_cover_of_carry hrun hsvc hσ hq hh hhs hy hapq
  obtain ⟨x, hx, hapx⟩ := proposer_anchor_anchored hB hpp hpd
  rcases eventFrom_iff.mp hx with rfl | ⟨w', k', p', s, hk', hw', hσs, hsl⟩
  · exact ofCarry fun a e ha has => runExtends_trans hapx (hrun.start_le_vote hsvc ha (has ▸ hσ))
  obtain ⟨hlab, htime⟩ := slottedConfirmation_time hv hsl
  have hk'i : evtTime r k' ≤ evtTime r i := evtTime_mono hv hk'.le hil
  rw [hit, hQk] at hk'i
  change evtTime r k' ≤ 4 * r.1.ΔAC * ((k + 1 : Nat) : Int) at hk'i
  have hsk : s ≤ k := by
    by_contra hc'
    have hs1 : s = k + 1 := by
      by_contra hne
      have : ((k + 2 : Nat) : Int) ≤ (s : Int) := by exact_mod_cast (by omega)
      push_cast at this hk'i
      nlinarith
    exact hNoEarly (hs1 ▸ hsl) hw' hk'
  rcases Nat.lt_or_ge s k with hlt | hge
  · -- an earlier-label event: every honest slot-`k` HEAD carries it
    exact ofCarry fun a e ha has => runExtends_trans hapx
      (hrun.confirmed_le_vote hsvc hw' hσs hsl ha (has ▸ hlt))
  -- a slot-`k` optimistic confirmation: the relayed quorum
  have hsk' : s = k := le_antisymm hsk hge
  subst hsk'
  have hstrict : evtTime r k' < slotStart r (s + 1) := by
    change evtTime r k' < 4 * r.1.ΔAC * ((s + 1 : Nat) : Int)
    rcases htime with h1 | h1
    · push_cast; linarith
    · exfalso
      push_cast at h1 hk'i
      linarith
  obtain ⟨X, hX, hXr⟩ := hapq
  have hXH := cast_frame_honest hv hq hh hy hX
  have hky := emitted_signer_key hv hq hh
  have hq' : q ∈ Reads.talliesAt r (r.2.key h.signer) j := hky ▸ hq
  have hy' : r.2.point.HonestAt (r.2.key h.signer) q.time := hky ▸ hy
  have hCS' : CastState r (r.2.key h.signer) j q h A := hky ▸ hCS
  have hhE : EmittedAt r h j := emittedAt_iff.mpr ⟨q, hq', hh, hy'⟩
  obtain ⟨S, -, hS, hbad⟩ := optimistic_cast_cover_sleepy_of_event hrun hsvc
    (a := h) (by rw [hhs]; exact hsl) hw' (by rw [hhs]; exact hstrict) (by omega) hapx hXH hXr
    hhE hq' hh hy' hCS' hX rfl
  rw [hky] at hS hbad
  -- the walk's views are the cast's heads
  obtain ⟨q', hq', hheads, -, -⟩ :=
    walk_head_fields (sp := Family.params (Reads.atCut r y j)) A q.frame q.time
  rw [hA] at hq'
  have hqh : q.heads = AC.views (Family.params (Reads.atCut r y j)) A q.frame q.time false := by
    have he := congrArg Tally.heads (Option.some.inj hq')
    exact he.trans hheads
  rw [← hqh] at hS hbad
  refine ⟨S, S.filter fun x => 1 < (q.heads.held.filter fun a => a.signer = x).card, hS,
    fun x hx hlt => Finset.mem_filter.mpr ⟨hx, hlt⟩, ?_⟩
  exact cover_count _ S _ (fun x hx => (hS x hx).1) hbad

open Goldilocks in
/-- **The checkpoint of a Sleepy deadline replay**: the higher of the proposer's anchor and the
start, which are comparable since both are at or below the proposal. It is on the proposer's walk,
at or below the proposal, and every block of the proposer's frame at or above it is at or above the
start. -/
theorem deadline_checkpoint_sleepy {i k : Nat} {Q : Beacon (Fintype.card V)}
    (hB : SleepyProposal r s₀ i Q) {p : Tally (Fintype.card V)} (hpp : ProposerRead r i Q k p)
    {ap : Node} {dp : Node → Prop} (hpd : p.walkDomain = some (ap, dp))
    (y : V) (j : Nat)
    (hTip : (AC.walk (Family.params (Reads.atCut r y j)) (eraseState (proposalRead ep r i
        (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time
        true).2.1.status ≠
          .pending ∨
      (∀ R ∈ p.frame.tree, ChildBinds R Q .empty → R ∈ p.frame.viableHeads ∨
        ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) :
    ∃ c, (c = ap ∨ c = s₀.node) ∧ Extends p.frame ap c ∧
      Extends p.frame c (AC.walk (Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i
        (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1 ∧
      RunExtends r c ⟨Q.root, .pending⟩ ∧
      ∀ X ∈ p.frame.tree, (∃ C ∈ p.frame.tree, C.root = c.root ∧ p.frame.Anc C X) →
        RunExtends r s₀.node ⟨X.root, .pending⟩ := by
  obtain ⟨hQk, hp, hpk⟩ := hpp
  have hrun := hB.run
  have hQ := hB.honest
  have ⟨hv, hnc⟩ := hrun.clean
  have hil := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have hsQ := start_le_heldProposal hB
  have hcut := proposer_honestCut hv hQ
  have hinj := honestBlocks_root_inj hrun.clean
  have hQH := honestProposal_mem_honestBlocks hv hnc hQ (by omega)
  have hFP := deadline_proposer_frame_ok hQk hQ hp hpk
  have hpf := deadline_proposer_frame_eq hQ.1 hQk hp hpk
  have hpH : p.frame.tree ⊆ HonestBlocks r := deadline_proposer_frame_honest hv hQ hQk hp hpk
  -- the proposal's parent is the tip of the proposer's walk
  obtain ⟨S, hS, hpar, hSp⟩ := proposal_parent_in_store hQ hQk hp hpk
  obtain ⟨u, hb, hsS⟩ := start_le_proposal_parent hB (honestBlocks_of_cut hv hcut hS) hpar
  have htip := recorded_proposer_tip_of_binding hQk hQ.1 hp hpk hFP hSp (u := u) hb
    (hTip.imp_right fun h he => h _ hSp (he ▸ hb))
  have hap := proposer_anchor_extends_tip hQ hQk hp hpk hpd y j
  have htip' : (AC.walk (Family.params (Reads.atCut r y j)) (eraseState (proposalRead ep r i
      (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1 =
      ⟨S.root, u⟩ := htip
  rw [htip'] at hap ⊢
  have hSQ : RunExtends r ⟨S.root, u⟩ ⟨Q.root, .pending⟩ :=
    ⟨Q, hQH, .single ⟨S, honestBlocks_of_cut hv hcut hS, rfl, Or.inr ⟨rfl, Q, hQH, rfl, hb⟩⟩⟩
  have hapS : RunExtends r ap ⟨S.root, u⟩ := runExtends_of_tally hv hil hB.ready.2.2.1 hp hap
  -- above a checkpoint at or above the start
  have above {c : Node} (hsc : RunExtends r s₀.node c) : ∀ X ∈ p.frame.tree,
      (∃ C ∈ p.frame.tree, C.root = c.root ∧ p.frame.Anc C X) →
        RunExtends r s₀.node ⟨X.root, .pending⟩ := by
    rintro X - ⟨C, hC, hCr, hCX⟩
    obtain ⟨G, -, hext⟩ := hsc
    obtain ⟨B, hB, hBr⟩ := root_of_extends_left ⟨C, hpH hC, hCr⟩ hext
    obtain ⟨C', hC', hC'r, hBC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hinj (i := .pending)
      (y := c) hB (by rw [hBr]; exact hext)
    obtain rfl := hinj hC' (hpH hC) (hC'r.trans hCr.symm)
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hB
      (Relation.ReflTransGen.trans hBC (Goldilocks.Anc.mono hpH hCX)) .pending
    rwa [hBr] at h
  rcases run_extends_total hrun.clean hsS hapS with h | h
  · exact ⟨ap, .inl rfl, .refl, hap, hapS.trans hSQ, above h⟩
  -- the start is in the proposer's frame, between its anchor and its tip
  have hself : RunExtends r s₀.node s₀.node := let ⟨G, hG, _⟩ := hsS; ⟨G, hG, .refl⟩
  have hSr : ∃ X ∈ p.frame.tree, X.root = (⟨S.root, u⟩ : Node).root := ⟨_, hSp, rfl⟩
  have hapr := root_of_extends_left hSr hap
  obtain ⟨X, hX, hXr⟩ := root_of_extends_left (b := ⟨S.root, u⟩) ⟨S, hS, rfl⟩
    (extends_store_of_run_valid hv hnc hcut hsS ⟨S, hS, rfl⟩)
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key Q.proposer) i)).1
  have hsr : ∃ X ∈ p.frame.tree, X.root = s₀.node.root := by
    rw [hpf] at hapr ⊢
    obtain ⟨_, ⟨A, ⟨hA, hFA⟩, rfl⟩, hAr⟩ := hapr
    have hAX := store_anc_of_run hrun.clean hcut hR
      (fun _ h => h) hA hX (a := ap.status) (b := .pending) (by
        rw [show A.root = ap.root from hAr, hXr]; exact h)
    exact ⟨eraseBlock X, ⟨X, ⟨hX, hFA.trans hAX⟩, rfl⟩, hXr⟩
  rw [hpf] at hapr hsr hSr
  refine ⟨s₀.node, .inr rfl, ?_, ?_, hsQ, above hself⟩ <;> rw [hpf]
  · exact extends_frame_of_run hrun.clean hcut hapr hsr h
  · exact extends_frame_of_run hrun.clean hcut hsr hSr hsS

end Consensus.EpbsGoldilocks

end
