module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadsTargetSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.DeadlineSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ExtraOld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposerResolved
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastLockLines
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlinePrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportFollow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SharedViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineHeads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.FullParentReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats

/-! # HEAD targets of a warm proposal in a frame window

`HeadsTargetProposal r Q` for an honest proposal `Q` whose proposer read and deadline casts lie
in report_follow's frame window, from the deadline replay with the proposer's old tree included
in the caster's (`DeadlineCastInputsSubset`). The conjuncts with a supplier are discharged
here: the proposal in the cast frame (`proposal_mem_cast_frame`), the cast witness
(`castWitness_of_ready`), the guarded inclusion (`deadline_sub_cast_of_served`), root
injectivity (`deadline_frames_root_inj`) and the caster's extra old blocks late (`extraOld_late`).
The rest are named inputs, in the exact shape of the replay's conjuncts. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The deadline prefix callbacks at a proposal's deadline casts**, those at `ts(Q.slot) + Δ`: the
only casts for which `heads_target_proposal_of_carries_at` needs them (an early cast targets `Q`
directly). -/
def DeadlinePrefixCallbacksAt (r : (epbsSystem ep V).Run) (i : Nat) (Q : Beacon (Fintype.card V)) :
    Prop :=
  ∀ (k : Nat), Q.slot = k + 1 →
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
  q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
  r.2.point.HonestAt y q.time → q.time = slotStart r Q.slot + r.1.ΔAC →
  ∀ p : Tally (Fintype.card V), p ∈ Reads.talliesAt r (r.2.key Q.proposer) i →
  p.kind = .proposer →
  ∀ (A : State (Fintype.card V)) (ap aq : Node) (dp dq : Node → Prop),
  WalkInput (Family.params (Reads.atCut r y j)) q false A → CastState r y j q h A →
  p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
  Goldilocks.FrameOK q.frame → BoundTree q.frame.tree →
  AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
    ((Family.params (Reads.atCut r y j)).slot q.time) Q →
  Q ∈ q.frame.viableHeads →
  (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
    ReadyPayload C A.holds (fun E => ∃ τ < q.time,
      (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) →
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
      (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status)

theorem deadlinePrefixCallbacksAt_iff {i : Nat} {Q : Beacon (Fintype.card V)} :
    DeadlinePrefixCallbacksAt r i Q ↔
    ∀ (k : Nat), Q.slot = k + 1 →
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
    r.2.point.HonestAt y q.time → q.time = slotStart r Q.slot + r.1.ΔAC →
    ∀ p : Tally (Fintype.card V), p ∈ Reads.talliesAt r (r.2.key Q.proposer) i →
    p.kind = .proposer →
    ∀ (A : State (Fintype.card V)) (ap aq : Node) (dp dq : Node → Prop),
    WalkInput (Family.params (Reads.atCut r y j)) q false A → CastState r y j q h A →
    p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
    Goldilocks.FrameOK q.frame → BoundTree q.frame.tree →
    AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q →
    Q ∈ q.frame.viableHeads →
    (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) →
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
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) :=
  Iff.rfl

open Classical in
/-- **Honest HEADs of a warm proposal's slot target it**, with the deadline prefix callbacks asked
only at the deadline casts (`DeadlinePrefixCallbacksAt`): the proof reads the callbacks only there
(an early cast targets the unique current-slot block, `emitted_target_of_deadline_at`). -/
theorem heads_target_proposal_of_carries_at {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hmarg : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hSlow : OlderSlowCarry r Q) (hFast : FastLocksComparable r Q)
    (hPrefix : DeadlinePrefixCallbacksAt r i Q)
    (hrest : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let sp := Family.params (Reads.atCut r y j)
      ∀ (k : Nat) (p : Tally (Fintype.card V)), Q.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key Q.proposer) i → p.kind = .proposer →
        let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          CastState r y j q h A →
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
            ReadyPayload C P.holds P.sampled id)) :
    HeadsTargetProposal r Q := by
  have ⟨hv, hnc⟩ := hh.clean
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have hpos : 0 < Q.slot := by omega
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hlo : slotStart r s₀ ≤ slotStart r Q.slot := hmono (by omega)
  have hhi : slotStart r Q.slot + r.1.ΔAC ≤ slotStart r N + 2 * r.1.ΔAC := by
    linarith only [hmono (show Q.slot ≤ N by omega), hΔ]
  have hgQ : max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot := hg.trans hlo
  have hg0 : max g 0 ≤ slotStart r Q.slot := by linarith only [hgQ, hΔ]
  -- the proposer's read is ready: the catch-up (19 delays) has elapsed since GST by ts(Q.slot)
  have hQh : slotStart r Q.slot ≤ r.2.horizon := (hv.in_horizon _ (List.mem_of_getElem? hQ.1.1)).2
  have hready : ReadyRead ep r (r.2.key Q.proposer) (evtTime r i) := by
    rw [proposed_evtTime hQ.1]
    have hyt := honestAt_of_le (le_add_of_nonneg_right hΔ.le) hQ.2
    have hmax : max g 0 + 19 * r.1.ΔAC + 1 ≤ slotStart r Q.slot := by
      have h4 := hmono (show s₀ + 4 ≤ Q.slot by omega)
      have h4' : slotStart r (s₀ + 4) = slotStart r s₀ + 16 * r.1.ΔAC := by
        unfold slotStart; push_cast; linarith
      linarith only [hg, h4, h4', Int.add_one_le_of_lt hΔ]
    refine readyRead_of_healthy hh.healthy.awake
      ⟨(le_max_right g 0).trans hg0, hQh, hyt, fun w hw hwt => ?_⟩ hmax
    exact le_antisymm hwt hw ▸ hh.healthy.awake _ _ hg0 hQh hyt
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hHalf := committeeHonestHalf_iff.mp (committeeHonestHalf_of_healthy_gst hv hh.healthy
    (σ := Q.slot) ((le_max_left g 0).trans hg0)) Q.slot le_rfl hQh
  -- the replay inputs at one cast, given the earlier same-slot casts
  have parts : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V))
      (hq : q ∈ Reads.talliesAt r y j) (hh' : q.emittedHead = some h) (hs : h.slot = Q.slot)
      (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time),
      (∀ a ja, EmittedAt r a ja → a.slot = Q.slot → ja < j → a.target = ⟨Q.root, .pending⟩) →
      DeadlineCastInputsAt r i Q y j q h := by
    intro y j q h hq hh' hs ht hy hcasts
    refine deadlineCastInputsAt_of_parts hv hQ hpos hq hh' hs ?_
    have hz : q.time ≤ slotStart r N + 2 * r.1.ΔAC := ht ▸ hhi
    have hReady :=
      cast_fullLine_ready hwindow hh hnet hQ hpos hg0 hlo hhi hhi y j q h hq hh' hs ht hy
    have hMem := proposal_mem_cast_frame hh hnet hQ hpos hg0 hq hh' ht hy hz
      (cast_floor_below_proposal hwindow hh hQ hlo hhi y j q h hq hh' hs ht hy)
    have hWit := castWitness_of_ready hv hQ hq hh' hs ht hy hMem hReady
    obtain ⟨A₀, -, hCS₀, -, -, -, -, -, -, hKeep₀, -⟩ := id hWit
    refine ⟨hMem, hWit, fun k p hk hp hpk => ?_⟩
    have hBV := proposal_cast_viableHead hwindow hh hnet hQ hpos hg0 hlo hhi hq hh' hs ht hy hz
    have hkQ : slotStart r Q.slot = slotStart r k + 4 * r.1.ΔAC := by
      simp only [slotStart, hk, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have hgk : max g 0 ≤ slotStart r k := by linarith only [hgQ, hkQ]
    have hgk' : g ≤ slotStart r k := (le_max_left g 0).trans hgk
    obtain ⟨hCard, hScore⟩ := deadline_heads_agree_of_net hh hnet hQ hk hgk' hgQ hready hp hpk hq
      hh' hs ht hy hz hMem hCS₀ hKeep₀
    have hImp := hrest y j q h hq hh' hs ht hy k p hk hp hpk
    have h5a := sharedViable_of_cast hh hQ hk hgQ hp hpk hq hh' ht hy
    have h5b := parentViable_of_cast_frameWindow_slot hh hwindow hQ hpos hlo hhi hq hh' ht hy
    have hSub := deadline_sub_cast_of_served hh hnet hQ hk hg0 hp hpk hq hh' hs ht hy hz hMem
    have hExtra := extraOld_late hh hQ hk hgQ hp hpk hq hh' ht hy
    have hRoot := fun (_ : q.frame.F ∈ p.frame.tree) =>
      deadline_frames_root_inj hh.clean hQ hk hp hpk hq hh' hy
    have hFQ := deadline_cast_frame_ok hv hq hh'
    obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hq hh'
    have hAwake : r.2.point.AwakeOnClosed (r.2.key Q.proposer) (slotStart r k)
        (slotStart r (k + 1)) := by
      rw [← hk]
      exact fun τ hτ hτd => hh.healthy.awake _ τ (hgk.trans hτ) (hτd.trans hQh)
        (honestAt_of_le (hτd.trans (le_add_of_nonneg_right hΔ.le)) hQ.2)
    exact ⟨hSub, hExtra, hRoot, h5b, hCard, hScore,
      deadline_proposer_resolved_or_empty hh hQ hk hp hpk (y := y) (j := j), hBV,
      fun A ap aq dp dq hA hCS hPL hCL hKeep hPd hQd => by
        have hOld := hImp A ap aq dp dq hA hCS hPL hCL hPd hQd
        obtain ⟨hLower, -, hslA, -, -, -, -, -, -, -, -, -, hRecA, -⟩ := castState_iff.mp hCS
        have hQuA : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
            ((Family.params (Reads.atCut r y j)).slot q.time) Q := by
          rw [← hslA, hs]
          exact uniqueProposal_of_castReceipts (j := j + 1) hv hQ hjl (honestAt_of_le hjt.le hy)
            (hjt.trans ht).le hRecA hMem
        obtain ⟨hSt', hCh, hEnd⟩ := deadlinePrefixCallbacksAt_iff.mp hPrefix k hk y j q h hq hh'
          hs hy ht p hp hpk A ap aq dp dq hA hCS hPd hQd hFQ
          (cast_frame_bound hv hq hh') hQuA hBV (hReady A hLower.2.2.1 hLower.2.2.2)
        obtain ⟨hFresh, hEmpty⟩ := deadline_split_callbacks hv (relayed_of_valid hh.clean.1).1
          (relayed_of_valid hh.clean.1).2 hnet hQ hk
          (hgk'.trans (le_add_of_nonneg_right (by linarith only [hΔ])))
          (fun l hl hR => (restarts_le_of_healthy hv hh.healthy hgk' _ i l hl hR).trans
            (by linarith only [hΔ])) hAwake
          hp hpk hq hh' hs ht hy hz hMem hBV hCS hPd hQd hSub hRoot h5a hScore
          (fun X hX hXs hXp hG => ⟨(hExtra X hX hXs hXp hG).1 A hA hKeep,
            (hExtra X hX hXs hXp hG).2⟩)
          (fun B C hB => hOld B C (hFQ.viableHeads_subset hB))
        obtain ⟨hP1, hP2⟩ := deadline_ptc_of_castState hh hnet hQ hk hq hh' hs ht hy hz hgk' hCS hPL
        exact ⟨castLockLines hv hnc hQ hpos hHalf hq hh' hs ht hy
          (hjt ▸ (evtTime_bounds hv hjl).2) hMem hCL hFast hSlow hcasts, ap, .refl,
          proposer_anchor_extends_tip hQ hk hp hpk hPd y j,
          fun X hX hXs _ => h5a X hX hXs, hSt', hCh, hEnd, hFresh, hOld, hEmpty, hP1, hP2⟩⟩
  -- strong induction over cast events: each cast sees the earlier ones target `Q`
  refine headsTargetProposal_iff.mpr fun a j => ?_
  induction j using Nat.strong_induction_on generalizing a with
  | _ j ih =>
    exact fun hE has => emitted_target_of_deadline_at hv hQ hpos hE has
      fun q h hq hh' hs hy ht => (deadline_cast_target_of_at hv hQ hq hh' hs ht
        (parts _ _ q h hq hh' hs ht hy fun a ja hE has hlt => ih ja hlt a hE has)).1

end Consensus.EpbsGoldilocks

end
