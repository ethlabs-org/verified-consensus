module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WarmStatusStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineSameSlotCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ProposerWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlinePrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportFollow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ProposerFinalTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.AnchorSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The deadline prefix at a warm proposal, without a seed

The deadline prefix callbacks at an honest proposal `Q` of a frame window with `s₀ + 2k ≤ Q.slot`
(`deadline_prefix_of_frameWindow_warm_at`), with a seed's floor `B.slot` replaced by `s₀ + k`: a
lock live at `Q` has slot at least `Q.slot − k ≥ s₀ + k`. The carry of the written locks of that
floor is a premise (`hX1`: later honest ballots extend each written lock's target;
`writtenAnyHeld_carry_warm` supplies it). -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- No child edge of a frame lies below the frame's finalized root: every tree block is above
`Φ.F` (`Rooted`), and slots increase along child edges. -/
private theorem not_child_below_frameF {n : Nat} {Φ : Frame n} (hΦ : Goldilocks.FrameOK Φ)
    {C D : Beacon n} {st : Status} (hC : C ∈ Φ.tree) (hD : D ∈ Φ.tree) (hCD : ChildBinds C D st)
    (h : Extends Φ ⟨D.root, .pending⟩ ⟨Φ.F.root, .pending⟩) : False := by
  obtain ⟨B, hB, hBr, hle⟩ := slot_le_of_extends hΦ.coherent.1 h hD rfl
  obtain rfl : B = Φ.F := hΦ.coherent.1 hB hΦ.rooted.1 hBr
  have hFC := (Goldilocks.Anc.slot_le hΦ.coherent (hΦ.rooted.2 C hC)).1
  have := hCD.2.1
  omega

/-- A refined path from a FULL or EMPTY node never returns to the PENDING node of its own root:
its first edge goes to a child, of a larger slot. -/
private theorem status_pending_of_extends_self {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {R : Nat} {s : Status}
    (h : Extends Φ ⟨R, s⟩ ⟨R, .pending⟩) : s = .pending := by
  rcases Relation.ReflTransGen.cases_head h with he | ⟨c, hc, hrest⟩
  · exact (Node.mk.inj he).2
  obtain ⟨B, hB, hBr, ⟨hs, -⟩ | ⟨hcs, C, hC, hCr, hBC⟩⟩ := hc
  · exact hs
  have hcC : c = ⟨C.root, .pending⟩ := by
    cases c; simp only [Node.mk.injEq] at hcs hCr ⊢; exact ⟨hCr.symm, hcs⟩
  rw [hcC] at hrest
  obtain ⟨B', hB', hB'r, hle⟩ := slot_le_of_extends hRoot hrest hC rfl
  obtain rfl : B' = B := hRoot hB' hB (hB'r.trans hBr.symm)
  have := hBC.2.1
  omega

/-- An honest proposer is honest at the cut before its proposal event. -/
private theorem honestProposal_cut (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) :
    HonestCut r (r.2.key Q.proposer) i := by
  have hil := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have hit : r.2.cutTime (i + 1) = slotStart r Q.slot := proposed_evtTime hQ.1
  exact ⟨hil.le, honestAt_of_le ((cutTime_le hv (Nat.le_succ i) hil).trans
    (by rw [hit]; linarith only [r.1.ΔAC_pos])) hQ.2⟩

/-- **At a deadline cast, an anchor below the proposer's finalized root and rooted in the cast frame
is the cast frame's finalized root, PENDING**: the cast store's finalized block is above the
proposer's (`proposer_finalized_below_call`) and every cast-frame block is above the cast store's
finalized block, so the three blocks are equal. -/
private theorem anchor_eq_cast_finalized {g : Time} {s₀ N : Nat} (hh : RunHealthy r g)
    (hn : 0 < (Model.pubOf r.1).n)
    (run : Goldilocks.Growing.FGLocalRun
      (epbsAC (FGProjection.RunCuts.sp ep r.1 hn)).genesisPayload
      (FGProjection.RunCuts.honestAt r.2)
      ((FGProjection.RunCuts.runTrace r.2 hn).HonestBlocksAt (FGProjection.RunCuts.honestAt r.2))
      (FGProjection.RunCuts.runTrace r.2 hn).projFG)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hs₀ : s₀ ≤ Q.slot) (hQN : Q.slot ≤ N)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h)
    (hy : r.2.point.HonestAt y q.time) (ht : q.time = slotStart r Q.slot + r.1.ΔAC)
    {ap : Node} (hapq : ∃ X ∈ q.frame.tree, X.root = ap.root)
    (hapF : RunExtends r ap
      ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩) :
    ap = ⟨q.frame.F.root, .pending⟩ := by
  have hv := hh.clean.1
  have hΔ := r.1.ΔAC_pos
  have hs₀Q : slotStart r s₀ ≤ slotStart r Q.slot := slotStart_le hs₀
  have hQN' : slotStart r Q.slot ≤ slotStart r N := slotStart_le hQN
  obtain ⟨pc, e, ℓ, hpe, -, -, hfr⟩ := cast_call_store hv hq hqh
  have hpc := (List.getElem?_eq_some_iff.mp hpe).1
  have hev : evtTime r j = q.time := (head_cast_sends hv hq hqh).2.1
  have hyj : r.2.point.HonestAt y (evtTime r j) := hev ▸ hy
  have hFF := proposer_finalized_below_call hh hn run hnet hQ (by linarith) hpc hyj
    (by rw [hev, ht]) (by rw [hev, ht]; linarith)
  have hsub := fgBeforeCall_honestBlocks hv (p := pc) (isCall_of_log_index hpc).1 hyj
  have hcoh := honestBlocks_coherent hh.clean
  obtain ⟨X, hX, hXr⟩ := hapq
  rw [hfr] at hX ⊢
  obtain ⟨X, ⟨hXt, hFX⟩, rfl⟩ := hX
  change X.root = ap.root at hXr
  have hap : ap = ⟨X.root, ap.status⟩ := by rw [hXr]
  obtain ⟨B, -, hE⟩ := runExtends_iff.mp hapF
  rw [hap] at hE
  obtain ⟨hi, hw⟩ := honestProposal_cut hv hQ
  have hFQ := store_subset_honestBlocks hv hi hw (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key Q.proposer) i)).1).1
  obtain ⟨T, hT, hTr, hXT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) hcoh.1 (hsub hXt) hE
  obtain rfl := hcoh.1 hT hFQ hTr
  have hStX := hFX.mono hsub
  have hXF := hXT.antisymm hcoh (hFF.trans hStX)
  have hXs := hStX.antisymm hcoh (hXT.trans hFF)
  rw [← hXF] at hE
  rw [hap, status_pending_of_extends_self hcoh.1 hE, ← hXs]
  rfl

/-- **The proposer's anchor**: it is below the proposal (`proposed_runExtends_of_walk`), and it is
below the proposer's finalized root or below an unexpired lock the proposer holds
(`proposer_anchor_source`). -/
private theorem proposer_anchor_run (hh : CleanRun r) {i k : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) {ap : Node} {dp : Node → Prop}
    (hpd : p.walkDomain = some (ap, dp)) :
    RunExtends r ap ⟨Q.root, .pending⟩ ∧
      (RunExtends r ap ⟨(Reads.atCut r (r.2.key Q.proposer) i).node.fg.F.root, .pending⟩ ∨
        ∃ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks,
          Q.slot ≤ L.slot + ep.k ∧ RunExtends r ap L.target) := by
  have hv := hh.1
  have hpos : 0 < Q.slot := by omega
  have hcut := honestProposal_cut hv hQ
  obtain ⟨-, hfrp, htp, -, -, -⟩ := proposed_read_walk r hQk hQ.1 hp hpk
  obtain ⟨-, hap, -, hwalk⟩ :=
    proposer_walk_head_eq (proposed_read_walkInput r hQk hQ.1 hp hpk) hpd
  constructor
  · have hapR : ∃ X ∈ p.frame.tree, X.root = ap.root := by
      rw [hap]; exact AC.anchor_root (sp := Family.params (Reads.atCut r (r.2.key Q.proposer) i))
        (deadline_proposer_frame_ok hQk hQ hp hpk).rooted.1
    obtain ⟨hb, hbr⟩ := AC.beacon_spec
      (sp := Family.params (Reads.atCut r (r.2.key Q.proposer) i)) hapR
    have hline := proposed_runExtends_of_walk hv hh.2 hQ.1 hpos
      (honestProposal_mem_honestBlocks hv hh.2 hQ hpos) hcut (x := ap)
    rw [hQk, ← hfrp, ← htp] at hline
    rw [← htp] at hwalk
    refine hline hapR ?_
    erw [hwalk]
    simpa only [hbr] using headWalk_extends ap _ _ _ _ dp _ _ _ ap.status hb
  · have hsrc := proposer_anchor_source hv hQ.1 hpos hcut.2
    dsimp only at hsrc
    rw [hQk] at hsrc
    rw [hap, hfrp, htp]
    rcases hsrc with hF | ⟨L, hL, hexp, -, -, hrun⟩
    · left
      have hFH := store_subset_honestBlocks hv hcut.1 hcut.2 (Goldilocks.Store.cache_invariants
        _ _ _ _ (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key Q.proposer) i)).1).1
      refine runExtends_iff.mpr ⟨_, hFH, ?_⟩
      rw [hF, ← proposalRead_fg_eq_atCut r (r.2.key Q.proposer) i k]
      exact .refl
    · have hLe := Family.lockExpiry_atCut r _ i L hL
      rw [Family.slot_slotStart] at hexp
      exact .inr ⟨L, hL, hQk ▸ hexp.trans hLe, hrun⟩

open Goldilocks Classical in
/-- **The deadline walk follows the proposer's prefix at a warm proposal's deadline cast**, at
`ts(Q.slot) + Δ`, with no input on the proposer's floor. When the proposer's anchor is its finalized
root, or a lock target moved to it, and is rooted in the cast frame, it is the cast frame's
finalized root (`anchor_eq_cast_finalized`), and every callback is vacuous. -/
theorem deadline_prefix_of_frameWindow_warm_at {g : Time} {s₀ N : Nat}
    (hh : RunHealthy r g)
    (hn : 0 < (Model.pubOf r.1).n)
    (run : Goldilocks.Growing.FGLocalRun
      (epbsAC (FGProjection.RunCuts.sp ep r.1 hn)).genesisPayload
      (FGProjection.RunCuts.honestAt r.2)
      ((FGProjection.RunCuts.runTrace r.2 hn).HonestBlocksAt (FGProjection.RunCuts.honestAt r.2))
      (FGProjection.RunCuts.runTrace r.2 hn).projFG)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hX1 : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      (l.fast = false → ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
        l ∈ (Reads.atCut r v n).node.ac.locks) → ∀ a j,
      EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC → l.slot < a.slot →
      RunExtends r l.target a.target)
    {i k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hQk : Q.slot = k + 1)
    (hQN : Q.slot ≤ N) (hwarm : s₀ + 2 * ep.k ≤ Q.slot)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time) (ht : q.time = slotStart r Q.slot + r.1.ΔAC)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer)
    {A : State (Fintype.card V)} {ap aq : Node} {dp dq : Node → Prop}
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hCS : CastState r y j q h A)
    (hpd : p.walkDomain = some (ap, dp)) (hqd : q.walkDomain = some (aq, dq))
    (hFrame : Goldilocks.FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hQu : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q)
    (hQV : Q ∈ q.frame.viableHeads)
    (hReady : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) :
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
  have hv := hh.clean.1
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  obtain ⟨hRun, hsrc⟩ := proposer_anchor_run hh.clean hQ hQk hp hpk hpd
  by_cases hapq : ∃ X ∈ q.frame.tree, X.root = ap.root
  swap
  · -- the anchor is not rooted in the cast frame: every callback is vacuous
    exact ⟨fun C D st _ hD _ _ hDa => (hapq (root_of_extends ⟨D, hD, rfl⟩ hDa)).elim,
      fun C D st _ hD _ _ hDa => (hapq (root_of_extends ⟨D, hD, rfl⟩ hDa)).elim,
      fun C hC hr _ => (hapq ⟨C, hC, hr.symm⟩).elim⟩
  rcases hsrc with hF | ⟨L, hL, hexp, hapL⟩
  · -- the anchor is the cast frame's finalized root: every callback is vacuous
    have hapE := anchor_eq_cast_finalized hh hn run hnet hg hQ (by omega) hQN hq hqh hy ht hapq hF
    exact ⟨fun C D st hC hD hCD _ hDa => (not_child_below_frameF hFrame hC hD hCD
        (hapE ▸ hDa)).elim, fun C D st hC hD hCD _ hDa => (not_child_below_frameF hFrame hC hD hCD
        (hapE ▸ hDa)).elim, fun C _ _ hst => (hst (by rw [hapE])).elim⟩
  -- the times of slot `k` and of the cast
  have h0k : slotStart r s₀ ≤ slotStart r (k - 1) := slotStart_le (by omega)
  have hkk : slotStart r (k - 1) ≤ slotStart r k := slotStart_le (by omega)
  have hQN' : slotStart r Q.slot ≤ slotStart r N := slotStart_le hQN
  have hQs : slotStart r Q.slot = slotStart r k + 4 * r.1.ΔAC := by
    rw [hQk]; simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hgm := le_max_left g 0
  have hcut := honestProposal_cut hv hQ
  have hil := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have hiQ : r.2.cutTime i ≤ slotStart r Q.slot :=
    (cutTime_le hv (Nat.le_succ i) hil).trans_eq (proposed_evtTime hQ.1)
  have hev : r.2.events[i]? =
      some (.tick (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))) := hQk ▸ hQ.1.1
  have hLk := ((AC.lockSlot_iff.mp (Family.lockSlot_proposalRead (ep := ep) r hv rfl hev).1).2 L
    ((locks_proposalRead (ep := ep) r hv rfl hev).symm ▸ hL)).1
  obtain ⟨S, E, hS, hE, hCount⟩ : ∃ S E : Finset (Fin (Fintype.card V)),
      (∀ x ∈ S, x ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
          ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
            Extends q.frame ap a.target)) ∧
      (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
      q.heads.participants.card + E.card < 2 * S.card := by
    rcases Nat.lt_or_eq_of_le hLk with hlt | hLk
    · -- an older lock: a written lock of floor `s₀ + k`, extended by every honest slot-`k` HEAD
      obtain ⟨v₀, k₀, q₀, x₀, hW₀, hko₀, hfw₀⟩ := lock_writer_atCut_fast hv hcut.1 hcut.2 hL
      have hLW : WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) L i :=
        ⟨⟨v₀, k₀, q₀, x₀, hW₀, hko₀, hfw₀⟩, by omega, hcut.1, by linarith⟩
      obtain ⟨S, hcount, hS⟩ := deadline_prefix_honest_cover_of_service hv hh.clean.2 hh.healthy
        hnet hb hq hqh hy (hhs.trans hQk) (by linarith) (by omega) (by linarith) hCS hapq
        fun a e ha has _ => by
          have h1 := (emittedAt_time hv ha).2
          rw [has] at h1
          change _ ≤ slotStart r k + r.1.ΔAC at h1
          exact runExtends_trans hapL
            (hX1 L i hLW (fun _ => ⟨_, hcut.1, hcut.2, hL⟩) a e ha (by linarith) (by omega))
      refine ⟨S, ∅, fun x hx => ?_, fun x hx hlt => ?_, by simpa using hcount⟩
      · obtain ⟨hpart, a, ha, hsig, hsup, hext, -⟩ := hS x hx
        exact ⟨hpart, Or.inr ⟨a, ha, hsig, hsup, hext⟩⟩
      · obtain ⟨-, a, -, -, -, -, huniq⟩ := hS x hx
        obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp hlt
        rw [Finset.mem_filter] at hb hc
        exact (hbc ((huniq b hb.1 hb.2).trans (huniq c hc.1 hc.2).symm)).elim
    · -- a lock of slot `k`: the cover of its writer's tally
      have : Nonempty V := ⟨r.2.key Q.proposer⟩
      have hgk : g ≤ slotStart r k := by linarith
      refine deadline_prefix_same_slot_cover hh hnet hb
        (committeeHonestHalf_of_healthy_gst hv hh.healthy hgk) le_rfl hgk hQ hQk hLk ?_ hapL hq hqh
        hhs hy (by linarith) hCS hapq
      change L ∈ (proposalRead ep r i (r.2.key Q.proposer) (slotStart r Q.slot)).node.ac.locks
      have hStart : slotStart r Q.slot = 4 * r.1.ΔAC * (k + 1 : Nat) := by rw [hQk]; rfl
      rwa [Family.locks_proposalRead r hv hStart hQ.1.1]
  obtain ⟨ev, hevj, hevt⟩ := cast_event r hv hq hqh
  have hjt : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, hevj] using hevt
  have hLine : Extends q.frame ap ⟨Q.root, .pending⟩ :=
    runExtends_in_cast hv hh.clean.2 hq hqh (List.getElem?_eq_some_iff.mp hevj).1 (hjt ▸ hy) hRun
      hapq ⟨Q, hQu.1, rfl⟩
  have hDomain := deadline_prefix_domain hA hqd hFrame hBound hQu hQV hLine fun C hC hCQ => by
    obtain ⟨E', hE', hb', τ, -, hτ⟩ := hReady C hC hCQ
    exact ⟨E', hE', hb', τ, hτ⟩
  exact deadline_prefix_of_cover hFrame.coherent.1 S E hS hE hCount hDomain

end Consensus.EpbsGoldilocks

end
