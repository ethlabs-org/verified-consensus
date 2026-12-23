module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderWindowNode
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Rise
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

/-! # `report_follow` from the same-reader midpoint and the fast-lock carry

`reportFollow_of_heads_locks` for one run and one frame window; `acHealing_report_follow` states it
for all runs. A reader honest at the close `ts(B.slot + 1) + 2Δ` of a warm honest proposal `B`
reports a raw source `R` above `B`, holding `B`'s PENDING fast lock of slot `B.slot` at the
report (`SameReaderReport`, the same-reader midpoint; D2's `same_reader_report_of_close_inputs`
from the close inputs). A later honest proposal then extends `R`: below its frame's finalized
block it does trivially (`proposal_head_of_report_below_floor`), and otherwise by the fast-lock
carry of the report's own source lock (`followAboveFinality_of_carry`). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks

/-- **Named input: the same-reader midpoint.** In the window, every reader honest at the close
`ts(B.slot + 1) + 2Δ` of a warm honest proposal `B` logs, at its close tick, a report whose raw
source `R` is an honest block above `B`, with `B`'s PENDING fast lock of slot `B.slot`, unexpired
at `B.slot + 1`, in the report's pre-call state (the conclusion of D2's
`same_reader_report_of_close_inputs`). -/
def SameReaderReport (r : (epbsSystem ep V).Run) (s₀ N : Nat) : Prop :=
  ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
  ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
  ∃ j q Φ E R, ReportEntry r y j q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
    R ∈ HonestBlocks r ∧ evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
    Anc (HonestBlocks r) B R ∧
    ∃ e expiry, (eventLog r y j)[q]? = some e ∧
      (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e.acPre.locks ∧ B.slot + 1 ≤ expiry

/-- **`report_follow` for one run and window**, from the same-reader midpoint and the
frame-window fast-lock carry: the conclusion of `acHealing_report_follow`. -/
theorem reportFollow_of_parts {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hsame : SameReaderReport r s₀ N)
    (carry : WindowFastCarry r g b s₀ N M top J) :
    RunHealthy r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
    FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
    ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
    ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
      evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧ Anc (HonestBlocks r) B R ∧
      ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
      ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
        e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
      slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
      ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
        Anc (HonestBlocks r) R D := by
  intro hrun hnet hcatch hb hW hg hNb i B hB hwarm hBN y hy
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨j, q, Φ, E, R, hrep, hR, hRE, hRH, hjt, hBR, hlock⟩ := hsame i B hB hwarm hBN y hy
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  refine ⟨j, q, Φ, E, R, hrep, hR, hRE, hRH, ?_, le_of_eq hjt, hBR, ?_⟩
  · rw [hjt]
    unfold slotStart
    push_cast
    linarith only [hΔ]
  intro w k hw e he ℓ hc hcall d h hd hk hkN
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hf := acCall_frame_eq_replay hp hc
  by_cases hfloor : Anc (HonestBlocks r) R ℓ.frame.F
  · exact proposal_head_of_report_below_floor hrun.1.1 hw hp hc hf hfloor hd
  · exact followAboveFinality_of_carry carry hrun hnet hcatch hb hW hg hNb i B hB hwarm hBN
      y j q Φ E R hyj hjt hrep hR hRE hRH hBR hlock w k p e ℓ hw hp hc hcall hf d h hd hk hkN
      hfloor

/-! ### The midpoint from the close inputs -/

/-- **Named input: the proposal is a viable head at the close report's store.** At every honest
`.toFG` call of the close tick of `B`, `B` is a viable head of the replayed store (from
`rooted_viable_at_close_of_signed_admission` and the proposal height). -/
def CloseViable (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop :=
  ∀ y j q (e : LogEntry (Family.params (Reads.atCut r y j)))
    (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
    r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) →
    r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    (eventLog r y j)[q]? = some e → e.cut = .ac ℓ → ℓ.call = .toFG →
    B ∈ (fgBeforeCall r y j q).toFrame.viableHeads

/-- **Named input: the close tick installs `B`'s regular fast lock** (the conclusion of D2's
`final_anchor_regular_lock`, whose HEAD premise is `HeadsTargetProposal r B`): the first logged
call of every honest close tick of `B` leaves `B`'s PENDING fast lock of slot `B.slot`,
unexpired at `B.slot + 1`. -/
def CloseLock (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop :=
  ∀ y j, r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) →
    r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    ∃ e expiry, (eventLog r y j)[0]? = some e ∧
      (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e.acPost.locks ∧
      B.slot + 1 ≤ expiry

/-- **The same-reader midpoint from the close inputs** (D2's
`same_reader_report_of_close_inputs`): in a warm window of a healthy run, a close lock and close
viability for every warm honest proposal give `SameReaderReport`. -/
theorem sameReaderReport_of_close {g b : Time} {s₀ N : Nat} (hh : RunHealthy r g)
    (hb : b ≤ r.2.horizon) (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    (hview : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      CloseViable r B)
    (hlock : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      CloseLock r B) :
    SameReaderReport r s₀ N := by
  intro i B hB hwarm hBN y hy
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hgs : max g 0 ≤ slotStart r B.slot := by
    have := hmono (show s₀ ≤ B.slot by omega)
    linarith only [hg, this, hΔ]
  have hz : slotStart r (B.slot + 1) + 2 * r.1.ΔAC ≤ r.2.horizon := by
    have := hmono hBN
    linarith only [this, hNb, hb]
  refine same_reader_report_of_close_inputs hh hgs hz hy ?_
  intro j q e₀ e ℓ hj h₀ he hc ht
  obtain ⟨e', expiry, h₀', hl, hexp⟩ := hlock i B hB hwarm hBN y j hj hy
  obtain rfl : e' = e₀ := Option.some.inj (h₀'.symm.trans h₀)
  have htime : evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, hj, Model.Event.time]
  have hslot : (Family.params (Reads.atCut r y j)).slot (evtTime r j) = B.slot + 1 := by
    refine ProtocolBlocks.slot_of_mem _ (B.slot + 1) ?_ ?_
    · change 4 * r.1.ΔAC * ((B.slot + 1 : Nat) : Int) ≤ evtTime r j
      rw [htime]; unfold slotStart; linarith only [hΔ]
    · change evtTime r j < 4 * r.1.ΔAC * ((B.slot + 1 + 1 : Nat) : Int)
      rw [htime]; unfold slotStart; push_cast; linarith only [hΔ]
  exact ⟨hview i B hB hwarm hBN y j q e ℓ hj hy he hc ht, expiry, hl, by omega, by omega⟩

/-- **Named input: the proposal's own accepted cut, with its height** (the
conclusion of `own_proposal_height` at the proposer's event at `ts(B.slot)`, with the
AC call that follows the accepted block cut). -/
def ProposalAcceptHeight (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop :=
  ∃ (k q : Nat) (e : LogEntry (Family.params (Reads.atCut r (r.2.key B.proposer) k))),
    evtTime r k = slotStart r B.slot ∧ (eventLog r (r.2.key B.proposer) k)[q]? = some e ∧
    e.cut = .fg (.block B true) ∧ q + 1 < (eventLog r (r.2.key B.proposer) k).length ∧
    (fgBeforeCall r (r.2.key B.proposer) k q).hmax - 1 ≤
      ((fgBeforeCall r (r.2.key B.proposer) k (q + 1)).σ B.root).h ∧
    (fgBeforeCall r (r.2.key B.proposer) k q).hj <
      ((fgBeforeCall r (r.2.key B.proposer) k (q + 1)).σ B.root).h

theorem proposalAcceptHeight_iff {B : Beacon (Fintype.card V)} : ProposalAcceptHeight r B ↔
    ∃ (k q : Nat) (e : LogEntry (Family.params (Reads.atCut r (r.2.key B.proposer) k))),
      evtTime r k = slotStart r B.slot ∧ (eventLog r (r.2.key B.proposer) k)[q]? = some e ∧
      e.cut = .fg (.block B true) ∧ q + 1 < (eventLog r (r.2.key B.proposer) k).length ∧
      (fgBeforeCall r (r.2.key B.proposer) k q).hmax - 1 ≤
        ((fgBeforeCall r (r.2.key B.proposer) k (q + 1)).σ B.root).h ∧
      (fgBeforeCall r (r.2.key B.proposer) k q).hj <
        ((fgBeforeCall r (r.2.key B.proposer) k (q + 1)).σ B.root).h := Iff.rfl

/-- **The proposal is a viable head at every call store of the close event** (D2's
`rooted_viable_at_close_of_signed_admission`), in a frame window of a healthy, served run. At
`p = 0` this roots `B` in the reader's store at the start of the close tick. -/
theorem closeViable_at_of_proposalHeight {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g) (hnet : NetService r g b)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) (hph : ProposalAcceptHeight r B) {y : V} {j p : Nat}
    (hj : r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC))
    (hp : p < (eventLog r y j).length) :
    B ∈ (fgBeforeCall r y j p).toFrame.viableHeads := by
  obtain ⟨k, q, e', hkt, he', hcut, hq, hpred, hstrict⟩ := hph
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hjt : evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, hj, Model.Event.time]
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hsB := hmono hs
  have hBN' := hmono hBN
  have hx : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r k) := by
    refine fun hf => hB.2 (r.2.point.faultyAt_mono ?_ hf)
    rw [hkt]; linarith only [hΔ]
  exact rooted_viable_at_close_of_signed_admission hW hh he' hcut hq hx hp (hjt ▸ hy)
    (by rw [hkt]; exact hsB) (by rw [hkt]; linarith only [hBN', hstep, hΔ])
    (by rw [hjt]; linarith only [hsB, hstep, hΔ]) (by rw [hjt]; linarith only [hBN'])
    hpred hstrict hnet (by rw [hjt]; linarith only [hBN', hNb])
    (by
      rw [hkt, hjt]
      have hm : max (slotStart r B.slot) (max g 0) = slotStart r B.slot :=
        max_eq_left (by linarith only [hg, hsB, hΔ])
      rw [hm]
      linarith only [hstep, hΔ])

/-- **Close viability from the proposal height** in a frame window of a healthy, served run. -/
theorem closeViable_of_proposalHeight {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g) (hnet : NetService r g b)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) (hph : ProposalAcceptHeight r B) : CloseViable r B :=
  fun _ _ _ _ _ hj hy he _ _ => closeViable_at_of_proposalHeight hh hnet hW hg hNb hB hs hBN hph
    hj hy (List.getElem?_eq_some_iff.mp he).1

open Goldilocks FGProjection.RunCuts in
/-- **A justified height reaches an honest reader within one delay.** A node honest at event `k`
had justified height `h` in some store of that event. Every honest call one delay later, counted
from GST, starts from a store whose justified height is at least `h`. The holder may turn faulty
after `k`. -/
private theorem hj_le_after_service {g z : Time} (hh : RunHealthy r g) (hnet : NetService r g z)
    {x : V} {k q : Nat} (hk : k < r.2.events.length) (hx : r.2.point.HonestAt x (evtTime r k))
    {y : V} {j : Nat} (hc : IsCall r y j) (hy : r.2.point.HonestAt y (evtTime r j))
    (hjz : evtTime r j ≤ z) (hd : max (evtTime r k) (max g 0) + r.1.ΔAC ≤ evtTime r j) :
    (fgBeforeCall r x k q).hj ≤ (Reads.atCut r y j).node.fg.hj := by
  have hv := hh.clean.1
  have hrx := reachable_fgBeforeCall (r := r) x k q
  have hry := reachable_fgBeforeCall (r := r) y j 0
  have hsx := fgBeforeCall_honestBlocks (p := q) hv hk hx
  have hsy := fgBeforeCall_honestBlocks (p := 0) hv hc.1 hy
  have hcoh := held_coherent r hv hh.clean.2 (S := HonestBlocks r)
    fun _ ⟨v, l, _, _, _, _, _, hv⟩ => mem_heldBlocks.mpr ⟨v, l, hv⟩
  have hst : fgBeforeCall r y j 0 = (Reads.atCut r y j).node.fg := by simp [fgBeforeCall]
  rw [← hst]
  obtain ⟨-, -, -, ⟨K, hK, -, hKj⟩, -⟩ := Store.cache_invariants _ _ _ _ hrx
  by_contra! hlow
  have hF := (ProtocolBlocks.F_anc_of_hj_lt_of_safe hry hrx hcoh hsy hsx
    (hh.healthy.certsAgree.beforeCall hv hc.1 hy hk hx 0 q) hK
    (hlow.trans (hKj ▸ ProtocolBlocks.hj_lt_h hrx hK))).mono hsx
  have hKy : K ∈ (fgBeforeCall r y j 0).tree := by
    rcases held_atCut_source x (k + 1) ((fgBeforeCall_tree_bounds x k q).2 hK) with hg | ⟨m, hm, ha⟩
    · rw [hg]
      exact ProtocolBlocks.genesis_mem hry
    have hmk := evtTime_mono hv (Nat.lt_succ_iff.mp hm) hk
    have hdl : deadline r y j (max (evtTime r m) g) r.1.ΔAC ≤ evtTime r j :=
      (healthy_deadline_le hh).trans ((add_le_add_left (max_le_max_right _ hmk) _).trans hd)
    obtain ⟨l, hl, hacc, htime⟩ := hnet.block x m K
      (fun hf => hx (r.2.faultyAt_mono hmk hf)) (Or.inl ha) y j hy hc hjz hdl (hst ▸ hF)
    have hlj : l < j := lt_of_le_of_ne hl fun h => (h ▸ htime).not_ge hdl
    exact hst.symm ▸ held_atCut_mono y hlj (accepted_mem_post hacc)
  have hσ := ProtocolBlocks.σ_eq_of_mem hrx hry hcoh.1 hsx hsy hK hKy
  have hle := hj_le_cache_of_agree hry
    (hh.healthy.certsAgree.beforeCall hv hc.1 hy hc.1 hy 0 0) hKy
  rw [← hσ, hKj] at hle
  exact (not_le_of_gt hlow) hle

open Goldilocks in
/-- **The post-event floor of an honest reader is below a block at the window's height.** Let
`B` be held by an honest store at height at least `M - 1`, at least `M` when the window is at
its top, and positive. Then the finalized block after a call of `y`, honest and inside the frame
window at least one delay after its start, is an ancestor of `B`. The finality pair of that store
has a signer honest when it signed, whose pair is at most its own justified height at that call
(`fin_le_hj_of_signAt`). If that call is in the window, the window bounds it by `M - 2` below the
top and by `M - 1` at the top. If it is before the window, the justified height has reached `y` by
the event (`hj_le_after_service`), and the window bounds that of `y`. No honesty of `y` after the
event is used. -/
theorem closePostFloor_of_frameWindow {g z lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g) (hnet : NetService r g z)
    (hW : FrameWindow r lo hi M top J)
    {x : V} {k q : Nat} {B : Beacon (Fintype.card V)} (hq : q < (eventLog r x k).length)
    (hx : r.2.point.HonestAt x (evtTime r k)) (hB : B ∈ (fgBeforeCall r x k q).tree)
    (hBh : M - 1 ≤ ((fgBeforeCall r x k q).σ B.root).h)
    (htop : top → M ≤ ((fgBeforeCall r x k q).σ B.root).h)
    (hpos : 0 < ((fgBeforeCall r x k q).σ B.root).h)
    {y : V} {i : Nat} (hc : IsCall r y i) (hy : r.2.point.HonestAt y (evtTime r i))
    (hlo : lo + r.1.ΔAC ≤ evtTime r i) (hhi : evtTime r i ≤ hi) (hiz : evtTime r i ≤ z)
    (hgt : max g 0 ≤ lo) :
    Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F B := by
  have hil := hc.1
  rw [← CallReplayFull (r := r) y i]
  have hry := reachable_fgBeforeCall (r := r) y i (eventLog r y i).length
  obtain ⟨X, hX, hF⟩ := (Goldilocks.Store.cache_invariants _ _ _ _ hry).2.2.2.2.2.2
  refine close_floor_anc_of_low_finalized hh hq hx hB hil hy hX hF ?_
  by_cases h0 : ((fgBeforeCall r y i (eventLog r y i).length).σ X.root).hF = 0
  · omega
  obtain ⟨C, hC, a, ha, hrow, hfin⟩ := close_finality_row
    (certRows_beforeCall hh.clean (faultyShort_iff.2 fun hn => (hh.healthy.quorum hn).faulty)
      ⟨hil, hy⟩ _) hX hF (by omega)
  obtain ⟨k', hk', hs, hvk⟩ := honestRow_iff.mp hrow
  have hk'l : k' < r.2.events.length := hk'.trans hil
  have hk'i := evtTime_mono hh.clean.1 hk'.le hil
  obtain ⟨q', hq'l, hq'⟩ := fin_le_hj_of_signAt hh.clean hh.healthy.certsAgree hs hvk hfin
  -- The window bounds the justified height at any honest call inside it.
  have hbound : ∀ w m p, p < (eventLog r w m).length →
      r.2.point.HonestAt w (evtTime r m) → lo ≤ evtTime r m → evtTime r m ≤ hi →
      ((fgBeforeCall r y i (eventLog r y i).length).σ X.root).hF ≤ (fgBeforeCall r w m p).hj →
      ((fgBeforeCall r y i (eventLog r y i).length).σ X.root).hF <
        ((fgBeforeCall r x k q).σ B.root).h := by
    intro w m p hp hm hml hmh hle
    obtain ⟨hmax, htopi, -⟩ := hW _ m p hp hm hml hmh
    have hlt := ProtocolBlocks.hj_lt_hmax_of_reachable
      (reachable_fgBeforeCall (r := r) w m p)
    by_cases ht : top
    · have := htop ht
      omega
    · have hne : (fgBeforeCall r w m p).hmax ≠ (fgBeforeCall r w m p).hj + 1 :=
        fun he => ht (htopi.mp he)
      omega
  by_cases hk'lo : lo ≤ evtTime r k'
  · exact hbound _ k' q' hq'l hvk hk'lo (hk'i.trans hhi) hq'
  -- A justified height from before the window has reached the reader.
  have hΔ := r.1.ΔAC_pos
  refine hbound y i 0 (List.length_pos_iff.mpr hc.2) hy (by linarith only [hlo, hΔ]) hhi
    (hq'.trans ((hj_le_after_service hh hnet hk'l hvk hc hy hiz ?_).trans_eq
      (by simp [fgBeforeCall])))
  exact (add_le_add_left (max_le (not_le.mp hk'lo).le hgt) _).trans hlo

/-- **The post-tick floor at the close of a proposal**, from its accepted height, in a frame
window through the close of the last slot `N`. -/
theorem closePostFloor_of_proposalHeight {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g) (hnet : NetService r g b)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) (hph : ProposalAcceptHeight r B) {y : V} {j : Nat}
    (hj : r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) :
    Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F B := by
  obtain ⟨k, q, e', hkt, he', hcut, hq, hpred, hstrict⟩ := hph
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hjt : evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC := evtTime_of_getElem hj
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hsB := hmono hs
  have hBN' := hmono hBN
  have hx : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r k) := by
    refine fun hf => hB.2 (r.2.point.faultyAt_mono ?_ hf)
    rw [hkt]; linarith only [hΔ]
  obtain ⟨hmax, htopi, -⟩ := hW _ k q (by omega) hx (by rw [hkt]; exact hsB)
    (by rw [hkt]; linarith only [hBN', hstep, hΔ])
  have hB' : B ∈ (fgBeforeCall r (r.2.key B.proposer) k (q + 1)).tree := by
    obtain ⟨_, _, _, _, _, _, hblocks, _, _⟩ :=
      Goldilocks.Store.onBlock_fields (fgBeforeCall_of_accepted_block he' hcut)
    change (fgBeforeCall r (r.2.key B.proposer) k (q + 1)).blocks B.root = some B
    rw [hblocks, Function.update_self]
    rfl
  refine closePostFloor_of_frameWindow hh hnet hW hq hx hB' (by omega)
    (fun ht => by have := htopi.mpr ht; omega) (by omega) (Family.tick_isCall hh.clean.1 hj)
    (hjt ▸ hy) (by rw [hjt]; linarith only [hsB, hstep, hΔ]) (by rw [hjt]; linarith only [hBN'])
    (by rw [hjt]; linarith only [hBN', hNb])
    (by linarith only [hg, hΔ])

/-- **Named input: the close reader's live locks are comparable with the proposal** (the
`hlocks` premise of `final_anchor_regular_lock_of_emitted`; D2's
`close_stored_locks_of_nodesComparable`, fed by the reader-locks conclusion at the close tick). -/
def CloseStoredLocks (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop :=
  ∀ y j, r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) →
    r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    ∀ l ∈ (Reads.atCut r y j).node.ac.locks,
      (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.expiry →
      (∃ X ∈ (eraseFrame (Reads.atCut r y j).node.fg.toFrame).tree, X.root = l.target.root) →
      Extends (eraseFrame (Reads.atCut r y j).node.fg.toFrame) ⟨B.root, .pending⟩ l.target ∨
        Extends (eraseFrame (Reads.atCut r y j).node.fg.toFrame) l.target ⟨B.root, .pending⟩

theorem closeStoredLocks_iff {B : Beacon (Fintype.card V)} : CloseStoredLocks r B ↔
    ∀ y j, r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) →
      r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∀ l ∈ (Reads.atCut r y j).node.ac.locks,
        (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.expiry →
        (∃ X ∈ (eraseFrame (Reads.atCut r y j).node.fg.toFrame).tree, X.root = l.target.root) →
        Extends (eraseFrame (Reads.atCut r y j).node.fg.toFrame) ⟨B.root, .pending⟩ l.target ∨
          Extends (eraseFrame (Reads.atCut r y j).node.fg.toFrame) l.target
            ⟨B.root, .pending⟩ := Iff.rfl

/-- **The close lock of a warm honest proposal** (D2's `final_anchor_regular_lock_of_emitted`),
in a frame window through the close of the last slot: the proposal is rooted
in the reader's store at the close (`closeViable_at_of_proposalHeight`), the post-tick floor
is below it (`closePostFloor_of_proposalHeight`), and every HEAD of its slot targets it. -/
theorem closeLock_of_proposalHeight {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) (hph : ProposalAcceptHeight r B) (hcasts : HeadsTargetProposal r B)
    (hlocks : CloseStoredLocks r B) : CloseLock r B := by
  intro y j hj hy
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hsB := hmono hs
  have hBN' := hmono hBN
  have hjt : evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC := evtTime_of_getElem hj
  have hlen : 0 < (eventLog r y j).length :=
    List.length_pos_iff.mpr (Family.tick_isCall hh.clean.1 hj).2
  have hV := closeViable_at_of_proposalHeight hh hnet hW hg hNb hB hs hBN hph hj hy hlen
  have hpos : 0 < s₀ := by
    by_contra! h0
    obtain rfl : s₀ = 0 := by omega
    have : slotStart r 0 = 0 := by simp [slotStart]
    linarith only [hg, le_max_right g 0, this, hΔ]
  have hgen : B.root ≠ ep.genesisRoot := by
    obtain ⟨-, o, -, item, -, -, hBi⟩ := hB.1
    rw [hBi]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash item) ≠ _
    unfold Wire.taggedRoot
    split <;> omega
  have hprev : slotStart r B.slot = slotStart r (B.slot - 1) + 4 * r.1.ΔAC := by
    have h1 : B.slot = B.slot - 1 + 1 := by omega
    conv_lhs => rw [h1]
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  refine final_anchor_regular_lock_of_emitted hh hnet hb (by omega)
    (by linarith only [hprev, hg, hsB, le_max_left g 0])
    (by linarith only [hg, hsB, hΔ]) (by linarith only [hBN', hstep, hNb, hΔ]) hj (hjt ▸ hy) hgen
    ⟨hV.1, hV.2.1⟩
    (closePostFloor_of_proposalHeight hh hnet hW hg hNb hB hs hBN hph hj hy)
    (headsTargetProposal_iff.mp hcasts) (hlocks y j hj hy)

/-- **`report_follow` for one run and window from its remaining inputs**: the proposal
heights, the HEAD targets and the close readers' stored locks of the warm honest proposals,
and the frame-window fast-lock carry: the conclusion of `acHealing_report_follow` for one
run and window. -/
theorem reportFollow_of_close_inputs {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g) (hnet : NetService r g b)
    (hcatch : CatchRun r g (2 * r.1.ΔAC)) (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    (hph : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ProposalAcceptHeight r B)
    (hcasts : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      HeadsTargetProposal r B)
    (hlocks : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      CloseStoredLocks r B)
    (carry : WindowFastCarry r g b s₀ N M top J) :
    ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
    ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
      evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧ Anc (HonestBlocks r) B R ∧
      ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
      ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
        e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
      slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
      ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
        Anc (HonestBlocks r) R D := by
  have hsame := sameReaderReport_of_close hh hb hg hNb
    (fun i B hB hw hBN => closeViable_of_proposalHeight hh hnet hW hg hNb hB (by omega) hBN
      (hph i B hB hw hBN))
    (fun i B hB hw hBN => closeLock_of_proposalHeight hh hnet hb hW hg hNb hB (by omega) hBN
      (hph i B hB hw hBN) (hcasts i B hB hw hBN) (hlocks i B hB hw hBN))
  exact reportFollow_of_parts hsame carry hh hnet hcatch hb hW hg hNb

/-- **`report_follow` for one run and window from the HEAD targets, the close readers' stored
locks and the fast-lock carry**: `reportFollow_of_close_inputs`, with the proposal heights from
D2's `own_proposal_height_index_of_healthy`. -/
theorem reportFollow_of_heads_locks {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g) (hnet : NetService r g b)
    (hcatch : CatchRun r g (2 * r.1.ΔAC)) (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    (hcasts : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      HeadsTargetProposal r B)
    (hlocks : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      CloseStoredLocks r B)
    (carry : WindowFastCarry r g b s₀ N M top J) :
    ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
    ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
      evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧ Anc (HonestBlocks r) B R ∧
      ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
      ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
        e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
      slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
      ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
        Anc (HonestBlocks r) R D :=
  reportFollow_of_close_inputs hh hnet hcatch hb hW hg hNb
    (fun i _ hB _ _ => proposalAcceptHeight_iff.mpr ⟨i, own_proposal_height_index_of_healthy hh hB⟩)
    hcasts hlocks carry

end Consensus.EpbsGoldilocks

end
