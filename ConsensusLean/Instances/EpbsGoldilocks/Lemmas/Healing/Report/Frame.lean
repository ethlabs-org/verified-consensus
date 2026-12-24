module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.EventRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Finalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

/-! # The source of a logged healing report

The AC chooses in the payment-erased frame. The report contract names a
representative in the raw pre-call frame, not necessarily the erased beacon.
-/

public section

namespace Consensus.EpbsGoldilocks

private theorem toFG_mem_erased_frame {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {B : Beacon sp.n} (h : ((epbsAC sp).toFG A Φ t).2 = some B) :
    B ∈ (eraseFrame Φ).tree := by
  simp only [epbsAC] at h
  split at h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨⟨W, hW, hr, -⟩, -⟩, -⟩ := Confirmation.deepest_spec hx
    exact (AC.beacon_spec ⟨W, hW.1, hr⟩).1
  · contradiction

variable {rh : Nat} {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {y : V} {i p : Nat} {B : Beacon (Fintype.card V)}

/-- Ancestry among honest blocks, read in the store before a call of an honest event. -/
private theorem call_anc (hc : CleanRun r) (hi : i < r.2.events.length)
    (hy : r.2.point.HonestAt y (evtTime r i)) {A : Beacon (Fintype.card V)}
    (h : Goldilocks.Anc (HonestBlocks r) A B) (hB : B ∈ (fgBeforeCall r y i p).tree) :
    (fgBeforeCall r y i p).Anc A B :=
  ProtocolBlocks.anc_of_anc_universe (reachable_fgBeforeCall y i p) (honestBlocks_coherent hc)
    (fgBeforeCall_honestBlocks hc.1 hi hy) h hB

/-- The stores before two calls of honest events agree on a block they both hold. -/
private theorem call_σ (hc : CleanRun r) {x : V} {k q : Nat} (hk : k < r.2.events.length)
    (hi : i < r.2.events.length) (hx : r.2.point.HonestAt x (evtTime r k))
    (hy : r.2.point.HonestAt y (evtTime r i)) (hBx : B ∈ (fgBeforeCall r x k q).tree)
    (hBy : B ∈ (fgBeforeCall r y i p).tree) :
    (fgBeforeCall r x k q).σ B.root = (fgBeforeCall r y i p).σ B.root :=
  ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall x k q) (reachable_fgBeforeCall y i p)
    (honestBlocks_coherent hc).1 (fgBeforeCall_honestBlocks hc.1 hk hx)
    (fgBeforeCall_honestBlocks hc.1 hi hy) hBx hBy

/-- An accepted block is in the store after its call. -/
private theorem mem_after_accept {q : Nat} {e : LogEntry (Family.params (Reads.atCut r y i))}
    (he : (eventLog r y i)[q]? = some e) (hc : e.cut = .fg (.block B true)) :
    B ∈ (fgBeforeCall r y i (q + 1)).tree := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ :=
    Goldilocks.Store.onBlock_fields (fgBeforeCall_of_accepted_block he hc)
  change (fgBeforeCall r y i (q + 1)).blocks B.root = some B
  rw [h, Function.update_self]
  rfl

open Goldilocks FGProjection.RunCuts in
/-- The predecessor-height witness stays viable at every honest call in the window
that holds it. At a tight cut, the common justification must lie below it. -/
theorem isViable_of_frameWindow {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hclean : CleanRun r) (hp : p < (eventLog r y i).length)
    (hy : r.2.point.HonestAt y (evtTime r i)) (hl : lo ≤ evtTime r i) (hh : evtTime r i ≤ hi)
    (hB : B ∈ (fgBeforeCall r y i p).tree) :
    let st := fgBeforeCall r y i p
    M - 1 ≤ (st.σ B.root).h →
    (top → (st.σ B.root).h = M - 1 → Anc (HonestBlocks r) J B) → st.IsViable B := by
  intro st hprev hJ
  obtain ⟨hM, ht, hroot⟩ := hwindow y i p hp hy hl hh
  change st.hmax = M at hM
  change st.hmax = st.hj + 1 ↔ top at ht
  have hj : st.hj < st.hmax :=
    ProtocolBlocks.hj_lt_hmax_of_reachable (reachable_fgBeforeCall (r := r) y i p)
  refine (Store.isViable_iff st B).2 ?_
  rw [hM]
  by_cases hb : M ≤ (st.σ B.root).h
  · exact Or.inl hb
  have hpred : (st.σ B.root).h = M - 1 := by omega
  refine Or.inr ⟨by omega, ?_⟩
  by_cases htop : top
  · exact Or.inr ((hroot htop).symm ▸
      call_anc hclean (isCall_of_log_index hp).1 hy (hJ htop hpred) hB)
  · have := mt ht.1 htop
    exact Or.inl (by omega)

open Goldilocks FGProjection.RunCuts in
/-- A viable block from one call stays viable wherever it is held in the same
window. The cached justification is the same at both tight cuts. -/
theorem isViable_transfer_of_frameWindow {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hclean : CleanRun r) {x k q}
    (hq : q < (eventLog r x k).length) (hp : p < (eventLog r y i).length)
    (hx : r.2.point.HonestAt x (evtTime r k)) (hy : r.2.point.HonestAt y (evtTime r i))
    (hxl : lo ≤ evtTime r k) (hxh : evtTime r k ≤ hi)
    (hyl : lo ≤ evtTime r i) (hyh : evtTime r i ≤ hi)
    (hBx : B ∈ (fgBeforeCall r x k q).tree) (hBy : B ∈ (fgBeforeCall r y i p).tree)
    (hV : (fgBeforeCall r x k q).IsViable B) : (fgBeforeCall r y i p).IsViable B := by
  obtain ⟨hM, ht, hroot⟩ := hwindow x k q hq hx hxl hxh
  have hj := ProtocolBlocks.hj_lt_hmax_of_reachable (reachable_fgBeforeCall (r := r) x k q)
  have he := congrArg FG.ChainState.h (call_σ hclean (isCall_of_log_index hq).1
    (isCall_of_log_index hp).1 hx hy hBx hBy)
  refine isViable_of_frameWindow hwindow hclean hp hy hyl hyh hBy ?_ fun htop _ => ?_
  all_goals rcases (Store.isViable_iff (fgBeforeCall r x k q) B).1 hV with h | ⟨h, hg | ha⟩
  · omega
  · omega
  · omega
  · omega
  · have := ht.2 htop
    omega
  · exact hroot htop ▸ Anc.mono
      (fgBeforeCall_honestBlocks hclean.1 (isCall_of_log_index hq).1 hx) ha

open Goldilocks FGProjection.RunCuts in
/-- A viable witness in the window lies above the other call's floor, without
assuming that the other reader has received the witness yet. -/
theorem floor_anc_of_frameWindow {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hclean : CleanRun r) {x k q}
    (hq : q < (eventLog r x k).length) (hp : p < (eventLog r y i).length)
    (hx : r.2.point.HonestAt x (evtTime r k)) (hy : r.2.point.HonestAt y (evtTime r i))
    (hxl : lo ≤ evtTime r k) (hxh : evtTime r k ≤ hi)
    (hyl : lo ≤ evtTime r i) (hyh : evtTime r i ≤ hi)
    (hB : B ∈ (fgBeforeCall r x k q).tree) (hV : (fgBeforeCall r x k q).IsViable B)
    (hagree : HeldCertsAgree r) :
    Anc (HonestBlocks r) (fgBeforeCall r y i p).F B := by
  obtain ⟨hMx, htx, hJx⟩ := hwindow x k q hq hx hxl hxh
  obtain ⟨hMy, hty, hJy⟩ := hwindow y i p hp hy hyl hyh
  have hrx := reachable_fgBeforeCall (r := r) x k q
  have hry := reachable_fgBeforeCall (r := r) y i p
  have hk := (isCall_of_log_index hq).1
  have hi := (isCall_of_log_index hp).1
  have hsx := fgBeforeCall_honestBlocks (p := q) hclean.1 hk hx
  have hsy := fgBeforeCall_honestBlocks (p := p) hclean.1 hi hy
  by_cases hlt : (fgBeforeCall r y i p).hj < ((fgBeforeCall r x k q).σ B.root).h
  · exact Anc.mono hsx (ProtocolBlocks.F_anc_of_hj_lt_of_safe hry hrx
      (honestBlocks_coherent hclean) hsy hsx (hagree.beforeCall hclean.1 hi hy hk hx p q) hB hlt)
  have hyJ := ProtocolBlocks.hj_lt_hmax_of_reachable hry
  rcases (Store.isViable_iff (fgBeforeCall r x k q) B).1 hV with h | ⟨h, hg | ha⟩
  · omega
  · have := htx.2 (hty.1 (by omega))
    omega
  · have htop : top := hty.1 (by omega)
    have hFJ := (Store.cache_invariants _ _ _ _ hry).2.2.1
    exact (hJy htop ▸ Anc.mono hsy hFJ).trans (hJx htop ▸ Anc.mono hsx ha)

/-- Service strictly before the reader's event makes the anchor available at
every logged cut in that event, even before its first duty processes anything. -/
theorem held_at_close_of_served_block {g z : Time} {x k}
    (hnet : NetService r g z) (hx : r.2.point.HonestAt x (evtTime r k))
    (hB : AcceptAt r x k B ∨ OwnBlockAt r x k B)
    (hy : r.2.point.HonestAt y (evtTime r i)) (hp : p < (eventLog r y i).length)
    (hz : evtTime r i ≤ z)
    (hdeadline : deadline r y i (max (evtTime r k) g) r.1.ΔAC ≤ evtTime r i)
    (hfloor : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F B) :
    B ∈ (fgBeforeCall r y i p).tree := by
  obtain ⟨j, hji, ha, ht⟩ :=
    hnet.block x k B hx hB y i hy (isCall_of_log_index hp) hz hdeadline hfloor
  have hj : j < i := lt_of_le_of_ne hji fun h => (not_lt_of_ge hdeadline) (h ▸ ht)
  exact (fgBeforeCall_tree_bounds y i p).1 (held_atCut_mono y hj (accepted_mem_post ha))

theorem healthy_deadline_le {g τ δ : Time} (hh : RunHealthy r g) :
    deadline r y i (max τ g) δ ≤ max τ (max g 0) + δ := by
  have h := Family.deadline_le (r := r) (y := y) (k := i) (τ := max τ g) (δ := δ)
    (S := max g 0) (fun j _ hj => by
      obtain ⟨t, ht⟩ := Family.restart_event hh.clean.1 hj
      rw [evtTime_of_getElem ht]
      exact restart_event_le_gst_of_healthy hh.clean.1 hh.healthy (List.mem_of_getElem? ht))
  simpa only [max_assoc, max_eq_right (le_max_left g 0)] using h

open Goldilocks FGProjection.RunCuts in
/-- A high cached justification does not prevent delivery of the anchor if the
actual finalizing witness is still below the anchor's height. -/
theorem close_floor_anc_of_low_finalized {g : Time} {x : V} {k q : Nat}
    (hh : RunHealthy r g) (hq : q < (eventLog r x k).length)
    (hx : r.2.point.HonestAt x (evtTime r k))
    (hB : B ∈ (fgBeforeCall r x k q).tree)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    {X : Beacon (Fintype.card V)} (hX : X ∈ (fgBeforeCall r y i p).tree)
    (hF : ((fgBeforeCall r y i p).σ X.root).F = (fgBeforeCall r y i p).F.root)
    (hheight : ((fgBeforeCall r y i p).σ X.root).hF < ((fgBeforeCall r x k q).σ B.root).h) :
    Anc (HonestBlocks r) (fgBeforeCall r y i p).F B := by
  have hrx := reachable_fgBeforeCall (r := r) x k q
  have hry := reachable_fgBeforeCall (r := r) y i p
  have hsx := fgBeforeCall_honestBlocks (p := q) hh.clean.1 (isCall_of_log_index hq).1 hx
  have hsy := fgBeforeCall_honestBlocks (p := p) hh.clean.1 hi hy
  exact Anc.mono hsx (ProtocolBlocks.finalized_anc_of_safe hry hrx
    (honestBlocks_coherent hh.clean) hsy hsx
    (hh.healthy.certsAgree.beforeCall hh.clean.1 hi hy (isCall_of_log_index hq).1 hx p q)
    hX (Store.cache_invariants _ _ _ _ hry).1 hF.symm hB hheight)

open Goldilocks in
/-- The finalizing witness supplies a good row with the exact cached
finality pair, independently of which block witnesses the cached justification. -/
theorem close_finality_row {G : FG.Att (Fintype.card V) → Prop}
    (hG : (fgBeforeCall r y i p).CertRows G)
    {X : Beacon (Fintype.card V)} (hX : X ∈ (fgBeforeCall r y i p).tree)
    (hF : ((fgBeforeCall r y i p).σ X.root).F = (fgBeforeCall r y i p).F.root)
    (hpos : 1 ≤ ((fgBeforeCall r y i p).σ X.root).hF) :
    let st := fgBeforeCall r y i p
    ∃ C ∈ st.tree, ∃ a : FG.Att (Fintype.card V), a ∈ C.fgPayload ∧ G a ∧
      a.fin = some ((st.σ X.root).hF, st.F.root) := by
  intro st
  obtain ⟨c, D, S, hd, hS, -⟩ :=
    (ProtocolBlocks.held_certified (reachable_fgBeforeCall (r := r) y i p) hX).2.final hpos
  obtain ⟨C, hC, -, a, ha, hfin, hGa⟩ := hG hX hd hS.choose_spec.choose_spec.2.2.1 hS.rows
  exact ⟨C, hC, a, ha, hGa, hF ▸ hfin⟩

open Goldilocks in
/-- Use the window's first indexed cut for the service test and its consuming
cut for the rooted, viable witness. The two cuts need not have the same floor. -/
theorem rooted_viable_at_close_of_service {g z lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hh : RunHealthy r g) {x k q a u}
    (hq : q < (eventLog r x k).length) (hp : p < (eventLog r y i).length)
    (hx : r.2.point.HonestAt x (evtTime r k)) (hy : r.2.point.HonestAt y (evtTime r i))
    (hxl : lo ≤ evtTime r k) (hxh : evtTime r k ≤ hi)
    (hyl : lo ≤ evtTime r i) (hyh : evtTime r i ≤ hi)
    (hB : B ∈ (fgBeforeCall r x k q).tree) (hV : (fgBeforeCall r x k q).IsViable B)
    (hnet : NetService r g z) (hu : r.2.point.HonestAt u (evtTime r a))
    (ha : AcceptAt r u a B ∨ OwnBlockAt r u a B) (hz : evtTime r i ≤ z)
    (hd : max (evtTime r a) (max g 0) + r.1.ΔAC ≤ evtTime r i) :
    B ∈ (fgBeforeCall r y i p).toFrame.viableHeads := by
  have hi := (isCall_of_log_index hp).1
  have floor {q'} (h : q' < (eventLog r y i).length) := floor_anc_of_frameWindow hwindow hh.clean
    hq h hx hy hxl hxh hyl hyh hB hV hh.healthy.certsAgree
  have hheld := held_at_close_of_served_block hnet hu ha hy hp hz
    ((healthy_deadline_le hh).trans hd) (floor (Nat.zero_lt_of_lt hp))
  exact ⟨hheld, call_anc hh.clean hi hy (floor hp) hheld,
    isViable_transfer_of_frameWindow hwindow hh.clean hq hp hx hy hxl hxh hyl hyh hB hheld hV⟩

open Goldilocks in
/-- The accepted proposal is served from its own block call. The immediately
following AC call supplies an actual post-admission cut in the height window. -/
theorem rooted_viable_at_close_of_signed_admission {g z lo hi : Time} {M : Nat}
    {top : Prop}
    {J : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hh : RunHealthy r g) {x k q}
    {e : LogEntry (Family.params (Reads.atCut r x k))}
    (he : (eventLog r x k)[q]? = some e) (hcut : e.cut = .fg (.block B true))
    (hq : q + 1 < (eventLog r x k).length)
    (hx : r.2.point.HonestAt x (evtTime r k))
    (hp : p < (eventLog r y i).length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hxl : lo ≤ evtTime r k) (hxh : evtTime r k ≤ hi)
    (hyl : lo ≤ evtTime r i) (hyh : evtTime r i ≤ hi)
    (hpred : (fgBeforeCall r x k q).hmax - 1 ≤ ((fgBeforeCall r x k (q + 1)).σ B.root).h)
    (hstrict : (fgBeforeCall r x k q).hj < ((fgBeforeCall r x k (q + 1)).σ B.root).h)
    (hnet : NetService r g z) (hz : evtTime r i ≤ z)
    (hd : max (evtTime r k) (max g 0) + r.1.ΔAC ≤ evtTime r i) :
    B ∈ (fgBeforeCall r y i p).toFrame.viableHeads := by
  have hB := mem_after_accept he hcut
  have hq' := Nat.lt_of_succ_lt hq
  obtain ⟨hM, htop, -⟩ := hwindow x k q hq' hx hxl hxh
  have hV := isViable_of_frameWindow hwindow hh.clean hq hx hxl hxh hB (hM ▸ hpred)
    fun ht heq => by
      have := htop.mpr ht
      omega
  exact rooted_viable_at_close_of_service hwindow hh hq hp hx hy hxl hxh hyl hyh hB hV hnet hx
    (Or.inl ⟨(isCall_of_log_index hq).1, e, List.mem_of_getElem? he, hcut⟩) hz hd

/-- A viable block of a report's frame with a stored PENDING fast lock that has not expired is
PENDING eligible and below a live fast lock, and the report extends it. -/
private theorem report_of_viable_stored
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .toFG)
    (hv : (epbsSystem ep V).Valid r) (hy : r.2.point.HonestAt y (evtTime r i))
    (hB : B ∈ ℓ.frame.viableTree ℓ.frame.tree) {s expiry : Nat}
    (hl : (⟨⟨B.root, .pending⟩, s, true, expiry⟩ : Lock) ∈ e.acPre.locks)
    (hexp : (Family.params (Reads.atCut r y i)).slot (evtTime r i) ≤ expiry)
    (hslot : (Family.params (Reads.atCut r y i)).slot (evtTime r i) ≤ s + 2)
    (hj : AC.joined (Family.params (Reads.atCut r y i)) (eraseState e.acPre) (evtTime r i))
    (hchain : AC.LockChain (eraseFrame ℓ.frame) e.acPre) :
    let sp := Family.params (Reads.atCut r y i)
    let Ψ := eraseFrame ℓ.frame
    let A := eraseState e.acPre
    let t := evtTime r i
    let b : Node := ⟨B.root, .pending⟩
    AC.domain sp A Ψ Ψ.tree b ∧
      (∃ l ∈ AC.live sp A Ψ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Ψ b l.target) ∧
      ∃ E R, ReportEntry r y i p ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
        Goldilocks.Anc (HonestBlocks r) B R := by
  classical
  intro sp Ψ A t b
  have hf := acCall_frame_eq_replay he hc
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hfin : Ψ.tree.Finite := by
    dsimp only [Ψ]; rw [hf]; exact AC.erase_finite hr
  have hinj : Set.InjOn (fun X : Beacon sp.n => X.root) Ψ.tree := by
    dsimp only [Ψ]; rw [hf]; exact AC.erase_injOn hr
  have hkey : Set.InjOn (fun X : Beacon sp.n => X.root) ℓ.frame.tree := by
    rw [hf]
    exact fun _ hX _ hY => (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1 hX.1 hY.1
  have hU : ℓ.frame.tree ⊆ HonestBlocks r := by
    rw [hf]
    exact fun _ hC => fgBeforeCall_honestBlocks hv
      (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1 hy hC.1
  obtain ⟨hBt, hFB, W, hWt, hWv, hBW⟩ := hB
  have hBe : eraseBlock B ∈ Ψ.tree := ⟨B, hBt, rfl⟩
  have hd : AC.domain sp A Ψ Ψ.tree b := ⟨eraseBlock B, ⟨hBe, anc_erase hFB, eraseBlock W,
    ⟨W, hWt, rfl⟩, ⟨W, hWv, rfl⟩, anc_erase hBW⟩, rfl, Or.inl rfl⟩
  obtain ⟨l, hl, hs, hfast, _, hbl⟩ := AC.exists_live (sp := sp) (A := A) (t := t) hfin hinj
    (l₀ := ⟨b, s, true, expiry⟩) hl hexp ⟨eraseBlock B, hBe, rfl⟩ hd .refl
  have hlive : ∃ l ∈ AC.live sp A Ψ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Ψ b l.target :=
    ⟨l, hl, hfast, hs ▸ hslot, hbl⟩
  let P := fun x => AC.domain sp A Ψ Ψ.tree x ∧
    ∃ l ∈ AC.live sp A Ψ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Ψ x l.target
  have rooted (x : Node) (hx : P x) : ∃ X ∈ Ψ.tree, X.root = x.root :=
    let ⟨⟨X, hX, hr, _⟩, _⟩ := hx
    ⟨X, hX.1, hr⟩
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hfin (p := P) ⟨hd, hlive⟩ rooted
  have hpm := (Confirmation.deepest_spec hm).1
  obtain ⟨k, hk, _, _, hmk⟩ := hpm.2
  have hbm : Extends Ψ b m := Confirmation.extends_deepest hfin hinj hm ⟨hd, hlive⟩
    (AC.comparable_ancestors hinj (AC.locksComparable_iff.mp (AC.live_comparable_of_chain hinj
      (AC.lockChain_of_locks_eq (A := e.acPre) (B := A) rfl hchain))
      l hl k hk (AC.live_root hl) (AC.live_root hk)) hbl hmk)
  obtain ⟨E, hE, hEr, hBE⟩ := anc_of_extends hinj hBe (i := .pending) hbm
  have hb := AC.beacon_spec (sp := sp) (rooted m hpm)
  obtain ⟨R, hR, rfl, hBR⟩ := anc_of_anc_erase hkey hBt hBE
  refine ⟨hd, hlive, _, R, ⟨e, he, ℓ, hc, ht, rfl, ?_⟩, hR, rfl, hBR.mono hU⟩
  change (if AC.joined sp A t then (Confirmation.deepest Ψ P).map (AC.beacon sp Ψ) else none) = _
  rw [ite_eq_left hj, hm, Option.map_some, hinj hb.1 hE (hb.2.trans hEr.symm)]
  rfl

open Goldilocks in
/-- From the inputs at the actual midpoint cut, obtain a report by that reader.
The fast lock is read at the regular update and transported to `.toFG`. -/
theorem same_reader_report_of_close_inputs {g : Time} {s : Nat}
    (hh : RunHealthy r g) (hg : max g 0 ≤ slotStart r s)
    (hz : slotStart r (s + 1) + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hy : r.2.point.HonestAt y (slotStart r (s + 1) + 2 * r.1.ΔAC))
    (hclose : ∀ j q (e₀ e : LogEntry (Family.params (Reads.atCut r y j)))
      (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
      r.2.events[j]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC)) →
      (eventLog r y j)[0]? = some e₀ → (eventLog r y j)[q]? = some e →
      e.cut = .ac ℓ → ℓ.call = .toFG →
      let st := fgBeforeCall r y j q
      let sp := Family.params (Reads.atCut r y j)
      B ∈ st.toFrame.viableHeads ∧
        ∃ expiry,
          (⟨⟨B.root, .pending⟩, s, true, expiry⟩ : Lock) ∈ e₀.acPost.locks ∧
          sp.slot (evtTime r j) ≤ expiry ∧ sp.slot (evtTime r j) ≤ s + 2) :
    ∃ j q Φ E R, ReportEntry r y j q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      R ∈ HonestBlocks r ∧ evtTime r j = slotStart r (s + 1) + 2 * r.1.ΔAC ∧
      Anc (HonestBlocks r) B R ∧
      ∃ e expiry, (eventLog r y j)[q]? = some e ∧
        (⟨⟨B.root, .pending⟩, s, true, expiry⟩ : Lock) ∈ e.acPre.locks ∧ s + 1 ≤ expiry := by
  obtain ⟨j, q, e₀, e, ℓ, hj, h₀, he, -, hc, ht, hlocks, hf, hjoin, hchain⟩ :=
    CallLog.exists_healthy_close_attest hh hg hz hy
  have htime : evtTime r j = slotStart r (s + 1) + 2 * r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, hj, Model.Event.time]
  have hy' := htime.symm ▸ hy
  have hp := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hV, expiry, hl, hle, hslot⟩ := hclose j q e₀ e ℓ hj h₀ he hc ht
  have hB : B ∈ (fgBeforeCall r y j q).toFrame.tree := ⟨hV.1, hV.2.1⟩
  have hBv : B ∈ ℓ.frame.viableTree ℓ.frame.tree := by
    rw [hf]
    exact ⟨⟨hV.1, hV.2.1⟩, .restrict .refl hV.2.1, B, ⟨hV.1, hV.2.1⟩, hV, .refl⟩
  have hl' := hlocks.symm ▸ hl
  obtain ⟨-, -, E, R, hrep, hR, hEr, hBR⟩ :=
    report_of_viable_stored he hc ht hh.clean.1 hy' hBv hl' hle hslot hjoin hchain
  have hmid := (CallLog.eventLog_healthy_regular_close hh hg hj).1
  rw [htime] at hle
  exact ⟨j, q, ℓ.frame, E, R, hrep, hR, hEr,
    fgBeforeCall_honestBlocks hh.clean.1 (isCall_of_log_index hp).1 hy' (hf ▸ hR).1, htime, hBR,
    e, expiry, he, hl', hmid ▸ hle⟩

/-- Every block of a logged AC call's frame is above the frame's finalized block. -/
private theorem frame_rooted {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ) :
    ∀ R ∈ ℓ.frame.tree, ℓ.frame.Anc ℓ.frame.F R := by
  rw [acCall_frame_eq_replay he hc]
  exact fun _ hR => .restrict .refl hR.2

/-- Every actual report names a projected representative of a beacon above the floor of its
own pre-call frame; no assumptions on synchrony or honest quorum sizes are needed. -/
theorem report_in_frame : ReportInFrame r y i := by
  rintro p Φ B ⟨e, he, ℓ, hc, -, rfl, hsrc⟩
  obtain ⟨R, hR, hRe⟩ := toFG_mem_erased_frame hsrc
  exact ⟨R, hR, hRe, frame_rooted he hc R hR⟩

open Goldilocks in
/-- Once a report source lies below a later call's finalized floor, the walk
extends it regardless of the live lock or selected payload status. -/
theorem proposal_head_of_report_below_floor (hv : (epbsSystem ep V).Valid r)
    (hy : r.2.point.HonestAt y (evtTime r i))
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hf : ℓ.frame = (fgBeforeCall r y i p).toFrame)
    (hB : Anc (HonestBlocks r) B ℓ.frame.F) {d h}
    (hd : ((epbsAC (Family.params (Reads.atCut r y i))).proposal
        e.acPre ℓ.frame (evtTime r i)).2 = some (d, h)) :
    ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧ Anc (HonestBlocks r) B D := by
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hF : ℓ.frame.F ∈ ℓ.frame.tree := by
    rw [hf]
    exact ⟨(Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  have hinj : Set.InjOn (fun X : Beacon _ => X.root) (eraseFrame ℓ.frame).tree := by
    rw [hf]
    exact AC.erase_injOn hr
  obtain ⟨D, hD, hDe⟩ : ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head :=
    (AC.proposal_parent_ready _ (eraseState e.acPre) _ (evtTime r i) (fun _ h _ h' => hinj h h')
      (Prod.ext (by rfl) hd)).2.2.1.elim id fun h => ⟨_, hF, h.symm⟩
  have hs : ℓ.frame.tree ⊆ HonestBlocks r := fun C hC => fgBeforeCall_honestBlocks hv
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1 hy (hf ▸ hC).1
  exact ⟨D, hD, hDe, hs hD, hB.trans (Anc.mono hs (frame_rooted he hc D hD))⟩

/-- An honest event before event `i` logs a report strictly above `B`: the report has a larger
height than `B` in the store that it reads. -/
private abbrev HigherReport (r : (epbsSystem ep V).Run) (cut : Time) (B : Beacon (Fintype.card V))
    (i : Nat) : Prop :=
  ∃ x k q Φ E R, k < i ∧ r.2.point.HonestAt x (max cut (evtTime r k)) ∧
    ReportEntry r x k q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
    B ∈ (fgBeforeCall r x k q).tree ∧ R ∈ (fgBeforeCall r x k q).tree ∧
    Goldilocks.Anc (HonestBlocks r) B R ∧
    ((fgBeforeCall r x k q).σ B.root).h < ((fgBeforeCall r x k q).σ R.root).h

open Goldilocks in
/-- Reverse-index a higher signature to its own report. The comparability input is
at the signed target (the FG entry), not at the beacon the AC reported. A strict
height inequality rules out the entry being below the anchor. -/
private theorem higherReport_of_sign {x : V} {k j : Nat} {a : FG.Att (Fintype.card V)} {cut : Time}
    (hclean : CleanRun r) (hk : k < j) (hx : r.2.point.HonestAt x (max cut (evtTime r k)))
    (hy : r.2.point.HonestAt y (evtTime r i)) (hi : i < r.2.events.length)
    (hB : B ∈ (fgBeforeCall r y i p).tree) (hhigh : ((fgBeforeCall r y i p).σ B.root).h < a.h)
    (hs : SignAt r x k a)
    (hcmp : ∀ T ∈ HonestBlocks r, T.root = a.T → Goldilocks.Compatible (HonestBlocks r) B T) :
    HigherReport r cut B j := by
  obtain ⟨q, Φ, E, hrep, -, -, hh, hT⟩ := signAt_report hs
  obtain ⟨R, hR, rfl, -⟩ := report_in_frame q Φ E hrep
  let st := fgBeforeCall r x k q
  have hRt : R ∈ st.tree := by
    obtain ⟨e, he, ℓ, hc, -, rfl, -⟩ := hrep
    rw [acCall_frame_eq_replay he hc] at hR
    exact hR.1
  obtain ⟨⟨T, hTs, hTr, hTR, hTh, hTT⟩, _⟩ :=
    Store.entry_state_of_source _ _ _ _ (reachable_fgBeforeCall (r := r) x k q) R hRt
  change a.h = (st.σ (st.σ R.root).Th).h at hh
  change a.T = (st.σ (st.σ R.root).Th).Th at hT
  rw [← hTr] at hh hT
  have hx' : r.2.point.HonestAt x (evtTime r k) :=
    fun hf => hx (r.2.point.faultyAt_mono (le_max_right _ _) hf)
  have hkl : k < r.2.events.length := let ⟨_, h, _⟩ := hs; h
  have hU := fgBeforeCall_honestBlocks (p := q) hclean.1 hkl hx'
  have hne : B ≠ T := by
    rintro rfl
    exact hhigh.ne (hh.trans (congrArg (·.h) (call_σ hclean hkl hi hx' hy hTs hB))).symm
  rcases hcmp T (hU hTs) (hT.trans (hTT.trans hTr.symm)).symm with hBT | hTB
  · have hb := (Anc.mem (call_anc hclean hkl hx' hBT hTs) hne).1
    refine ⟨x, k, q, Φ, _, R, hk, hx, hrep, hR, rfl, hb, hRt, hBT.trans (Anc.mono hU hTR), ?_⟩
    rw [call_σ hclean hkl hi hx' hy hb hB]
    exact hhigh.trans_eq (hh.trans hTh)
  · have hTB' := call_anc hclean hi hy hTB hB
    have hle := Healing.h_le_of_store_anc (reachable_fgBeforeCall (r := r) y i p) hTB'
    rw [call_σ hclean hi hkl hy hx' (Anc.mem hTB' hne.symm).1 hTs, ← hh] at hle
    exact (not_le_of_gt hhigh hle).elim

open Goldilocks FGProjection.RunCuts in
/-- Compare a high signed target to an anchor in a different store. The proof
does not need the anchor and target to be held together before service. -/
theorem close_signed_target_comparable (hclean : CleanRun r) {Q : Lock → Nat → Prop} {H : Nat}
    {cut : Time} (hA : AttSourcedByLock r cut Q H) (hB : B ∈ HonestBlocks r)
    {k : Nat} {w : V} {t : Time} {o : Wire.Object (Fintype.card V)}
    {row : FG.Att (Fintype.card V)} (hs : r.2.SendsAt w k t) (ho : o ∈ r.2.releasesAt k)
    (hw : r.2.point.HonestAt w (max cut t)) (hm : o.msg = .data (.fg row)) (hH : H < row.h)
    (hlines : ∀ l, Q l (k + 1) → RootsComparable r l.target.root B.root) :
    ∀ T ∈ HonestBlocks r, T.root = row.T → Goldilocks.Compatible (HonestBlocks r) B T := by
  intro T hT hTr
  obtain ⟨l, hl, X, hX, hXr, L, hL, hLr, hXL⟩ :=
    attSourcedByLock_iff.mp hA k w t o hs ho hw row hm hH
  have hcoh := heldBlocks_coherent hclean.1 hclean.2
  have hTh := honestBlocks_subset_held hT
  have hBh := honestBlocks_subset_held hB
  obtain rfl : X = T := hcoh.1 hX hTh (hXr.trans hTr.symm)
  have hcmp := comparable_of_anc_comparable hcoh.1 hXL
    (rootsComparable_iff.mp (hlines l hl) L hL hLr B hBh rfl)
  obtain ⟨v, j, s, hj, hs₀, hsj, hv, hBv⟩ := hB
  obtain ⟨v', j', s', hj', hs₀', hsj', hv', hTv⟩ := hT
  rcases hcmp with h | h
  · exact Or.inr ((store_anc_of_held_anc hcoh h hBv).mono
      (fun _ hC => ⟨v, j, s, hj, hs₀, hsj, hv, hC⟩))
  · exact Or.inl ((store_anc_of_held_anc hcoh h hTv).mono
      (fun _ hC => ⟨v', j', s', hj', hs₀', hsj', hv', hC⟩))

/-- If `a` is above the reset height, an honest event before event `i` signed it, and its target
is on the line of `B`. -/
private abbrev LineRow (r : (epbsSystem ep V).Run) (cut : Time) (rh : Nat)
    (B : Beacon (Fintype.card V)) (i : Nat) (a : Goldilocks.FG.Att (Fintype.card V)) : Prop :=
  rh < a.h → ∃ k < i, SignAt r (r.2.key a.val) k a ∧
    r.2.point.HonestAt (r.2.key a.val) (max cut (evtTime r k)) ∧
    ∀ T ∈ HonestBlocks r, T.root = a.T → Goldilocks.Compatible (HonestBlocks r) B T

/-- Every certificate in a store before the close has a row on the anchor's line: the source lock
of an honest row above the reset height is comparable with the anchor in a drained run. The rows
were released strictly before the event, also when the whole event is replayed. -/
private theorem close_rows_of_drained {g a z : Time} (hh : RunHealthy r g)
    (hD : DrainedFrom r g rh a B.slot z) (hBh : B ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r rh ((g / (4 * r.1.ΔAC)).toNat + 3) g rh)
    (hvoted : LineVotedBy r B z) (hkept : LineKeptByHonest r B (evtTime r i))
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hz : evtTime r i ≤ z) :
    (fgBeforeCall r y i p).CertRows (LineRow r (resetCut r g) rh B i) := by
  have hv := hh.clean.1
  refine (hD.bound.certRows_inEvent hv hi (evtTime_bounds hv hi).2 hy
    (reachable_fgBeforeCall y i p) (fgBeforeCall_tree_bounds y i p).2).mono
    fun _ _ row _ hsent hhigh => ?_
  obtain ⟨k, hk, t, o, hs, ho, hm, hon⟩ := hsent hhigh
  obtain ⟨he, -, hw, hsel, _, _, hds, ha⟩ := FGProjection.RunCuts.released_fg_attest r.2 hs ho hm
  refine ⟨k, hk, signAt_of_attestsAt he hw hsel hds ha, evtTime_of_getElem he ▸ hon,
    close_signed_target_comparable hh.clean (attSourcedByLock_high hv hh.clean.2
      (highSourceFloor_of hv hh.clean.2 hD hF)) hBh hs ho hon hm hhigh fun l hl => ?_⟩
  exact rootsComparable_high hv hh.clean.2 hD hBh hF hK hvoted hl (by omega)
    ((cutTime_le hv (by omega : k + 1 ≤ i + 1) hi).trans hz) fun c j hc hcH hj hcs =>
      lineKeptByHonest_iff.mp hkept c j hc hcH (cutTime_le hv (by omega : j + 1 ≤ i + 1) hi) hcs

open Goldilocks in
/-- The finalized floor of a store before the close is below the anchor, or the honest row that
finalizes it was signed above the anchor's height, by an earlier higher report. This works at the
full replay length too. -/
private theorem close_floor_or_higher_report {g : Time} (hh : RunHealthy r g)
    {u : V} {j q : Nat} (hq : q < (eventLog r u j).length)
    (hu : r.2.point.HonestAt u (evtTime r j)) (hB : B ∈ (fgBeforeCall r u j q).tree)
    (hhigh : rh < ((fgBeforeCall r u j q).σ B.root).h)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hrows : (fgBeforeCall r y i p).CertRows (LineRow r (resetCut r g) rh B i)) :
    Anc (HonestBlocks r) (fgBeforeCall r y i p).F B ∨ HigherReport r (resetCut r g) B i := by
  have hr := reachable_fgBeforeCall (r := r) y i p
  obtain ⟨-, -, -, -, -, -, X, hX, hF⟩ := Store.cache_invariants _ _ _ _ hr
  by_cases hlt : ((fgBeforeCall r y i p).σ X.root).hF < ((fgBeforeCall r u j q).σ B.root).h
  · exact Or.inl (close_floor_anc_of_low_finalized hh hq hu hB hi hy hX hF hlt)
  obtain ⟨C, hC, a, ha, hrow, hfin⟩ := close_finality_row hrows hX hF (by omega)
  -- the row is well formed in the carrier's FG transition, so it signs above what it finalizes
  have hlt' : ((fgBeforeCall r y i p).σ X.root).hF < a.h := by
    rcases ((Store.accepted_tree _ _ _ _ hr).2.2.2 C hC).cases_tail with rfl | ⟨D, -, hDC⟩
    · cases ha
    obtain ⟨_, _, _, hstep⟩ := Store.Reachable.step_σ hr hC hDC.2.2
    exact (((FG.FGParams.stateTransition_eq_some _).mp hstep).1.2 a ha).1.2
      (((fgBeforeCall r y i p).σ X.root).hF, (fgBeforeCall r y i p).F.root) (by simp [hfin])
  obtain ⟨k, hk, hs, hx, hcmp⟩ := hrow (by omega)
  exact Or.inr (higherReport_of_sign hh.clean hk hx hu (isCall_of_log_index hq).1 hB (by omega)
    hs hcmp)

/-- The final-cover contract phrases unanimity over actual logged emissions.
Every honest tally cast used by the regular close has such an emission in its
first delay, so it is covered by the same unanimity premise before the close. -/
theorem final_anchor_casts_of_logged_casts (hv : (epbsSystem ep V).Valid r) {z : Time}
    (hz : slotStart r B.slot + r.1.ΔAC ≤ z)
    (hcasts : ∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = B.slot → evtTime r k ≤ z → v.target = ⟨B.root, .pending⟩)
    {v k} (hemit : EmittedAt r v k) (hs : v.slot = B.slot) :
    v.target = ⟨B.root, .pending⟩ := by
  obtain ⟨q, hq, hvote, hhonest⟩ := emittedAt_iff.mp hemit
  obtain ⟨ev, hev, htime⟩ := cast_event r hv hq hvote
  obtain ⟨e, he, ℓ, hc, em, hem, hm⟩ := (Family.mem_talliesAt hv hq hvote).1
  have hon : r.2.point.HonestAt (r.2.key v.signer) (evtTime r k) := by
    rwa [evtTime_of_getElem hev, htime]
  exact hcasts _ k e ℓ em v hon he hc hem hm hs
    ((emittedAt_time hv hemit).2.trans (by simpa only [slotStart, hs] using hz))

/-- A drained slot with unanimous logged HEADs has an actual honest cast for the
fixed anchor by its deadline. The cast witnesses the voted line; no batch
assumption is needed. -/
theorem final_anchor_seed_cast {g a z : Time} (hh : RunHealthy r g)
    (hD : DrainedFrom r g rh a B.slot z) (hB : B ∈ HonestBlocks r)
    (hs : 0 < B.slot) (hg : g ≤ slotStart r (B.slot - 1))
    (hg₀ : max g 0 ≤ slotStart r B.slot) (hz : slotStart r B.slot + 3 * r.1.ΔAC ≤ z)
    (hcasts : ∀ c k, EmittedAt r c k → c.slot = B.slot → c.target = ⟨B.root, .pending⟩) :
    ∃ c k, EmittedAt r c k ∧ c.slot = B.slot ∧ c.target = ⟨B.root, .pending⟩ ∧
      evtTime r k ≤ slotStart r B.slot + r.1.ΔAC ∧ LineVotedBy r B z := by
  have hv := hh.clean.1
  have hΔ := r.1.ΔAC_pos
  have hzH := hD.le_horizon
  have hd : slotStart r B.slot + r.1.ΔAC ≤ z := by linarith only [hz, hΔ]
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  obtain ⟨k, hk, hkh⟩ := exists_honest_seat hv (committeeHonestHalf_of_healthy_gst hv hD.healthy
    ((le_max_left g 0).trans hg₀)) le_rfl
    (show slotStart r B.slot ≤ _ by linarith only [hd, hzH, hΔ]) Fintype.card_pos
  obtain ⟨c, j, hc, -, hcs, htime⟩ :=
    honest_seat_casts_by hv hD.healthy.awake hs hg (hd.trans hzH) hk hkh
  have hct := hcasts c j hc hcs
  exact ⟨c, j, hc, hcs, hct, htime, lineVotedBy_iff.mpr
    ⟨c, j, hc, htime.trans hd, hcs.ge,
      ballotAbove_iff.mpr ⟨B, hB, rfl, B, hB, (congrArg Node.root hct).symm, .refl⟩⟩⟩

/-- Read the anchor's drained height at its own indexed acceptance, not at a
later cast or relay. The HEAD witnesses the height; the proposal supplies service. -/
theorem final_anchor_seed_at_proposal {g a z : Time} (hh : RunHealthy r g)
    (hD : DrainedFrom r g rh a B.slot z) (hB : B ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r rh ((g / (4 * r.1.ΔAC)).toNat + 3) g rh)
    (hP : HonestProposal r i B) {c : HeadVote (Fintype.card V)} {k : Nat}
    (hc : EmittedAt r c k) (hcs : c.slot = B.slot) (hct : c.target.root = B.root)
    (hkt : evtTime r k ≤ z) :
    let v := r.2.key B.proposer
    AcceptAt r v i B ∧ ∃ q, q < (eventLog r v i).length ∧ B ∈ (fgBeforeCall r v i q).tree ∧
      rh + 1 ≤ ((fgBeforeCall r v i q).σ B.root).h := by
  intro v
  obtain ⟨q, e, -, he, hec, hq, -⟩ := own_proposal_height_index_of_healthy hh hP
  have hi := (List.getElem?_eq_some_iff.mp hP.1.1).1
  have hb := mem_after_accept he hec
  obtain ⟨hsub, hσ⟩ := fgBeforeCall_sub_atCut (r := r) (y := v) (q := q + 1) (Nat.lt_succ_self i)
  have hhigh := hHigh_of_drained hh.clean.1 hh.clean.2 hD hF hK hc hkt hcs.ge hB hct (hsub hb)
  exact ⟨⟨(List.getElem?_eq_some_iff.mp hP.1.1).1, e, List.mem_of_getElem? he, hec⟩, q + 1, hq, hb,
    hσ B hb ▸ hhigh⟩

open Goldilocks in
/-- Run-wide comparisons of stored lock targets suffice for the close lock.
Only locks that have not expired and are still rooted need a comparison. -/
theorem close_stored_locks_of_nodesComparable (hclean : CleanRun r)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hB : B ∈ (Reads.atCut r y i).node.fg.toFrame.tree)
    (hcmp : let L := Reads.atCut r y i
      ∀ l ∈ L.node.ac.locks, (Family.params L).slot (evtTime r i) ≤ l.expiry →
        (∃ X ∈ (eraseFrame L.node.fg.toFrame).tree, X.root = l.target.root) →
        NodesComparable r ⟨B.root, .pending⟩ l.target) :
    let L := Reads.atCut r y i
    let Φ := eraseFrame L.node.fg.toFrame
    let b : Node := ⟨B.root, .pending⟩
    ∀ l ∈ L.node.ac.locks, (Family.params L).slot (evtTime r i) ≤ l.expiry →
      (∃ X ∈ Φ.tree, X.root = l.target.root) →
      Extends Φ b l.target ∨ Extends Φ l.target b := by
  intro L Φ b l hl hex hroot
  have hB' : ∃ X ∈ Φ.tree, X.root = b.root := ⟨_, ⟨B, hB, rfl⟩, rfl⟩
  have ext {a c : Node} := frame_extends_of_runExtends (x := a) (y := c)
    (honestBlocks_coherent hclean).1 (reachable_atCut (r := r) y i)
    ((fgBeforeCall_tree_bounds y i 0).1.trans (fgBeforeCall_honestBlocks hclean.1 hi hy))
  exact (nodesComparable_iff.mp (hcmp l hl hex hroot)).imp (ext hB' hroot) (ext hroot hB')

open Goldilocks in
/-- Install the fixed anchor's regular lock in the actual close frame.
Only rooted, unexpired stored targets require a comparison; clipping and the
choice of live anchor are handled by the AC lock lemmas. -/
theorem final_anchor_regular_lock_of_emitted {g z : Time}
    (hh : RunHealthy r g) (hn : NetService r g z)
    (hz : z ≤ r.2.horizon) (hs : 0 < B.slot) (hg : g ≤ slotStart r (B.slot - 1))
    (hg₀ : max g 0 ≤ slotStart r B.slot) (hf : slotStart r B.slot + 3 * r.1.ΔAC ≤ z)
    (htick : r.2.events[i]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (evtTime r i)) (hgen : B.root ≠ ep.genesisRoot)
    (hB : B ∈ (Reads.atCut r y i).node.fg.toFrame.tree)
    (hpostFloor : Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F B)
    (hcasts : ∀ a k, EmittedAt r a k → a.slot = B.slot → a.target = ⟨B.root, .pending⟩)
    (hlocks : let L := Reads.atCut r y i
      let sp := Family.params L
      let Φ := eraseFrame L.node.fg.toFrame
      let b : Node := ⟨B.root, .pending⟩
      ∀ l ∈ L.node.ac.locks, sp.slot (evtTime r i) ≤ l.expiry →
        (∃ X ∈ Φ.tree, X.root = l.target.root) →
        Extends Φ b l.target ∨ Extends Φ l.target b) :
    ∃ e expiry, (eventLog r y i)[0]? = some e ∧
      (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e.acPost.locks ∧
      B.slot + 1 ≤ expiry := by
  have hi := (List.getElem?_eq_some_iff.mp htick).1
  have hBhon := fgBeforeCall_honestBlocks hh.clean.1 hi hy ((fgBeforeCall_tree_bounds y i 0).1 hB.1)
  obtain ⟨hfin, hinj, _, hrooted, _⟩ := Family.frame_wellFormed_atCut r y i
  let Φ := eraseFrame (Reads.atCut r y i).node.fg.toFrame
  have hmem : eraseBlock B ∈ Φ.tree := ⟨B, hB, rfl⟩
  have hc : Confirmation.Candidate Φ B.slot ⟨B.root, .pending⟩ :=
    ⟨eraseBlock B, hmem, anc_erase (Anc.restrict .refl hB.2), rfl, Or.inl rfl⟩
  have hcmp := AC.anchor_comparable (sp := Family.params (Reads.atCut r y i))
    (A := eraseState (Reads.atCut r y i).node.ac) (t := evtTime r i)
    (hrooted ⟨B.root, .pending⟩ ⟨_, hmem, rfl⟩) fun l hl => AC.live_comparable hinj hlocks hl
  rw [evtTime_of_getElem htick] at hcmp
  obtain ⟨e, expiry, he, hl, hle, _⟩ := CallLog.healthy_close_fast_lock hh hn hz hs hg
    hg₀ hf htick hy (fun a k ha has _ => hcasts a k ha has)
    (fun X hX hr => by
      obtain rfl : X = B := (honestBlocks_coherent hh.clean).1 hX hBhon hr
      exact ⟨hpostFloor, le_rfl, fun _ => rfl⟩) hfin hinj hc hgen hcmp
  have hslot := (CallLog.eventLog_healthy_regular_close hh hg₀ htick).1
  exact ⟨e, expiry, he, hl, hslot ▸ hle⟩

open Goldilocks in
/-- At any of the three close cuts, a crossed floor supplies an earlier report. Otherwise serve
the anchor, which the honest rows on its line keep viable, install its regular lock, and read the
actual report. -/
theorem final_anchor_report_of_drained {g a z : Time} (hh : RunHealthy r g)
    (hD : DrainedFrom r g rh a B.slot z) (hBh : B ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r rh ((g / (4 * r.1.ΔAC)).toNat + 3) g rh)
    (hvoted : LineVotedBy r B z) (hkept : LineKeptByHonest r B (evtTime r i))
    (hs : 0 < B.slot) (hg : g ≤ slotStart r (B.slot - 1)) (hg₀ : max g 0 ≤ slotStart r B.slot)
    (hf : slotStart r B.slot + 3 * r.1.ΔAC ≤ z) (hgen : B.root ≠ ep.genesisRoot)
    {u : V} {j q : Nat} (hq : q < (eventLog r u j).length)
    (hu : r.2.point.HonestAt u (evtTime r j)) (hB : B ∈ (fgBeforeCall r u j q).tree)
    (hseed : rh + 1 ≤ ((fgBeforeCall r u j q).σ B.root).h)
    (ha : AcceptAt r u j B ∨ OwnBlockAt r u j B)
    (htick : r.2.events[i]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (evtTime r i)) (hiz : evtTime r i ≤ z)
    (hd : max (evtTime r j) (max g 0) + r.1.ΔAC ≤ evtTime r i)
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .toFG)
    (hcasts : ∀ v k, EmittedAt r v k → v.slot = B.slot → v.target = ⟨B.root, .pending⟩)
    (hlocks : Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F B →
      let L := Reads.atCut r y i
      ∀ l ∈ L.node.ac.locks, (Family.params L).slot (evtTime r i) ≤ l.expiry →
        (∃ X ∈ (eraseFrame L.node.fg.toFrame).tree, X.root = l.target.root) →
        NodesComparable r ⟨B.root, .pending⟩ l.target) :
    (let sp := Family.params (Reads.atCut r y i)
     let Φ := eraseFrame ℓ.frame
     let A := eraseState e.acPre
     let t := evtTime r i
     let b : Node := ⟨B.root, .pending⟩
     AC.domain sp A Φ Φ.tree b ∧
       (∃ l ∈ AC.live sp A Φ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Φ b l.target) ∧
       ∃ E R, ReportEntry r y i p ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
         Anc (HonestBlocks r) B R) ∨
    ∃ x k q Φ E R, k < i ∧ r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
      ReportEntry r x k q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      B ∈ (fgBeforeCall r x k q).tree ∧ R ∈ (fgBeforeCall r x k q).tree ∧
      Anc (HonestBlocks r) B R ∧
      ((fgBeforeCall r x k q).σ B.root).h < ((fgBeforeCall r x k q).σ R.root).h := by
  have hp := (List.getElem?_eq_some_iff.mp he).1
  have hi := (List.getElem?_eq_some_iff.mp htick).1
  have hn := hD.reset.net
  have hv := hh.clean.1
  have rows (q' : Nat) := close_rows_of_drained (p := q') hh hD hBh hF hK hvoted hkept hi hy hiz
  have floors (q' : Nat) := close_floor_or_higher_report hh hq hu hB hseed hi hy (rows q')
  rcases (floors 0).symm with hreport | hstart
  · exact Or.inr hreport
  rcases (floors p).symm with hreport | hframe
  · exact Or.inr hreport
  rcases (floors (eventLog r y i).length).symm with hreport | hpost
  · exact Or.inr hreport
  rw [CallReplayFull] at hpost
  have held {q'} (h : q' < (eventLog r y i).length) := held_at_close_of_served_block hn hu ha hy h
    hiz ((healthy_deadline_le hh).trans hd) hstart
  have hB₀ := held (Nat.zero_lt_of_lt hp)
  have hBp := held hp
  have htime := evtTime_of_getElem htick
  dsimp only [Model.Event.time] at htime
  have hFp := call_anc hh.clean hi hy hframe hBp
  have hB₀' : B ∈ (Reads.atCut r y i).node.fg.toFrame.tree :=
    ⟨hB₀, call_anc (p := 0) hh.clean hi hy hstart hB₀⟩
  obtain ⟨e₀, expiry, h₀, hl, hexp⟩ := final_anchor_regular_lock_of_emitted hh hn hD.le_horizon hs
    hg hg₀ hf htick hy hgen hB₀' hpost hcasts
    (close_stored_locks_of_nodesComparable hh.clean hi hy hB₀' (hlocks hpost))
  have hviable : B ∈ ℓ.frame.viableTree ℓ.frame.tree := by
    rw [acCall_frame_eq_replay he hc]
    obtain ⟨-, hFB, W, -, hW, hBW⟩ := ProtocolBlocks.mem_viableTree_of_line
      (reachable_fgBeforeCall (r := r) y i p) (rows p) rh (Pb := B)
      (fun _ _ a _ hrow hhigh T hT hTr => by
        obtain ⟨-, -, -, -, hcmp⟩ := hrow hhigh
        exact (hcmp T (fgBeforeCall_honestBlocks hv hi hy hT) hTr).symm.imp
          (call_anc hh.clean hi hy · hBp) (call_anc hh.clean hi hy · hT))
      hBp hFp .refl
      (call_σ hh.clean (isCall_of_log_index hq).1 hi hu hy hB hBp ▸ hseed)
    exact ⟨⟨hBp, hFp⟩, hFB, W, ⟨hW.1, hW.2.1⟩, hW, hBW⟩
  obtain ⟨e₀', h₀', hlock, -, hj, hchain⟩ := CallLog.regular_close_at_attest_index hh hg₀
    (htime ▸ (evtTime_bounds hv hi).2) (htime ▸ hy) htick he hc ht
  obtain rfl : e₀' = e₀ := Option.some.inj (h₀'.symm.trans h₀)
  have hslot : (Family.params (Reads.atCut r y i)).slot (evtTime r i) = B.slot + 1 := by
    rw [htime]
    exact (CallLog.eventLog_healthy_regular_close hh hg₀ htick).1
  exact Or.inl (report_of_viable_stored he hc ht hv hy hviable (hlock.symm ▸ hl)
    (hslot.trans_le hexp) (by omega) hj hchain)

end Consensus.EpbsGoldilocks

end
