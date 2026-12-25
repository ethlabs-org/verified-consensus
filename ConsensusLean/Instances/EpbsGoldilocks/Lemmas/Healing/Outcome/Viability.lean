module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.AnchorFloor
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The opening's HEADs, and the signed parent a drained report crosses

The honest HEADs of the opening's slot are a majority of its committee above the opening
(`opening_directional_majority`). A report below a later honest proposal crosses that proposal's
signed parent, which every honest holder sees above the report's height
(`finalCrossedParent_of_strict_report_ancestry`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks (Store)

section Seed

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  (r : (epbsSystem ep V).Run)

/-- Every actual honest HEAD emission of the opening slot, through `z`, names the
opening proposal's PENDING node. This does not assert agreement on FULL or EMPTY. -/
def OpeningHeadUnanimous (Q : Beacon (Fintype.card V)) (z : Time) : Prop :=
  ∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
    e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
    v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩

theorem openingHeadUnanimous_iff (Q : Beacon (Fintype.card V)) (z : Time) :
    OpeningHeadUnanimous r Q z ↔
      ∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
        e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
        v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩ := Iff.rfl

end Seed

/-- A signed HEAD delivered during the cast event was already emitted at a
strictly earlier event if its signer is still honest. Equal event times do not
affect the strict index bound. -/
theorem emitted_before_head_delivery {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {t : Time} {o x : Wire.Object (Fintype.card V)}
    {b : HeadVote (Fintype.card V)} (he : r.2.events[j]? = some (.deliver y o t))
    (hx : x ∈ o.parts) (hauth : x.auth = .signed b.signer (.c1 b.slot))
    (hm : x.msg = .data (.ac (.head b)))
    (hh : r.2.point.HonestAt (r.2.key b.signer) (evtTime r j)) :
    ∃ i < j, EmittedAt r b i := by
  have hv' : r.2.ExecutionValid := hv
  have hs : r.2.signerOf x = some (r.2.key b.signer) := by
    cases x with
    | mk auth msg args => cases hauth; rfl
  have ht : evtTime r j = t := evtTime_of_getElem he
  obtain ⟨k, τ, hkj, hk, hr⟩ :=
    hv'.unforgeable j y o t he x hx _ hs (ht ▸ hh)
  obtain ⟨i, hik, hi⟩ := emittedAt_of_release hv hk hr hm
  exact ⟨i, lt_of_le_of_lt hik hkj, hi⟩

/-- Resolve a current-slot supporter using only sources available before the
cast. The voting guard discards the branch for ballots emitted during this event. -/
theorem pre_cast_supporter_emitted_earlier {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {b : HeadVote (Fintype.card V)}
    (hj : j < r.2.events.length) (hh : r.2.point.HonestAt (r.2.key b.signer) (evtTime r j))
    {guard : Int} (hguard : guard < (b.slot : Int))
    (source : (∃ t, (b, t) ∈ (Reads.atCut r y j).node.ac.heads) ∨
      (∃ o x, r.2.events[j]? = some (.deliver y o (evtTime r j)) ∧ x ∈ o.parts ∧
        x.msg = .data (.ac (.head b)) ∧ Wire.authentic x (.head b)) ∨
      (b.slot : Int) ≤ guard) : ∃ i < j, EmittedAt r b i := by
  rcases source with ⟨t, hpre⟩ | ⟨o, x, he, hx, hm, ha⟩ | hlate
  · exact pool_ballot_emitted hv hj.le hpre
      (fun hf => hh (r.2.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) hf))
  · exact emitted_before_head_delivery hv he hx ha hm hh
  · exact (not_le_of_gt hguard hlate).elim

/-- Restrict the logged opening invariant to a counted emission. This uses the
writing event of the tally, not a later observation of the same ballot. -/
theorem emitted_opening_target {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {Q : Beacon (Fintype.card V)} {z : Time} (hun : OpeningHeadUnanimous r Q z)
    {v : HeadVote (Fintype.card V)} {j : Nat} (he : EmittedAt r v j)
    (hs : v.slot = Q.slot) (hz : evtTime r j ≤ z) : v.target = ⟨Q.root, .pending⟩ := by
  obtain ⟨q, hq, hhead, hh⟩ := emittedAt_iff.mp he
  obtain ⟨⟨e, he, ℓ, hcut, em, hem, hmsg⟩, _⟩ := Family.mem_talliesAt hv hq hhead
  exact (openingHeadUnanimous_iff r Q z).mp hun _ j e ℓ em v
    ((head_cast_sends hv hq hhead).2.1.symm ▸ hh) he hcut hem hmsg hs hz

/-- Count the opening slot's horizon-honest seats at their real vote deadline.
Unlike a uniform committee bound, this needs no deadline beyond the opening. -/
theorem opening_directional_majority {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hclean : CleanRun r)
    {g a z : Time} {u : Nat} (hd : DrainedFrom r g rh a u z)
    {Q : Beacon (Fintype.card V)} (hQ : Q ∈ HonestBlocks r)
    (hs : 1 ≤ Q.slot) (hg : g ≤ slotStart r (Q.slot - 1))
    (hz : slotStart r Q.slot + r.1.ΔAC ≤ z)
    (headsTargetProposal : ∀ b i, EmittedAt r b i → b.slot = Q.slot →
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon → b.target = ⟨Q.root, .pending⟩) :
    ∃ H ⊆ r.2.sel (.c1 Q.slot), (r.2.sel (.c1 Q.slot)).card < 2 * H.card ∧
      ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ b i, b.signer = k ∧ b.slot = Q.slot ∧ EmittedAt r b i ∧
          RunExtends r ⟨Q.root, .pending⟩ b.target := by
  classical
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hΔ := r.1.ΔAC_pos
  have hT := hz.trans hd.le_horizon
  have hg' : g ≤ slotStart r Q.slot := hg.trans (mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (Nat.sub_le _ _)) (by linarith))
  have hbad := committeeHonestHalf_iff.mp
    (committeeHonestHalf_of_healthy_gst hclean.1 hd.healthy hg') Q.slot le_rfl
    ((le_add_of_nonneg_right hΔ.le).trans hT)
  rw [← Compat.headCommittee_card hclean.1 Q.slot] at hbad
  have hcard := Finset.card_filter_add_card_filter_not (s := r.2.sel (.c1 Q.slot))
    fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  refine ⟨_, Finset.filter_subset (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon) _,
    by omega, fun k hk => ?_⟩
  obtain ⟨hks, hHon⟩ := Finset.mem_filter.mp hk
  obtain ⟨b, i, hem, rfl, hb, _⟩ :=
    honest_seat_casts_by hclean.1 hd.healthy.awake hs hg hT hks hHon
  exact ⟨hHon, b, i, rfl, hb, hem, headsTargetProposal b i hem hb hHon ▸ ⟨Q, hQ, .refl⟩⟩

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

open Goldilocks FGProjection.RunCuts in
/-- A seed below the proposer cut's finalized block is also below the floor at
its accepting call, even if a prior call in that event advanced finality. -/
theorem seed_below_accepting_floor (hv : (epbsSystem ep V).Valid r)
    {j p : Nat} {B D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key D.proposer) j))}
    (he : (eventLog r (r.2.key D.proposer) j)[p]? = some e)
    (hB : Anc (HonestBlocks r) B (Reads.atCut r (r.2.key D.proposer) j).node.fg.F) :
    Anc (HonestBlocks r) B (fgBeforeCall r (r.2.key D.proposer) j p).F := by
  have hj := (List.getElem?_eq_some_iff.mp hD.1.1).1
  have hy : r.2.point.HonestAt (r.2.key D.proposer) (r.2.cutTime (j + 1)) :=
    fun hf => hD.2 (r.2.point.faultyAt_mono
      ((proposed_evtTime hD.1).symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
  exact hB.trans (finalized_anc_fgBeforeCall (List.getElem?_eq_some_iff.mp he).1.le
    (fun q _ => (fgBeforeCall_tree_bounds (r := r) (r.2.key D.proposer) j q).2.trans
      (store_subset_honestBlocks hv hj hy)))

/-- Strict report-to-proposal ancestry identifies the actual signed parent as the last
edge, so the carry proof need not replay the proposer call a second time. An honest holder of
that parent also holds the report's block `C` below it, at the same height, so the report's strict
height bound passes to the parent. -/
theorem finalCrossedParent_of_strict_report_ancestry {g a z : Time}
    (carry : ∀ u x j q Φ E C h i B, RunHealthy r g → DrainedFrom r g rh a u z →
      r.2.point.HonestAt x (evtTime r j) → ReportEntry r x j q Φ E →
      C ∈ Φ.tree → eraseBlock C = E → C ∈ (fgBeforeCall r x j q).tree →
      slotStart r u ≤ evtTime r j → h < ((fgBeforeCall r x j q).σ C.root).h →
      HonestProposal r i B → evtTime r j + r.1.ΔAC ≤ slotStart r B.slot →
      slotStart r B.slot ≤ z →
      C.slot < B.slot ∧ Goldilocks.Anc (HonestBlocks r) C B) :
    FinalCrossedParent r g rh a z := by
  apply (finalCrossedParent_iff r g a z).mpr
  intro u x j q Φ E C h i B hrun hdr hx hreport hCΦ hE hC hu hh hB hdelay hz
  obtain ⟨hslot, hCB⟩ := carry u x j q Φ E C h i B hrun hdr hx hreport hCΦ hE hC hu hh hB hdelay hz
  rcases hCB.cases_tail with rfl | ⟨P, hCP, hP, _, hparent⟩
  · exact (Nat.lt_irrefl _ hslot).elim
  refine ⟨P, hP, hparent, hCP, fun y k t hk ht hbefore hy hheld => ?_⟩
  have hj : j < r.2.events.length := by
    obtain ⟨e, he, _⟩ := hreport
    exact (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hcoh := FGProjection.RunCuts.held_coherent r hrun.1.1 hrun.1.2 (S := HonestBlocks r)
    (fun _ ⟨x, j, _, _, _, _, _, hB⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, j, hB⟩)
  have hsub : (Reads.atCut r y k).node.fg.tree ⊆ HonestBlocks r :=
    fun _ hB => ⟨y, k, t, hk, ht, hbefore, hy, hB⟩
  have hr := reachable_atCut (r := r) y k
  have hCP' := ProtocolBlocks.anc_of_anc_universe hr hcoh hsub hCP hheld
  rw [ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall (r := r) x j q) hr hcoh.1
    ((fgBeforeCall_tree_bounds x j q).2.trans (store_subset_honestBlocks hrun.1.1 hj hx)) hsub hC
    (anc_mem_left hCP' hheld)] at hh
  exact hh.trans_le (Goldilocks.Healing.h_le_of_store_anc hr hCP')

end Consensus.EpbsGoldilocks

end
