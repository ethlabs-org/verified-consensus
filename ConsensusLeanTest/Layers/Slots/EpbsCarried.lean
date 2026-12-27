module
public import ConsensusLeanTest.Layers.Slots.EpbsFinality
public import ConsensusLeanTest.Layers.Slots.EpbsRunRecovery
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Check.TodayFinalityProof
import ConsensusLeanTest.Layers.Slots.EpbsBlocks
import ConsensusLeanTest.Layers.Slots.EpbsMoves
import ConsensusLeanTest.Layers.Slots.EpbsProposing
import ConsensusLeanTest.Layers.Slots.EpbsReady
import ConsensusLeanTest.Layers.Slots.EpbsRunRecoveryProof
import ConsensusLeanTest.Layers.Slots.EpbsSound
import ConsensusLeanTest.Layers.Slots.EpbsViews
import ConsensusLeanTest.Layers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Regime
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # An honest leader puts all votes for finality on its chain

In a healthy run a vote reaches every honest node within `fgDelay` delays. The leader has it when it
proposes, and puts all votes in its block that speak about the height of the parent and are not on
the chain yet (`put_in`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run} [Ordered r]

omit [Nonempty V] [Ordered r] in
open Goldilocks in
/-- **A proposer puts each vote that it has in its block**, if the vote speaks about the height of the parent and is not on the chain of the parent. -/
private theorem put_in {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hpos : 0 < B.slot) : let y := r.2.key B.proposer
    ∃ pp e P, (eventLog r y i)[pp]? = some e ∧ P ∈ (fgBeforeCall r y i pp).tree ∧ B.parent = some P.root ∧
      ∀ a ∈ (fgBeforeCall r y i pp).atts, ((fgBeforeCall r y i pp).σ P.root).validAtt a → a ∈ B.fgPayload ∨ (fgBeforeCall r y i pp).OnChain P a := by
  classical
  obtain ⟨pp, e, -, -, -, P, he, -, -, -, hP, -, hpar, hpay⟩ := proposal_parent_logged hB hpos
  refine ⟨pp, e, P, he, hP, hpar, fun a ha hval => or_iff_not_imp_right.2 fun hon => ?_⟩
  have hnot : ¬ (fgBeforeCall r (r.2.key B.proposer) i pp).OnChain (eraseBlock P) a := by
    by_cases h : eraseBlock P = P
    · rwa [h]
    · exact not_onChain_erase_of_ne hP h
  rw [hpay]
  exact List.mem_filter.2 ⟨ha, decide_eq_true ⟨hval, hnot⟩⟩

/-- **A leader's block has all votes** for the height of its parent that were signed `fgDelay` delays before. -/
theorem carried (hc : Clean r) (c W η : Time) {gst : Time} (h : Healthy (epbsLeaders ep) (epbsAdvert ep) r.2 gst) {s₀ s : Nat} (hg : max gst 0 ≤ time r (4 * s₀)) (hz : time r (4 * (s + 1)) ≤ r.2.horizon) {p : V} {Q : Chain.Proposal V (Spot r)}
    (hQ : (p, Q) ∈ (run r c W η).leaders (s + 1)) {u : V} (hu : u ∈ honest r) {t : Nat} (ht : max t (4 * s₀) + ep.fgDelay ≤ 4 * (s + 1)) {x : Today.FinalityVote (Spot r)} (hx : x ∈ (votes r).sends u t)
    (hh : x.height = (record r).height Q.parent) (he : (record r).Enters Q.parent x.block) : (u, x) ∈ (votes r).votes Q.block := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨i, o, it, hev, -, -, hB, hsl, hacc, hprop, rfl⟩ := leader_block hc c W η hQ
  generalize hBe : it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p) = B at *
  have hpos : 0 < B.slot := by omega
  have hp : r.2.key B.proposer = p := by rw [← hBe]; exact r.2.key.apply_symm_apply p
  obtain ⟨pp, e, P, he', hP, hpar, hrows⟩ := put_in hprop hpos
  rw [hp] at he' hP hrows
  rw [proposal_eq hc hB, hpar] at hh he ⊢
  obtain ⟨k, a, hk, hs, rfl⟩ := hx
  have hil := (List.getElem?_eq_some_iff.1 hev).1
  have hit : evtTime r i = time r (4 * (s + 1)) := (evtTime_of_getElem hev).trans (by
    change 4 * r.1.ΔAC * ((s + 1 : Nat) : Time) = ((4 * (s + 1) : Nat) : Time) * r.1.ΔAC
    push_cast
    ring)
  have hkt : evtTime r k = time r t := evtTime_of_getElem hk
  obtain ⟨-, -, -, -, -, hhon⟩ := call_event hv he'
  -- the vote has reached the leader
  have ho : ∀ {τ}, τ ≤ r.2.horizon → r.2.point.HonestAt u τ := fun hτ hf => hu (r.2.faultyAt_mono hτ hf)
  have hd : deadline r p i (max (evtTime r k) gst) ((ep.fgDelay : Time) * r.1.ΔAC) ≤ evtTime r i := by
    refine (Family.deadline_le (S := max gst 0) fun j _ hR => ?_).trans ?_
    · obtain ⟨w, hw⟩ := Family.restart_event hv hR
      rw [evtTime_of_getElem hw]
      exact restart_event_le_gst_of_healthy hv (run_healthy hc h).healthy (List.mem_of_getElem? hw)
    · have h1 : max (max (evtTime r k) gst) (max gst 0) ≤ time r (max t (4 * s₀)) :=
        max_le (max_le (hkt.trans_le (time_mono (le_max_left _ _))) (((le_max_left _ _).trans hg).trans (time_mono (le_max_right _ _)))) (hg.trans (time_mono (le_max_right _ _)))
      have h2 : time r (max t (4 * s₀) + ep.fgDelay) ≤ time r (4 * (s + 1)) := time_mono ht
      rw [time_add] at h2
      rw [hit]
      linarith
  have hkl := (List.getElem?_eq_some_iff.1 hk).1
  obtain ⟨q, hqi, hproc, hqt⟩ := (healthyService_of_regime regimeService_of_valid r gst _ (run_healthy hc h) le_rfl).1.signedRow u k a (ho (Family.cutTime_succ_mem hv hkl).2) hs p i hhon ⟨hil, fun h => by rw [h] at he'; cases he'⟩ (hit.trans_le hz) hd
  have hqi : q < i := lt_of_le_of_ne hqi fun h => (h ▸ hqt).not_ge hd
  -- so it is in the block, or on the chain of the parent
  have S := isStore_before hc hil hhon pp
  rw [before_fg] at S
  have hσ := S.chain_eq (sound hc) hP
  have hone : a.T = (Reading.chain (⟨P.root⟩ : Name r)).Th := by
    obtain ⟨q, he⟩ : ∃ q, (record r).Enters (⟨⟨P.root⟩, q⟩ : Spot r) (named r a.T) := ⟨_, he⟩
    have h1 := ((stepped hc ⟨u, hu⟩).entry readsStates (⟨⟨P.root⟩, q⟩ : Spot r)).1
    have h2 := Today.first_one he.first h1.first (he.2.1.trans h1.2.1.symm) (TodayEpbs.tree (Reading.tree (sound hc)) _ _ _ he.1 h1.1)
    exact congrArg (fun X : Spot r => X.block.root) h2
  have hval : r.2.key a.val = u := by
    have h1 : SignAt r (r.2.key (r.2.ownKey u)) k a := by rw [show r.2.key (r.2.ownKey u) = u from r.2.key.apply_symm_apply u]; exact hs
    rw [signAt_val h1]
    exact r.2.key.apply_symm_apply u
  suffices ha : a ∈ Reading.onChain (⟨B.root⟩ : Name r) from ⟨a, ha, by rw [hval]⟩
  rcases hrows a (mem_atts_of_processed hqi hproc) (.inl ⟨by rw [← hσ]; exact hh, by rw [← hσ]; exact hone⟩) with ha | ⟨Y, hY, hYP, ha⟩
  · exact ⟨⟨B.root⟩, B, .inl rfl, ⟨hB, rfl⟩, ha⟩
  · refine ⟨⟨Y.root⟩, Y, ?_, ⟨S.sub hY, rfl⟩, ha⟩
    exact ((S.le_iff (sound hc) hY hP).2 hYP).trans ((Reading.covBy_iff (sound hc) hB).2 hpar).le

end Consensus.Layers.Slots.EpbsRun
end
