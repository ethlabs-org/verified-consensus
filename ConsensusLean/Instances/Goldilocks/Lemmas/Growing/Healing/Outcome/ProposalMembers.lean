module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SourceCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.MemberTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ResetSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.Domain
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.PivotWalk
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LocksWF
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

/-! # Pre-cut healed members below a post-drain proposal parent -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
  {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {hold : Time}

/-- The committee counts of finite reset premises, from the lock floor of the healed family on. -/
private theorem committeeBounds_from_lockFloor
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold) :
    Compose.Growing.CommitteeBoundsFrom tr H (Generic.dictOfTime sp cm) (healedLockFloor sp a)
      b := by
  have hΔ := sp.toParams.hΔ
  have hgz := ProtocolBlocks.lt_cutZ sp g
  have hcut {m : Nat} (hm : healedLockFloor sp a ≤ m) : cutZ sp.toParams g ≤ sp.ts m :=
    hp.clean_window_timing_at hm m (by have := sp.two_le_k; omega)
  refine ⟨fun m d hm h1 hdb _ => ?_, fun m d hm h0 hdb _ => ?_⟩
  · have := hcut hm
    exact KernelProof.faultBoundK_late_at hp (by linarith) (by linarith) (by linarith) h1 hdb
  · have := hcut hm
    rw [hp.committeeFacts.hsize m]
    exact hp.committee_cs2_at (by linarith) (h0.trans hdb) (by linarith [AC.gbar_nonneg g]) hdb

/-- A healed member written before the proposal, with a strictly earlier label, lies below
the proposal's parent. The writing cut in `hmember` is essential: a member of label `u - 1`
written after the proposal is not an input to this statement.

Proof route: a high origin is passed by `reset_proposal_passes_at`; every other member by the
generic walk `Compose.Growing.proposal_walk_passes_from`. The proposer holds the member that its
writer's frame relays, viable or below `Σ.F` (`held_target_proposal_domain_before_covered_at`). S2
supplies the previous-slot votes for labels strictly before `u - 1`; at the adjacent label the
updates occur too late, so the member is its writer's optimistic selection. S1 compares the member
with the writes of the live stored locks. -/
theorem reset_proposal_passes_member_before_at
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    (hcover : HighSourceCover tr H g a b)
    {p : Fin sp.n} {i u : Nat} (hpH : p ∈ H (tr.time i))
    (hR : drainTime sp a ≤ sp.ts u)
    {ell : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ell.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts u) (hib : tr.time i ≤ b)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hmember : HealedMemberBefore tr H g a b C s i) (hs : s < u) :
    Anc (tr.HonestBlocksAt H) C d.head := by
  have hm := hp.run.time_mono
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  -- a member other than a high origin is in its writer's frame, at an update or its own selection
  obtain ⟨x, r, ellx, hx, hri, hcx, hCx, hw⟩ | ⟨x, r, hri, ho⟩ :
      (∃ x r ellx, x ∈ H (tr.time r) ∧ r < i ∧ tr.projAC.CallAt x r ellx ∧ C ∈ ellx.frame.tree ∧
        (AC.UpdateAt tr.projAC x r s ellx ∨ ∃ CV, AC.OptimisticLockAt tr.projAC x r s C CV)) ∨
      ∃ x r, r < i ∧ HighOrigin tr H g x r s C := by
    rcases healedMemberBefore_iff.1 hmember with
      ⟨-, x, r, CV, hri, hx, -, ⟨ell', hu, hconf, -⟩ | hop⟩ |
      ⟨-, x, r, hri, hx, -, ⟨CV, ⟨ell', D, hu, -, hsel, -⟩ | hop⟩ | ⟨ell', D, hu, -, hsel⟩⟩ |
      ⟨x, r, hri, -, ho⟩
    · exact Or.inl ⟨x, r, ell', hx, hri, hu.1, (AC.deepest_mem hconf).1.1, Or.inl hu⟩
    · obtain ⟨ell', hc, hCt⟩ := Healing.fastLock_mem (Or.inr hop)
      exact Or.inl ⟨x, r, ell', hx, hri, hc, hCt, Or.inr ⟨CV, hop⟩⟩
    · exact Or.inl ⟨x, r, ell', hx, hri, hu.1, (AC.deepest_mem hsel).1.1.1, Or.inl hu⟩
    · obtain ⟨ell', hc, hCt⟩ := Healing.fastLock_mem (Or.inr hop)
      exact Or.inl ⟨x, r, ell', hx, hri, hc, hCt, Or.inr ⟨CV, hop⟩⟩
    · exact Or.inl ⟨x, r, ell', hx, hri, hu.1, (AC.deepest_mem hsel).1.1.1, Or.inl hu⟩
    · exact Or.inr ⟨x, r, hri, ho⟩
  swap
  · obtain ⟨CV, ell', D, -, hf, -⟩ := ho.2.2.1
    exact hp.reset_proposal_passes_at hpH hR hci hcall hd hti hib C ⟨x, r, s, ho,
      Outcome.fastLock_time_lt_at hp.run hf hs (by linarith [hm hri.le])⟩
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have hv : sp.ts (((v + 1 : Nat) : Int) - 1) = sp.ts v := by congr 1; push_cast; ring
  have hsucc := AC.ts_succ v (sp := sp)
  have huv : sp.slot a + 2 * sp.k + 5 ≤ v + 1 := by
    rw [drainTime_eq] at hR
    exact_mod_cast (AC.ts_le_iff sp).1 hR
  have hfloor : healedLockFloor sp a + sp.k ≤ v + 1 := by
    simp only [healedLockFloor, cleanLabel_eq]
    omega
  have hgv : gbar g + 4 * sp.Δ ≤ sp.ts v := by
    have := hp.clean_window_timing_at le_rfl v (by simp only [healedLockFloor] at hfloor; omega)
    linarith [ProtocolBlocks.lt_cutZ sp g]
  have hC := hmember.healedOrigin
  -- the write is a step before the proposal, and only a selection has the adjacent label
  obtain ⟨hr, hadj⟩ : tr.time r + sp.Δ ≤ tr.time i ∧
      (s = v → ∃ CV, AC.OptimisticLockAt tr.projAC x r s C CV) := by
    rcases hw with hu | ⟨CV, hop⟩
    · have ht : tr.time r = sp.ts s + 6 * sp.Δ := hu.2.2.1
      have hsv : s + 2 ≤ v + 1 := Compose.ts_add_two_le (by linarith [hm hri.le])
      have := Compose.ts_le_ts (sp := sp) hsv
      have := AC.ts_succ (s + 1) (sp := sp)
      have := AC.ts_succ s (sp := sp)
      exact ⟨by linarith, fun h => by omega⟩
    · have := (Compose.Growing.optimistic_time_at hp.run hop).2
      have := Compose.ts_le_ts (sp := sp) (show s + 1 ≤ v + 1 by omega)
      have := AC.ts_succ s (sp := sp)
      exact ⟨by linarith, fun _ => ⟨CV, hop⟩⟩
  have hdom := ProposalImpl.held_target_proposal_domain_before_covered_at hp hpH hci hcall hd hti
    hib (frame_relay_before_at hp.run hp.noColl hp.sync hp.catchUp hx hpH
      (fun q hq hrs => hp.noRestart p q (hp.run.antitone (hm hq) hpH) hrs ((hm hq).trans hib))
      hcx hci hCx (by linarith) hr)
    (by
      obtain ⟨z, q, m, S, hS, hqb, -, hqt⟩ := hp.reset_seed_before_slot_at hR
      exact ⟨z, q, m, S, hS, hqt, hcover.s1 C s S m hC (.of_high hqb hS)⟩)
    (compatibleWithOrigins_iff.2 ⟨fun z q m O hq hO =>
      hcover.s1 C s O m hC (.of_high ((hm hq.le).trans hib) hO),
      fun _ D m hD _ => hcover.s1 C s D m hC hD.healedOrigin⟩)
  obtain ⟨hPhi, hPhiU⟩ := Compose.Growing.frameIn_at hp.run hp.noColl hpH hci
  refine Compose.Growing.proposal_walk_passes_from hp.run hp.noColl
    (Compose.Growing.sleepyServiceFrom_of_reset hp.run hp.sync.toAC hp.catchUp (by linarith))
    hpH hci hcall hd hti hib v.succ_pos (σ₀ := healedLockFloor sp a) (by omega)
    (by rw [hv]; linarith) (le_max_of_le_left (by rw [hv]; linarith)) (hdom.symm.imp_left (·.1))
    (fun hCt => hdom.imp_left fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U
      (Compose.Growing.honestBlocksAt_coherent hp.run hp.noColl) hPhi hPhiU hCt h hPhi.rooted.1)
    ?_ (fun l hl hlive D hD => hcover.s1 D l.slot C s (.of_lock ?_ (hD.mono hib)) hC)
    hp.committeeFacts hp.committeeBounds_from_lockFloor
  · rcases (show s = v ∨ s < v by omega) with rfl | hsv
    · obtain ⟨CV, hop⟩ := hadj rfl
      exact Or.inr ⟨x, r, CV, hx, hop⟩
    · exact Or.inl fun z q e he hes hqb => hcover.s2 C s hC z q e he hqb (by omega)
  · -- a live lock expires at most `k` slots after its label
    have hwf := Compose.locksWF_state (hp.run.upTo (hp.run.time_nonneg i)) (hp.noColl.upTo _) hpH i
    rw [RunTrace.upTo_state_of_le hm le_rfl] at hwf
    have hcap := hwf.cap hl
    have hsl := (AC.ts_le_iff_le_slot sp (hp.run.time_nonneg i) _).1 hti.ge
    change sp.slot (tr.time i) ≤ l.expiry at hlive
    omega

/-- A finalized cache observed after the reset lies below a strictly later proposal head.
Its earlier high origin or label-bounded healed member is passed by the proposal. -/
theorem finalized_below_later_proposal_head_at
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {z p : Fin sp.n} {r i u : Nat} (hz : z ∈ H (tr.time r))
    (ha : a ≤ tr.time r) (hpH : p ∈ H (tr.time i))
    (hR : drainTime sp a ≤ sp.ts u)
    {ell : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hci : tr.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ell.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts u) (hib : tr.time i ≤ b) (hrt : tr.time r < sp.ts u) :
    Anc (tr.HonestBlocksAt H) (tr.state z r).fg.F d.head := by
  have hrb : tr.time r ≤ b := hrt.le.trans (hti ▸ hib)
  rcases ProposalImpl.finalized_below_high_origin_or_covered_before_at hp hz ha hrb with
      ⟨x, q, s, O, ho, hqr, _, hFO⟩ | hf
  · exact hFO.trans (hp.reset_proposal_passes_at hpH hR hci hcall hd hti hib O
      ⟨x, q, s, ho, hqr.trans_lt hrt⟩)
  · obtain ⟨hc, C, s, hC, hsr, hFC⟩ := coveredBefore_iff.1 hf
    have hsu : s < u := by
      have hu := (AC.ts_le_iff_le_slot sp (hp.run.time_nonneg r) u).not.mp (not_le.2 hrt)
      omega
    exact hFC.trans (hp.reset_proposal_passes_member_before_at hc hpH hR hci hcall hd hti hib
      (hp.member_before_proposal_of_cast_deadline_at hti (by linarith [sp.toParams.hΔ]) hC hsu)
      hsu)

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
