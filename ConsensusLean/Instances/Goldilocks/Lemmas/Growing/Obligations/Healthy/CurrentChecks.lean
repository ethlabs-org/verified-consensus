module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.ReadContextDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SeedRead
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.StoredLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SourceOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.StoredSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ResultLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.ResultDomain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LeftEntry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LowFinalized
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HeldRoots
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ViableSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HealedSafetyConditional
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.SeedCandidate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LocksWF
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor

public section

/-! # The current-read checks of healed safety under growing faults

The healed-safety checks on a reader's current state at a read point after the
repair window (`RepairReadContext`), with the reader honest at its read time and every source
writer honest at its own cut:

* `healthy_current_live_candidates_at`: the reader's live lock blocks and fork-choice root are
  compatible with its looked-up record;
* `healthy_current_record_viable_at`: a looked-up record not below the fork-choice root is
  viable;
* `healthy_current_vote_domain_of_quarantine_at`, `healthy_current_stored_locks_at`: the
  vote-domain and stored-lock arms of a recent actual result;
* `healthy_current_live_chain_at`: the reader's live lock blocks are pairwise compatible.

The record's clean source comes from the receiver repair
(`record_sources_before_now_at`) and the reset seed from
`reset_seed_held_at_read_at`. -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation Blocks Shape

section Repair

variable {sp : AC.ACParams}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)} {g b : Time}
  {cm : Time → Finset (Fin sp.n)} {βK : ℚ}

/-- The reader's frame at a read point of its context is well formed, inside the blocks held while
honest. -/
private theorem read_frame (D : RepairSchedule tr H proposer dg g b cm βK)
    {O : RepairOpening D} {y : Fin sp.n} {n : Nat} {t : Time} (C : RepairReadContext D O y n t) :
    FrameOK (Node.frame (tr.state y n)) ∧
      (Node.frame (tr.state y n)).tree ⊆ tr.HonestBlocksAt H :=
  ⟨Compose.Growing.frameOK_at D.reset.run C.time_nonneg C.honest C.readPoint.1,
    fun _ hX => ⟨y, n, t, C.time_nonneg, C.readPoint.1, C.honest, hX.1⟩⟩

/-- Blocks of the reader's frame compatible in the blocks held while honest are compatible in the
frame. -/
private theorem read_compatible (D : RepairSchedule tr H proposer dg g b cm βK)
    {O : RepairOpening D} {y : Fin sp.n} {n : Nat} {t : Time} (C : RepairReadContext D O y n t)
    {X Y : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (Node.frame (tr.state y n)).tree)
    (hY : Y ∈ (Node.frame (tr.state y n)).tree)
    (h : Goldilocks.Compatible (tr.HonestBlocksAt H) X Y) :
    Goldilocks.Compatible (Node.frame (tr.state y n)).tree X Y := by
  have hU := Compose.Growing.honest_blocks_coherent D.reset.run D.reset.noColl
  obtain ⟨hPhi, hsub⟩ := read_frame D C
  exact h.imp (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hsub hX h hY)
    (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hsub hY h hX)

/-- A live lock block of the reader is below the block of a stored lock with a clean label. -/
private theorem read_live_lock (D : RepairSchedule tr H proposer dg g b cm βK)
    {O : RepairOpening D} {y : Fin sp.n} {n : Nat} {t : Time} (C : RepairReadContext D O y n t)
    {X : AC.Blk sp.n (List (FG.Att sp.n))}
    (hX : X ∈ AC.liveLockBlocks sp (tr.state y n).ac.locks (Node.frame (tr.state y n)) t) :
    ∃ l ∈ (tr.projAC.state y n).locks, Healing.cleanLabel sp D.resetTime + sp.k + 2 ≤ l.slot ∧
      ∃ B ∈ tr.HonestBlocksAt H, B.root = l.block ∧ Anc (tr.HonestBlocksAt H) X B := by
  have hrun := D.reset.run
  have hst := Trace.upTo_state tr y C.readPoint.1
  obtain ⟨hPhi, hsub⟩ := read_frame D C
  have hwf := Compose.locksWF_state (hrun.upTo C.time_nonneg) (D.reset.noColl.upTo t) C.honest n
  rw [hst] at hwf
  have hac := Compose.projAC_state (hrun.upTo C.time_nonneg).toLocalRun C.honest n
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC y C.readPoint.1, hst] at hac
  obtain ⟨l, hl, B, hB, hBr, hlive, rfl⟩ := AC.mem_liveLockBlocks_of_wf hPhi hwf hX
  have hdrain : Healing.drainTime sp D.resetTime ≤ t := by
    linarith only [O.drain, C.repaired, sp.toParams.hΔ]
  exact ⟨l, hac ▸ hl, Healing.drain_stored_lock_label hdrain hlive, B, hsub hB, hBr,
    (AC.viableAncestor_anc hPhi hB).2.mono hsub⟩

/-- **The current looked-up record is an ancestor candidate**, at a read point after the repair
window: it is the fork-choice root, or its clean source and the guarded reset seed make it one. -/
private theorem read_record_candidate (D : RepairSchedule tr H proposer dg g b cm βK)
    {O : RepairOpening D} {y : Fin sp.n} {n : Nat} {t : Time} (C : RepairReadContext D O y n t)
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : AC.lookup (Node.frame (tr.state y n)) (tr.state y n).ac.latestConfirmed = some R) :
    (Node.frame (tr.state y n)).AncestorCandidate R := by
  have hcover := record_sources_before_now_at D O C.readPoint C.honest C.repaired
    C.repairedCut
  rw [hR, Option.getD_some, recordCover_iff] at hcover
  rcases hcover with rfl | ⟨x, q, s, B, CV, hx, -, hqt, hs, hsrc, hRB⟩
  · exact Or.inl .refl
  have hqb := hqt.trans C.time_bound
  rw [D.cleanLabel_eq] at hs
  obtain ⟨z, r, l, S₀, hseed, hrb, -, -, hhold⟩ := D.reset.reset_seed_held_at_read_at C.readPoint
    C.time_bound C.honest O.drain O.late C.repaired C.repairedCut
  have hcmp : ∀ z r l B₀, tr.time r ≤ b → Healing.Growing.HighOrigin tr H g z r l B₀ →
      Goldilocks.Compatible (tr.HonestBlocksAt H) R B₀ := fun z r l B₀ hrb' ho =>
    tips_comparable_of_origin_witnesses_at
      (Compose.Growing.honest_blocks_coherent D.reset.run D.reset.noColl) hRB .refl
      (D.reset.clean_source_compatible_high_origin_at hx hsrc hs hqb ho hrb')
  exact D.reset.guarded_seed_ancestor_candidate_at_state_covered_at C.time_nonneg
    C.readPoint.1 C.honest C.time_bound (AC.lookup_eq_some hR).1 hseed hrb hhold
    (hcmp z r l S₀ hrb hseed)
    (Healing.Growing.ResetPremisesUpTo.compatibleWithOrigins_iff.2 ⟨fun z r l B₀ hrn ho =>
      hcmp z r l B₀ ((C.readPoint.1 r hrn).trans C.time_bound) ho,
      fun hc _ _ hD _ => D.reset.clean_source_compatible_healed_at hx hsrc hs hqb hRB hc
        hD.healedOrigin⟩)

/-- **Current anchor candidates are compatible with the current looked-up record**: the reader's
live lock blocks and its fork-choice root, at a read point after the repair window. -/
theorem healthy_current_live_candidates_at
    (D : RepairSchedule tr H proposer dg g b cm βK)
    {O : RepairOpening D} {y : Fin sp.n} {n : Nat} {t : Time} (C : RepairReadContext D O y n t)
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : AC.lookup (Node.frame (tr.state y n)) (tr.state y n).ac.latestConfirmed =
      some R) :
    ∀ X ∈ AC.liveLockBlocks sp (tr.state y n).ac.locks (Node.frame (tr.state y n))
        t ∪ {(Node.frame (tr.state y n)).F},
      Goldilocks.Compatible (Node.frame (tr.state y n)).tree X R := by
  obtain ⟨hPhi, -⟩ := read_frame D C
  rintro X (hX | rfl)
  swap
  · exact (read_record_candidate D C hR).elim Or.inr fun h => Or.inl h.2.1
  have hcover := record_sources_before_now_at D O C.readPoint C.honest C.repaired
    C.repairedCut
  rw [hR, Option.getD_some, recordCover_iff] at hcover
  rcases hcover with rfl | ⟨x, q, s, B, CV, hx, -, hqt, hs, hsrc, hRB⟩
  · -- the record is the finalized block, below every block of the frame
    exact Or.inr (hPhi.rooted.2 X hX.1)
  obtain ⟨l, hl, hlab, E, hE, hEr, hXE⟩ := read_live_lock D C hX
  exact read_compatible D C hX.1 (AC.lookup_eq_some hR).1 (tips_comparable_of_origin_witnesses_at
    (Compose.Growing.honest_blocks_coherent D.reset.run D.reset.noColl) hXE hRB
    (D.reset.clean_source_stored_lock_compatible_at hx C.time_nonneg C.readPoint.1 C.honest
      C.time_bound hsrc (D.cleanLabel_eq ▸ hs) (hqt.trans C.time_bound) hl hlab hE hEr).symm)

set_option linter.unusedVariables false in
/-- **A looked-up record not below the fork-choice root is viable**, at a read point after the
repair window: the record's clean source and the guarded reset seed make it an ancestor
candidate. The supplied recent result is not needed. -/
theorem healthy_current_record_viable_at
    (D : RepairSchedule tr H proposer dg g b cm βK)
    {O : RepairOpening D} {y : Fin sp.n} {n : Nat} {t : Time} (C : RepairReadContext D O y n t)
    {R B : AC.Blk sp.n (List (FG.Att sp.n))} {x : Fin sp.n} {r s : Nat}
    {CV : Set (AC.Vote sp.n)}
    (hx : x ∈ H (tr.time r)) (hr : AC.ResultAt tr.projAC x r s B CV)
    (hRB : Anc (tr.HonestBlocksAt H) R B) (hrb : tr.time r ≤ b)
    (hs : Healing.cutZ sp.toParams g ≤ sp.ts s) (hL : s < C.label)
    (hfc : ¬ (Node.frame (tr.state y n)).Anc R (Node.frame (tr.state y n)).F)
    (hR : AC.lookup (Node.frame (tr.state y n)) (tr.state y n).ac.latestConfirmed =
      some R) :
    R ∈ (Node.frame (tr.state y n)).viableTree (Node.frame (tr.state y n)).tree :=
  (read_record_candidate D C hR).resolve_left hfc

/-- **The vote-domain arm of a recent actual result**: the result's prefix is below the
fork-choice root or in the viable voter tree of every later cast of a node honest at it, given the
earlier later-label votes extend it; inside the deep quarantine (`hpre`). -/
theorem healthy_current_vote_domain_of_quarantine_at
    (D : RepairSchedule tr H proposer dg g b cm βK)
    {R B : AC.Blk sp.n (List (FG.Att sp.n))} {x : Fin sp.n} {r s : Nat}
    {CV : Set (AC.Vote sp.n)}
    (hx : x ∈ H (tr.time r)) (hr : AC.ResultAt tr.projAC x r s B CV)
    (hRB : Anc (tr.HonestBlocksAt H) R B) (hrb : tr.time r ≤ b)
    (hs : D.cleanLabel + sp.k + 2 ≤ s)
    (hpre : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g b) :
    ∀ z q ell e, z ∈ H (tr.time q) → AC.CastAt tr.projAC z q ell e →
      tr.time q ≤ b → s < e.msg.slot →
      (∀ w p e', p < q → Compose.Growing.HVoteAt tr H w p e' → s < e'.msg.slot →
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg R) →
      Anc (tr.HonestBlocksAt H) R ell.frame.F ∨
        R ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot) :=
  fun _ _ _ _ hz he hqb hse hprior =>
    Healing.Growing.ProposalImpl.result_prefix_vote_domain_before_of_quarantine_at D.reset
      hx hz hr hRB (D.cleanLabel_eq ▸ hs) hrb he hse hqb
      (fun w p hw hpq e' hv hs' => hprior w p e' hpq
        (Compose.Growing.hVoteAt_iff.mpr ⟨hw, hv⟩) hs') hpre

/-- **The stored-lock arm of a recent actual result**: the time-live stored locks at a cast of the
successor label, of a node honest at it, compare with the result's prefix. -/
theorem healthy_current_stored_locks_at
    (D : RepairSchedule tr H proposer dg g b cm βK)
    {R B : AC.Blk sp.n (List (FG.Att sp.n))} {x : Fin sp.n} {r s : Nat}
    {CV : Set (AC.Vote sp.n)}
    (hx : x ∈ H (tr.time r)) (hr : AC.ResultAt tr.projAC x r s B CV)
    (hRB : Anc (tr.HonestBlocksAt H) R B) (hrb : tr.time r ≤ b)
    (hs : D.cleanLabel + 2 * sp.k + 1 ≤ s) :
    ∀ z q ell e, z ∈ H (tr.time q) → AC.CastAt tr.projAC z q ell e →
      tr.time q ≤ b → e.msg.slot = s + 1 →
      ∀ l ∈ (tr.projAC.state z q).locks, sp.slot (tr.time q) ≤ l.slot + sp.k →
        l.slot ≤ s → ∀ Y ∈ tr.HonestBlocksAt H, Y.root = l.block →
          Goldilocks.Compatible (tr.HonestBlocksAt H) Y R := fun _ _ _ _ hz he hqb hes =>
  D.reset.result_prefix_stored_locks_at hx hz hr hRB (D.cleanLabel_eq ▸ hs) hrb hqb
    (hes.symm.trans (Compose.Growing.castAt_spec_at D.reset.run D.reset.noColl hz he).2.1).le

/-- **The reader's normalized live locks are pairwise compatible**, at a read point after the
repair window, through their clean stored provenance. -/
theorem healthy_current_live_chain_at
    (D : RepairSchedule tr H proposer dg g b cm βK)
    {O : RepairOpening D} {y : Fin sp.n} {n : Nat} {t : Time} (C : RepairReadContext D O y n t) :
    ∀ X ∈ AC.liveLockBlocks sp (tr.state y n).ac.locks
        (Node.frame (tr.state y n)) t,
      ∀ Y ∈ AC.liveLockBlocks sp (tr.state y n).ac.locks
        (Node.frame (tr.state y n)) t,
      Goldilocks.Compatible (Node.frame (tr.state y n)).tree X Y := by
  intro X hX Y hY
  obtain ⟨l, hl, hlab, B, hB, hBr, hXB⟩ := read_live_lock D C hX
  obtain ⟨m, hm, hmab, E, hE, hEr, hYE⟩ := read_live_lock D C hY
  exact read_compatible D C hX.1 hY.1 (tips_comparable_of_origin_witnesses_at
    (Compose.Growing.honest_blocks_coherent D.reset.run D.reset.noColl) hXB hYE
    (D.reset.clean_stored_locks_compatible_at C.time_nonneg C.readPoint.1 C.honest C.time_bound
      hl hm hlab hmab hB hBr hE hEr))

end Repair

end Consensus.Goldilocks.Obligations.Growing

end
