module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyEffective
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The reader-local part of operational update selection

The pool and live-lock hypotheses belong to one honest update, read at its own cut; no
cache-origin or service invariant is made static.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
variable {hold : Time}

/-- Early-resolved unanimous votes of the honest slot-`u` committee members and compatible live
locks determine the honest update. Only the pool's voters at the reading cut are counted: they are
committee members, fewer than half of the committee is faulty, and the members honest at the cut
all support `P`. -/
theorem ResetPremisesUpTo.ready_update_selection_of_pool_at {g ΔF a b : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {j u : Nat} {ell : ACLabel (goldilocksNode sp)}
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time j)) (hjb : tr.time j ≤ b) (hgu : AC.gbar g ≤ sp.ts u)
    (hu : AC.UpdateAt tr.projAC y j u ell) (hPt : P ∈ ell.frame.tree)
    (hPg : P.root ≠ sp.genesisRoot)
    (hpool : ∀ v, v ∈ H (tr.time j) → v ∈ (Generic.dictOfTime sp cm).committee u →
      ∃ vote ∈ (tr.projAC.state y j).pool u,
      vote.val = v ∧ vote.head = P.root ∧
      AC.resolutionTime (tr.projAC.state y j) ell.frame vote < AC.ETime.of (sp.ts u + 2 * sp.Δ) ∧
      ∀ vote' ∈ (tr.projAC.state y j).pool u, vote'.val = v → vote' = vote)
    (hlocks : ∀ L ∈ AC.liveLockBlocks sp (tr.projAC.state y j).locks ell.frame (tr.time j),
      Compatible (tr.HonestBlocksAt H) L P) :
    AC.getConfirmation sp (tr.projAC.state y j) ell.frame u = some P ∧
      ¬ AC.conflictsWithLock sp (tr.projAC.state y j).locks ell.frame (tr.time j) P ∧
      AC.fastSelect sp (tr.projAC.state y j) ell.frame u P = some P ∧
      tr.projAC.post j = AC.updateConfirmation sp (tr.projAC.state y j) ell.frame (tr.time j) u ∧
      (tr.projAC.post j).latestConfirmed =
        (AC.updateLatestConfirmed sp (tr.projAC.state y j) ell.frame P).latestConfirmed := by
  have hd0 := hp.run.time_nonneg j
  have hac := (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl).upTo hd0
  have hst := Trace.upTo_state tr.projAC y (d := tr.time j) (i := j)
    fun _ hk => hp.run.time_mono hk.le
  have ht : tr.time j = sp.ts u + 6 * sp.Δ := hu.2.2.1
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hac.localRun hy
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩)
  obtain ⟨hconf, hfast⟩ := AC.confirmation_of_unanimous_early_pool hPhi hPt hPg
    (Generic.dictOfTime sp cm) (hp.committeeFacts.hsize u)
    (fun v hv => hp.committeeFacts.hP.1 _ y hy j (fun _ hk => hp.run.time_mono hk.le) u v hv)
    (hp.committee_cs2_at hgu (by linarith [sp.toParams.hΔ]) hd0 hjb)
    (fun vote hm => AC.state_pool_slot sp hac.localRun hac.vstart hy j u vote (by rwa [hst]))
    hpool
  have hnv : ¬ AC.conflictsWithLock sp (tr.projAC.state y j).locks ell.frame (tr.time j) P := by
    have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
    refine AC.not_conflictsWithLock_of_forall fun L hL => ?_
    rcases hlocks L hL with h | h
    · exact Or.inr (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hPhiU hL.1 h hPt)
    · exact Or.inl (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hPhiU hPt h hL.1)
  have hpost := Obligations.post_of_update hac.localRun hy
    ((AC.upTo_updateAt hp.run.time_mono).mpr ⟨le_rfl, hu⟩)
  rw [hst] at hpost
  refine ⟨hconf, hnv, hfast, hpost, ?_⟩
  exact (congrArg AC.ACState.latestConfirmed hpost).trans
    (AC.updateConfirmation_latestConfirmed_of_some hconf hnv)

end Consensus.Goldilocks.Healing.Growing

end
