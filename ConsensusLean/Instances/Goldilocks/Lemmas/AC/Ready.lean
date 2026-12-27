module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.VoteBranch

public section

/-! # Goldilocks AC: what an honest vote's call shows

The read point of an honest vote has the block stamps of the state its call leaves
(`readPoint_blockStamp_eq`), and a vote cast before `t_s + Δ` names a proposal of its slot
(`cast_proposal`, the computed-head guard of `try_vote`). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}

/-- The read point of an honest vote has the block stamps of the state its call leaves. -/
theorem readPoint_blockStamp_eq
    {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {e : Em sp FGP} (hc : CastAt tr y i ℓ e) :
    e.readPoint.blockStamp = (tr.post i).blockStamp := by
  rw [post_of_castAt hr hy hc, AC.optimistic_blockStamp,
    AC.admitVote_blockStamp]

/-- An honest early vote names a block of its current slot. -/
theorem cast_proposal
    {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (ht : tr.time i < sp.ts e.msg.slot + sp.Δ) :
    ∃ P ∈ ℓ.frame.tree, P.slot = e.msg.slot ∧ e.msg.head = P.root := by
  have hb := voteBranchAt_iff.1 (voteBranchAt_of_castAt hr hy hc)
  obtain ⟨-, hslot, -, hhead⟩ := castAt_spec hr hy hc
  have hΦ : FrameOK ℓ.frame := by
    rcases hr.frameLaw y hy i ℓ hc.1 with ⟨-, _, -, -, h⟩ | ⟨_, _, -, -, -, h⟩ <;>
      exact h.1.1
  refine ⟨_, getHead_mem_of_finalized_mem hΦ.rooted.1
    (fun _ h => voteDomain_subset_tree h.1) _ _ _ _, ?_, hhead⟩
  rw [hslot] at ht ⊢
  by_contra hn
  exact headReady_iff.1 hb.2.2.2.2.2.1 ⟨ht, Or.inr (by rwa [voterHead_eq])⟩

end Consensus.Goldilocks.AC

end
