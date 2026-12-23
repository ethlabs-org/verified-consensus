module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Viability

public section

/-! # Bounded selected-source candidate geometry

The crossing's retained certificate supplies one honest row at the observation.
Store height and ancestry facts come only from the shared geometry record.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith law labels horizon tr H proposer dg ini)

include D

/-- Source-compatible held blocks remain viable-ancestor candidates at bounded
honest observations, without any stock replay or fixed-population margin: every entry left on a
held chain is named by a source compatible with the block. -/
theorem held_candidate_of_rows_with {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hsrc : HonestRowsSourcedSigned tr H G y i)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hGB : ∀ S, G S → Compatible (tr.HonestBlocksAt H) S B)
    (hBt : B ∈ (Node.frame (tr.state y i)).tree) :
    (Node.frame (tr.state y i)).Anc B (Node.frame (tr.state y i)).F ∨
      B ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree := by
  refine SleepyKernel.held_viable_of_left_entries D.coherent D.geometry ht0 hth ht hy
    (fun E hE W hW hEW hET hlt => ?_) hBt
  have hsub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, i, t, ht0, ht, hy, hX⟩
  have height := D.geometry.height y i t ht0 hth ht hy
  have lift := D.geometry.lift_anc y i t ht0 hth ht hy
  obtain ⟨E', hE', hE'W, hE'h, hE'T, s, hs0, hst, S, hS, hSs⟩ :=
    crossing_source_with D ht0 hth ht hy hsrc hW (D.geometry.chain y i t ht0 hth ht hy E hE).1 hlt
  obtain ⟨X, hX, hXr, hXB⟩ :=
    source_entry_compatible_with D hs0 (hst.trans hth) hSs (hGB S hS)
  -- two entries of one height on a chain are one block
  have heq : E'.root = E.root := by
    rcases Anc.total D.coherent (hE'W.mono hsub) (hEW.mono hsub) with h | h
    · exact hE'T.symm.trans (((height _ _ (lift _ _ h hE)).2 hE'h.symm).symm.trans hET)
    · exact hE'T.symm.trans (((height _ _ (lift _ _ h hE')).2 hE'h).trans hET)
  exact D.coherent.1 hX (hsub hE) (hXr.trans heq) ▸ hXB

end Consensus.Goldilocks.Compose.Growing

end
