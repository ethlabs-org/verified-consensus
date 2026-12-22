module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.High
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.CertsAgree

public section

/-! # A low finalized block is below every bounded high origin, under growing faults

`ResetPremisesUpTo.low_finalized_below_origin_at`: for a reader honest at `t ≤ b` with
`Σ.h_j ≤ H_z`, its `Σ.F` is below the high origin's block, held by its writer at its write `≤ b`,
because a finality count names the block of every certificate that leaves its height
(`CertsAgree.F_anc_of_hj_lt`). -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- A low finalized block of a reader honest at `t ≤ b` is below every bounded high origin. -/
theorem low_finalized_below_origin_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {m : Nat} {t : Time} (ht : 0 ≤ t) (hle : ∀ q < m, tr.time q ≤ t)
    (hy : y ∈ H t) (htb : t ≤ b) (hlow : (tr.state y m).fg.hj ≤ HZ tr H g) {x : Fin sp.n}
    {i j : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))} (ho : HighOrigin tr H g x i j B)
    (hib : tr.time i ≤ b) :
    Anc (tr.HonestBlocksAt H) (tr.state y m).fg.F B :=
  hp.agree.F_anc_of_hj_lt hp.run.toLocalRun
    (Compose.Growing.honest_blocks_coherent hp.run hp.noColl) ht htb hle hy
    (hp.run.time_nonneg i) hib (fun _ hq => hp.run.time_mono hq.le)
    (hp.run.antitone (le_max_right _ _) ho.1) (Outcome.high_origin_mem_at hp.run hp.noColl ho)
    (by have := ho.2.2.2; omega)

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
