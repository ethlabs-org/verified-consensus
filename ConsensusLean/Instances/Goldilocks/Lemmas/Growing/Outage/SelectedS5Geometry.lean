module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedInvariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.S5Geometry
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views

public section

/-! # Selected-certificate geometry above and below the justification cache

The retained crossing certificate supplies one honest source. All store reads
are bounded by the observation horizon; no stock count margin is used.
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

/-- Under Lo, the bounded justification cache is below the protected prefix. -/
theorem J_anc_of_lo_at_with {i : Nat} (hinv : OutageLockInvWith D i)
    {y : Fin sp.n} {k : Nat} {t : Time} (hk : k ≤ i) (ht0 : 0 ≤ t)
    (hth : t ≤ horizon) (ht : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    (hLo : ¬ HiAt tr H D.P y k) :
    Anc (tr.HonestBlocksAt H) (tr.state y k).fg.J D.P := by
  rcases (hinv.caches y k t hk ht0 hth ht hy).2 with h | h
  · exact h
  · by_cases hr : (tr.state y k).fg.J.root = D.P.root
    · have hJ := (D.geometry.cache y k t ht0 hth ht hy).2.1
      have hJU : (tr.state y k).fg.J ∈ tr.HonestBlocksAt H :=
        ⟨y, k, t, ht0, ht, hy, hJ⟩
      rw [D.coherent.1 hJU D.hP.1 hr]
      exact .refl
    · exact (hLo (hiAt_iff.mpr ⟨h, hr⟩)).elim

end Consensus.Goldilocks.Compose.Growing

end
