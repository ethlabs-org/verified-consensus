module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.OperationalPersistence

public section

/-! # The anchor chain of a window through a horizon, under growing faults

The window anchor chain under growing faults: from the finite reset premises and
Catch(2Δ), honest proposals of increasing post-drain slots form an honest-ancestry chain, by the
growing C4 wrappers (`honest_proposal_below_next_upTo_at`, `honest_proposal_below_later_upTo_at`).
Guards as in the static form: `t_{s₁} ≤ b`, and `t_{s₀} + 6Δ ≤ b` for an adjacent pair. -/

namespace Consensus.Goldilocks.Obligations.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- **S3, anchor part, through the horizon**, under growing faults: with `t_{s₁} ≤ b`, and
`t_{s₀} + 6Δ ≤ b` when `s₁ = s₀ + 1`. -/
theorem anchors_chain_upTo_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {s₀ s₁ : Nat}
    {P₀ P₁ : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP₀ : Healing.Growing.HonestProposalRun tr H proposer s₀ P₀)
    (hR : Healing.drainTime sp a ≤ sp.ts s₀)
    (hP₁ : Healing.Growing.HonestProposalRun tr H proposer s₁ P₁) (hs : s₀ < s₁)
    (hb : sp.ts s₁ ≤ b) (hadj : s₁ = s₀ + 1 → sp.ts s₀ + 6 * sp.Δ ≤ b) :
    Anc (tr.HonestBlocksAt H) P₀ P₁ := by
  rcases Nat.lt_or_ge s₁ (s₀ + 2) with hl | hl
  · obtain rfl : s₁ = s₀ + 1 := by omega
    exact honest_proposal_below_next_upTo_at hp hP₀ hR hP₁ (hadj rfl)
  · exact honest_proposal_below_later_upTo_at hp hP₀ hR hP₁ hl hb

end Consensus.Goldilocks.Obligations.Growing

end
