module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves

public section

/-! # The reset service as the generic service

A Goldilocks run's `ResetService` with the relay of `K` is `Generic.Service`, field for field
(`ResetService.toService`).
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- The reset service of a Goldilocks run, with the relay of `K` (`hkept`, which the reset
service does not carry), is the generic service (`Generic.Service`), field for field. -/
theorem ResetService.toService {g ΔF b hold : Time} (h : ResetService tr H g ΔF b hold)
    (hkept : ∀ x i B, x ∈ H (tr.time i) → B ∈ (tr.state x i).fg.keptSet →
      ∀ y j, y ∈ H (tr.time j) → tr.IsCall y j → tr.time j ≤ b →
        tr.deadline y j (max (tr.time i) g) sp.Δ ≤ tr.time j →
        B ∈ (tr.state y j).fg.keptSet) :
    Generic.Service tr H g ΔF b hold :=
  ⟨h.deltaF, h.message, h.block, h.relay, h.signedRow, h.hold_le, hkept⟩

end Consensus.Goldilocks.Healing.Growing

end
