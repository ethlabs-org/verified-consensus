module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.GateSlot

public section

/-! # Goldilocks outage: the slot arithmetic of a reader's latest gate

A reader ready at `t` from the recovery point `b₁ + 9Δ` has its latest gate at the slot
`s = slot(t − 6Δ)`. Its timing reads the slot schedule only, not the run or its fault model:

* `outage_stop_nonneg`: the outage ends at `b₁ ≥ 0`;
* `outage_latest_gate`: `b₁ ≤ t_s + Δ` and `t_s + 6Δ ≤ t < t_s + 10Δ`;
* `outage_gate_restarts`: the gate tick `t_s + 6Δ` is in slot `s + 1`, so a restart up to `t_s + 6Δ`
  is at or before `t_s`, and every restart allowed by joining at `t` is before the tick;
* `latestView_label_of_gate`: every latest view at `t` has label `s + 1`. -/

namespace Consensus.Goldilocks.Obligations
open AsChainShape
open Blocks Shape

variable (sp : AC.ACParams)

/-- **The latest gate of a read at `t`** from the recovery point `b + 9Δ` (`b ≥ 0`): the slot
`s = slot(t − 6Δ)` has `b ≤ t_s + Δ` and `t_s + 6Δ ≤ t < t_s + 10Δ`. -/
theorem outage_latest_gate {b t : Time} (hb : 0 ≤ b) (ht : b + 9 * sp.Δ ≤ t) :
    ∃ s : Nat, b ≤ sp.ts s + sp.Δ ∧ sp.ts s + 6 * sp.Δ ≤ t ∧ t < sp.ts s + 10 * sp.Δ := by
  exact Consensus.ProtocolBlocks.outage_latest_gate sp hb ht

/-- **The restarts around a gate.** With `t_s + 6Δ ≤ t < t_s + 10Δ`: the gate tick `t_s + 6Δ` is in
slot `s + 1`, so `t_{slot(t_s + 6Δ) − 1} = t_s`; and `slot t ≤ s + 2`, so
`t_{slot t − 1} ≤ t_s + 6Δ`. -/
theorem outage_gate_restarts {s : Nat} {t : Time} (h₁ : sp.ts s + 6 * sp.Δ ≤ t)
    (h₂ : t < sp.ts s + 10 * sp.Δ) :
    sp.ts ((sp.slot (sp.ts s + 6 * sp.Δ) : Int) - 1) = sp.ts s ∧
      sp.ts ((sp.slot t : Int) - 1) ≤ sp.ts s + 6 * sp.Δ := by
  exact Consensus.ProtocolBlocks.outage_gate_restarts sp h₁ h₂

/-- **The label of the latest view at a gate.** With `t_s + 6Δ ≤ t < t_s + 10Δ`, every latest view
at `t` has label `s + 1`. -/
theorem latestView_label_of_gate {FGP : Type} (st : AC.ACState sp.n) (Φ : AC.Frm sp.n FGP)
    {s : Nat} {t : Time} (h₁ : sp.ts s + 6 * sp.Δ ≤ t) (h₂ : t < sp.ts s + 10 * sp.Δ) :
    (AC.latestView sp st Φ t).2 = ((s + 1 : Nat) : Int) := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hs0 : (0 : Time) ≤ 4 * sp.Δ * s := by positivity
  apply (AC.latestView_snd_eq_iff sp (by
    simp only [AC.ACParams.ts] at h₁
    linarith)).mpr
  simp only [AC.ACParams.ts] at h₁ h₂
  simp only [AC.ACParams.ts]
  push_cast
  constructor <;> linarith

end Consensus.Goldilocks.Obligations

end
