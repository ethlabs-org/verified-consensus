module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.SleepyLayer1
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GoldilocksBridge
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Induction

public section

/-! # The premises of the Goldilocks window theorems

They are used in `Layer1Proofs`. Committee facts and slot constancy remain explicit. -/

namespace Consensus.Goldilocks.Generic.SleepyLayer1

open AC (ACParams)

variable {sp : ACParams}

/-- Numerical data, the concrete finite sleepy service, the committee window and `FaultyFail`, for
any quorum rule: no count of the whole population. No local correctness supplier is
assumed by these adapters. The generic `SleepyServicePrefix` reaches the service through
`sleepyServiceBefore_of_prefix`. -/
def GoldilocksWindowPremises (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (p : EnvPoint (Fin sp.n)) (cm : Time → Finset (Fin sp.n))
    (c committeeLook ΔF b : Time) : Prop :=
  RunPointBinding tr H p ∧ b ≤ p.horizon ∧
  Regimes.catchUp sp ≤ c ∧ 5 * sp.Δ ≤ committeeLook ∧
  (∀ s, cm (sp.ts s + sp.Δ) = cm (sp.ts s)) ∧
  0 ≤ b ∧ Compose.Growing.SleepyServiceBefore tr H ΔF b ∧
  (∀ t d, 0 ≤ t → t ≤ d → d ≤ min b (p.lookAhead committeeLook t) →
    (cm t).Nonempty →
    let q := p.retain d
    (1 / 2 : ℚ) * (((q.readyAt c t ∩ cm t).card +
      (q.faultyAt t ∩ cm t).card : Nat) : ℚ) < ((q.readyAt c t ∩ cm t).card : ℚ)) ∧
  FaultyFail tr H b

/-- The premises of the window theorems. -/
theorem goldilocksWindowPremises_iff {tr : GoldilocksTrace sp}
    {H : Time → Set (Fin sp.n)} {p : EnvPoint (Fin sp.n)}
    {cm : Time → Finset (Fin sp.n)} {c committeeLook ΔF b : Time} :
    GoldilocksWindowPremises tr H p cm c committeeLook ΔF b ↔
      RunPointBinding tr H p ∧ b ≤ p.horizon ∧
      Regimes.catchUp sp ≤ c ∧ 5 * sp.Δ ≤ committeeLook ∧
      (∀ s, cm (sp.ts s + sp.Δ) = cm (sp.ts s)) ∧
      0 ≤ b ∧ Compose.Growing.SleepyServiceBefore tr H ΔF b ∧
      (∀ t d, 0 ≤ t → t ≤ d → d ≤ min b (p.lookAhead committeeLook t) →
        (cm t).Nonempty →
        let q := p.retain d
        (1 / 2 : ℚ) * (((q.readyAt c t ∩ cm t).card +
          (q.faultyAt t ∩ cm t).card : Nat) : ℚ) < ((q.readyAt c t ∩ cm t).card : ℚ)) ∧
      FaultyFail tr H b := by
  rfl

end Consensus.Goldilocks.Generic.SleepyLayer1

end
