module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.SleepyLayer1
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GoldilocksBridge
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Induction

public section

/-! # Goldilocks event and read adapters

The confirmation events of Goldilocks, the provenance statements of its outputs and reports, and
the premises of the window theorems (`Layer1Proofs`). Committee facts and slot constancy remain
explicit.
-/

namespace Consensus.Goldilocks.Generic.SleepyLayer1

open AC (ACParams)

/-- Updates, including vetoed results, and optimistic locks are confirmation events. -/
def goldilocksEvents (sp : ACParams) :
    Data (goldilocksNode sp) where
  ConfirmedEvent tr x k s B :=
    ∃ CV, AC.ResultAt tr.projAC x k s B CV ∨ AC.OptimisticLockAt tr.projAC x k s B CV

variable {sp : ACParams}
  {sign : Fin sp.n → Time → Bool} {G : Nat}


/-- The event projection records results and optimistic locks, without exposing the data body. -/
theorem goldilocksEvents_confirmedEvent_iff {tr : GoldilocksTrace sp} {x k s B} :
    (goldilocksEvents sp).ConfirmedEvent tr x k s B ↔
      ∃ CV, AC.ResultAt tr.projAC x k s B CV ∨ AC.OptimisticLockAt tr.projAC x k s B CV := by
  rfl

/-- Output provenance at the reader's actual evaluation time. -/
def GoldilocksOutputProvenance (sign : Fin sp.n → Time → Bool := fun _ _ => true)
    (G : Nat := 0) :
    Prop :=
  ∀ cm proposer dg H tr b,
    (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
      Compose.NoCollRun dg tr →
    ∀ y i t, HonestReadPoint tr H b y i t → ReadBoundary tr y i →
      confirmedRead tr y i t ∈ (tr.state y i).fg.tree ∧
      (Anchored (goldilocksEvents sp) tr H b t (confirmedRead tr y i t) ∨
        Anc (tr.HonestBlocksAt H) (confirmedRead tr y i t) (tr.state y i).fg.F)

/-- The output-provenance obligation at the actual evaluation time. -/
theorem goldilocksOutputProvenance_iff :
    GoldilocksOutputProvenance (sp := sp) sign G ↔
      ∀ cm proposer dg H tr b,
        (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
          Compose.NoCollRun dg tr →
        ∀ y i t, HonestReadPoint tr H b y i t → ReadBoundary tr y i →
          confirmedRead tr y i t ∈ (tr.state y i).fg.tree ∧
          (Anchored (goldilocksEvents sp) tr H b t (confirmedRead tr y i t) ∨
            Anc (tr.HonestBlocksAt H) (confirmedRead tr y i t) (tr.state y i).fg.F) := by
  rfl

/-- A report's source is genesis, below its finalized tip, or below a same-reporter event. -/
def GoldilocksSourceProvenance (sign : Fin sp.n → Time → Bool := fun _ _ => true)
    (G : Nat := 0) :
    Prop :=
  ∀ cm proposer dg H tr b,
    (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
      Compose.NoCollRun dg tr →
    ∀ y i B, y ∈ H (tr.time i) → tr.time i ≤ b → ReportAt tr y i B →
    B.root = sp.genesisRoot ∨
      Anc (tr.HonestBlocksAt H) B (tr.state y i).fg.F ∨
      ∃ k s B', k ≤ i ∧ y ∈ H (tr.time k) ∧ tr.time k ≤ b ∧
        (goldilocksEvents sp).ConfirmedEvent tr y k s B' ∧ Anc (tr.HonestBlocksAt H) B B'

/-- Source provenance retains the reporter and ancestry, with the finalized floor. -/
theorem goldilocksSourceProvenance_iff :
    GoldilocksSourceProvenance (sp := sp) sign G ↔
      ∀ cm proposer dg H tr b,
        (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
          Compose.NoCollRun dg tr →
        ∀ y i B, y ∈ H (tr.time i) → tr.time i ≤ b → ReportAt tr y i B →
        B.root = sp.genesisRoot ∨
          Anc (tr.HonestBlocksAt H) B (tr.state y i).fg.F ∨
          ∃ k s B', k ≤ i ∧ y ∈ H (tr.time k) ∧ tr.time k ≤ b ∧
            (goldilocksEvents sp).ConfirmedEvent tr y k s B' ∧
              Anc (tr.HonestBlocksAt H) B B' := by
  rfl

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
