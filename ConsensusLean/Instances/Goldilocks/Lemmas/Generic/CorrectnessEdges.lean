module
public import ConsensusLean.Milestones.Shape.Obligations
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.ClaimTransports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.ChainRepresentationEdges
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.EngineEdges
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.CorrectLocal

public section

/-! # The suppliers of a run

`LocalClaimSuppliers` is what a protocol proves about one valid run, for any quorum rule. Its first
part, `SleepyClaimSuppliers`, is enough for the sleepy and outage claims.
`FixedSetSuppliers` is what a fixed validator set adds: its bounds on the number of faulty
validators give the facts about the rule. `ClaimReductionEdges` proves the claims from them. -/

namespace Consensus.Goldilocks.Generic

open Shape Blocks

/-- What one valid run supplies to the sleepy and outage claims, each named once. No timing
assumption is needed for it. Outage policy and stored-read context are data parameters. -/
structure SleepyClaimSuppliers {P : Params} {A : NodeAC P} {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : ChainShapeFamily O Info}
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    {rho : Model.Run (compiled F) E} {payload : A.Blk → Set Nat}
    (M : RunMap rho payload) {fgHold : Time} (C : ACCorrectLocal A M.signer fgHold)
    (K : Contract ProgressReq)
    (D : OutagePolicy M) (R : StoredReadContext M) : Prop where
  /-- The map's trace is a run of the protocol. -/
  run : GrowingRunTransport M C.run
  regime : RegimeTransport M K C
  reads : ReadRepresentation M
  honestReads : HonestReadTransport M
  coherent : ¬ rho.HashCollision → Coherent (M.trace.HonestBlocksAt M.honest)
  engineRead : EngineReadPoint M
  localRead : LocalReadPoint C
  sleepyProposal : SleepyLayer1.ProposalCoverage M C
  sleepyRead : SleepyLayer1.ReadSafety M C
  sleepyWindows : SleepyWindowSupply M K C
  outageRead : OutageReadPoint C
  progress : ProposalProgressTransport M
  sleepyWitness : SleepyProposalWitness M K C
  outage : OutageTransport M D K
  recovery : OutageRecoveryBinding M K C
  outageService : OutageServiceSupply M K C
  resilience : ResilienceTipTransport M
  storedRead : StoredReadTransport M R

/-- What one valid run supplies to all claims: `SleepyClaimSuppliers` and the healthy part. `Led` is
the final premise at an index and a GST. Nothing
here depends on the quorum rule or bounds the faulty validators. -/
structure LocalClaimSuppliers {P : Params} {A : NodeAC P} {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : ChainShapeFamily O Info}
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    {rho : Model.Run (compiled F) E} {payload : A.Blk → Set Nat}
    (M : RunMap rho payload) {fgHold : Time} (C : ACCorrectLocal A M.signer fgHold)
    (K : Contract ProgressReq) (Led : K.Idx → Time → Prop)
    (D : OutagePolicy M) (R : StoredReadContext M) : Prop
    extends SleepyClaimSuppliers M C K D R where
  /-- Output validity on valid executions, without a readiness or regime premise. -/
  outputValidity : OutputValidityEdge M
  chains : ChainRepresentation A M.chain M.header
  honestChains : HonestChainReads M
  healthyRead : HealthyReadPoint C
  deadlines : ClaimDeadlineFit M K C
  proposalWitness : ProposalWitnessRefinement M K C
  deadlinePremises : DeadlinePremisesSupply M K fgHold
    ((K.params.slowDelay : Time) * E.ΔAC + fgHold)
  finalWindow : FinalWindowSupply M K Led C.catchUp C.hold
  finalReads : FinalReadTransport M C ((K.params.slowDelay : Time) * E.ΔAC + fgHold)
  preparation : PreparationPremisesSupply M K fgHold ((K.params.slowDelay : Time) * E.ΔAC + fgHold)
  resetBudget : ResetHealBudgetSupply M K C
  healedAncestry : HealedReadAncestry M K R

/-- What a fixed validator set adds on one run: the facts about the quorum rule that its regimes
give, and accountability by number of validators. -/
structure FixedSetSuppliers {P : Params} {A : NodeAC P} {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : ChainShapeFamily O Info}
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    {rho : Model.Run (compiled F) E} {payload : A.Blk → Set Nat}
    (M : RunMap rho payload) {fgHold : Time} (C : ACCorrectLocal A M.signer fgHold)
    (K : Contract ProgressReq) : Prop where
  healthy : ∀ gst, (Sys F V).Healthy (shapeProgress F V).toExternal K gst ⟨E, rho⟩ →
    HealthyFacts M K gst
  sleepy : SleepyFaultyFail M K
  outage : OutageFaultyFail M K
  accountability : ActualReadAccountability M C.run
  accountableFraction : AccountableFractionFit P K

/-- Every claim is vacuous without validators: reads have a validator argument, and
proposal liveness requires an existing ready reader. No regime or excuse is used. -/
theorem shapeClaimsAt_of_isEmpty {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (F : ChainShapeFamily O Info)
    (K : Contract ProgressReq) (V : Type) [Fintype V] [DecidableEq V]
    (h : IsEmpty V) : ShapeClaimsAt F K V where
  outputValid := fun _ _ _ _ _ v => (h.false v).elim
  nested := fun _ _ _ _ _ _ _ _ _ v => (h.false v).elim
  finalMonotone := fun _ _ _ _ v => (h.false v).elim
  finalAccountable := fun _ _ _ _ _ => Or.inl (fun u => (h.false u).elim)
  healthyLive := fun _ _ _ _ _ _ _ _ =>
    Or.inl (fun _ _ _ hr => (h.false hr.choose).elim)
  sleepySafe := fun _ _ _ _ _ _ _ =>
    Or.inl ⟨fun u => (h.false u).elim, fun v => (h.false v).elim⟩
  sleepyLive := fun _ _ _ _ _ _ _ _ =>
    Or.inl (fun _ _ _ hr => (h.false hr.choose).elim)
  healedSafe := fun _ _ _ _ _ _ _ _ _ =>
    Or.inl ⟨fun u => (h.false u).elim, fun v => (h.false v).elim⟩
  persists := fun _ _ _ _ _ _ _ _ => Or.inl (fun v => (h.false v).elim)

/-- A property of local suppliers over every signer survives transporting a supplier along a
signer equality. In particular, every field whose type does not mention the signer is unchanged:
take `Q s C' := C'.f = C.f`. -/
theorem ACCorrectLocal.cast_signer {P : Params} {A : NodeAC P} {sg sg' : A.Msg → Fin P.n}
    (h : sg = sg') {fgHold : Time} (C : ACCorrectLocal A sg fgHold)
    (Q : ∀ s, ACCorrectLocal A s fgHold → Prop)
    (hC : Q sg C) : Q sg' (h ▸ C) := by
  subst h
  exact hC

end Consensus.Goldilocks.Generic

end
