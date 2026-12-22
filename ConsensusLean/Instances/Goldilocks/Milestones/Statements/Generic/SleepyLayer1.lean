module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.ReadPoint

@[expose] public section

/-! # Sleepy safety over the shared FG

These are supplier contracts, not proofs. The AC's induction is internal to the proof of an
instance.
-/

namespace Consensus.Goldilocks.Generic.SleepyLayer1

variable {P : Params} {A : NodeAC P} {sg : A.Msg → Fin P.n}

open Shape Blocks

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  {F : ChainShapeFamily O Info} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {rho : Model.Run (compiled F) E} {payload : A.Blk → Set Nat}

/-- Committee counts at every time `t ≥ 0`, using the committee look-ahead: in each nonempty
committee `cm t`, the ready members exceed fraction `θ` of the ready and faulty members, counted
on the view retained through each `d` with `t ≤ d ≤ min b (p.lookAhead C.committeeLook t)`. -/
def CommitteeWindow {fgHold : Time} (C : ACCorrectLocal A sg fgHold) (p : EnvPoint (Fin P.n))
    (cm : Time → Finset (Fin P.n)) (b : Time) : Prop :=
  ∀ t d, 0 ≤ t → t ≤ d → d ≤ min b (p.lookAhead C.committeeLook t) →
    (cm t).Nonempty →
    let q := p.retain d
    C.θ * (((q.readyAt C.catchUp t ∩ cm t).card +
      (q.faultyAt t ∩ cm t).card : Nat) : ℚ) <
      ((q.readyAt C.catchUp t ∩ cm t).card : ℚ)

/-- Safety of ready reads on the mapped run up to `b ≤` its horizon: two ready reads are
compatible, and a later read of the same reader extends the earlier one. The validators faulty when
an honest node first accepts a block are not a quorum for it (`FaultyFail`); apart from the
committee's participation, no count is assumed, so the row holds for any quorum rule. -/
def ReadSafety (M : RunMap rho payload) {fgHold : Time} (C : ACCorrectLocal A M.signer fgHold) :
    Prop :=
  ∀ ΔF b p, b ≤ rho.horizon →
    C.run.Run M.committee M.proposer M.digest M.honest M.trace →
    Compose.NoCollRun M.digest M.trace → RunPointBinding M.trace M.honest p →
    SleepyServicePrefix C M.trace M.honest ΔF C.look b →
    CommitteeWindow C p M.committee b → FaultyFail M.trace M.honest b →
    (∀ y z i j t u, ReadyReadPoint M.trace M.honest b C.catchUp y i t →
      ReadyReadPoint M.trace M.honest b C.catchUp z j u →
      ReadBoundary M.trace y i → ReadBoundary M.trace z j →
      Compatible (M.trace.HonestBlocksAt M.honest)
        (confirmedRead M.trace y i t) (confirmedRead M.trace z j u)) ∧
    (∀ y i j t u, ReadyReadPoint M.trace M.honest b C.catchUp y i t →
      ReadyReadPoint M.trace M.honest b C.catchUp y j u →
      ReadBoundary M.trace y i → ReadBoundary M.trace y j →
      i ≤ j → t ≤ u →
      Anc (M.trace.HonestBlocksAt M.honest)
        (confirmedRead M.trace y i t) (confirmedRead M.trace y j u))

/-- Proposal coverage at an actual read, under the premises of `ReadSafety`.
Coverage does not produce the proposal witness. -/
def ProposalCoverage (M : RunMap rho payload) {fgHold : Time}
    (C : ACCorrectLocal A M.signer fgHold) : Prop :=
  ∀ ΔF b p, b ≤ rho.horizon →
    C.run.Run M.committee M.proposer M.digest M.honest M.trace →
    Compose.NoCollRun M.digest M.trace → RunPointBinding M.trace M.honest p →
    SleepyServicePrefix C M.trace M.honest ΔF C.look b →
    CommitteeWindow C p M.committee b → FaultyFail M.trace M.honest b →
    ∀ B k y j t, ReadyProposal M.trace M.honest C.catchUp C.hold B k → 0 ≤ M.trace.time k →
    M.trace.time k + C.hold ≤ b → M.trace.time k ≤ b → M.trace.time k + C.margin ≤ t →
    ReadyReadPoint M.trace M.honest b C.catchUp y j t →
    ReadBoundary M.trace y j → t < M.trace.time j →
      Anc (M.trace.HonestBlocksAt M.honest) B (confirmedRead M.trace y j t)

/-- The committee count transports to every earlier retention charge. -/
def CommitteeTransport (M : RunMap rho payload)
    {fgHold : Time} (C : ACCorrectLocal A M.signer fgHold) : Prop :=
  ∀ (p : EnvPoint (Fin P.n)) b c W,
    b ≤ p.horizon → C.catchUp ≤ c → C.committeeLook = W →
    0 ≤ C.θ → C.θ ≤ 1 →
    p.CommitteeSleepyOn M.committee C.θ 0 c W 0 b → CommitteeWindow C p M.committee b

end Consensus.Goldilocks.Generic.SleepyLayer1

end
