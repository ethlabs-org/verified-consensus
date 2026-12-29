module
public import Mathlib.Order.Lattice.Nat
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Run
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Trace
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Goldilocks

@[expose] public section

/-! # Goldilocks milestone Healing: the run-level healing statements (statements)

Transcribed from `specs/goldilocks/tex/goldilocks-claims.tex` §"Healing: top-level
statements" (HR.1, `HighOrigin` and `T_heal`) and §"Healing: phase service" (the
HS shared premises, the settled predicate and the constants `D`, `C`, `A`), over the Goldilocks run
(`Spec/Run`, `GoldilocksRun`). The run bundle, H.3 including its bridge vocabulary, HR.1–HR.4,
H.4 and the phase-service statements HS.0–HS.5 are
retired as milestone statements; the statements here are the types of the lemmas the recovery
proofs read.

**Vocabulary.**

* `cutZ` is `c_z = t_{slot(ḡ)+3}`; `HZ` is `H_z`, the greatest `Σ.h_max` of the honest nodes
  after all events at `c_z` (`FirstCutAfter`: the state before the first cut after `c_z`).
* `CatchRun` is `Catch(κ)`, `PropPlus` is `Prop⁺(G_p)` (an honest joined proposal at a slot start
  in every window `[τ, τ + G_p]` from `ḡ`, whose slot-`(s−1)` support references are held by every
  honest node before the vote deadline `t_s + Δ`: the ready-proposer premise), `NoRestartAfter`
  is "no honest restart after `t`"; `HSShared` bundles the HS shared premises (with the
  parameter bound `δ_t ≥ ⌈(6Δ + Δ_F)/(4Δ)⌉`); `D_HS`, `C_HS`, `A_HS` are the HS constants.
* `SettledAt` retains the timing, joinedness and acceptance catch-up conditions of the HS settled
  predicate. The effective phase and its evidence are no longer modelled here.

"The state at `t`" is the state before the first cut at a time `≥ t` (`FirstCutFrom`); "after
all events at `t`" is the state before the first cut at a time `> t` (`FirstCutAfter`).

Statements only: no proofs here. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar declaredSupportVotes)

section Vocabulary

variable {P : Params} {A : NodeAC P} (tr : RunTrace A) (H : Set (Fin P.n))

/-- **`Catch(κ)` over a run** (accepted-old-block catch-up): every block an honest node accepts
at a time `< ḡ` is accepted before `ḡ + κ` by every honest `y` whose `Σ.F` at `ḡ + κ` it extends
(its needed ancestry with it: the FG accepts a block only on a held parent). -/
def CatchRun (g κ : Time) : Prop :=
  ∀ x ∈ H, ∀ i B, tr.AcceptAt x i B → tr.time i < gbar g →
    ∀ y ∈ H, ∀ j, tr.FirstCutFrom j (gbar g + κ) →
      Anc (tr.HonestBlocks H) (tr.state y j).fg.F B → ∃ k < j, tr.AcceptAt y k B

/-- No honest restart after `t`. -/
def NoRestartAfter (t : Time) : Prop := ∀ y ∈ H, ∀ k, tr.RestartAt y k → tr.time k ≤ t

end Vocabulary

section Constants

variable (sp : ACParams)

/-- The HS constant `D = (8k + 48)Δ + 2G`. -/
def D_HS (G : Time) : Time := (8 * (sp.k : Time) + 48) * sp.Δ + 2 * G

/-- The HS constant `C = D + 4Δδ_t + Δ_F + G + Δ`. -/
def C_HS (ΔF G : Time) : Time := D_HS sp G + 4 * sp.Δ * (sp.toParams.δt : Time) + ΔF + G + sp.Δ

end Constants

section Top

variable {sp : ACParams}
  (tr : GoldilocksTrace sp) (H : Set (Fin sp.n))

/-- `P` is the honest proposal of slot `p` (its proposer is honest) over the AC projection. -/
def HonestProposalRun (proposer : Nat → Fin sp.n)
    (p : Nat) (P : AC.Blk sp.n (List (FG.Att sp.n))) : Prop :=
  proposer p ∈ H ∧ AC.HonestProposal tr.projAC (proposer p) p P

end Top

/-- `T_heal = ḡ + 24Δ + 12C_HS + T_b + 2Θ + 8Δ` (claims H.4), that is
`ḡ + (104k + 628 + 48δ_t)Δ + 12Δ_F + 36G_p + T_b` with the optimistic confirmation on and
`ḡ + (104k + 616 + 48δ_t)Δ + 12Δ_F + 36G_p + T_b` with it off. -/
def T_heal (sp : ACParams) (g ΔF Gp Tb : Time) : Time :=
  gbar g + 24 * sp.Δ + 12 * C_HS sp ΔF Gp + Tb + 2 * AC.Θ sp + 8 * sp.Δ

end Consensus.Goldilocks.Healing

end
