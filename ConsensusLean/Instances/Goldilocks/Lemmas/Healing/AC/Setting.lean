module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Core
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents

public section

/-! # Goldilocks Healing: the healthy setting (healthy driven AC traces)

The healthy premises over an AC trace up to a horizon (`HealthyBaseUpTo`), and the
`restart_time` of a state of an honest node: the time of its latest restart
(`restartTime_state`). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {g : Time} {proposer : Nat → Fin sp.n}

/-! ### Restart time of a state -/

/-- **The restart time of a state**: the state of an honest node before cut `i` has `restart_time =
−∞`, or the time of a restart of the node at an earlier cut. -/
theorem restartTime_state
    {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) (i : Nat) :
    (tr.state y i).restartTime = ⊥ ∨
      ∃ k < i, tr.RestartAt y k ∧ (tr.state y i).restartTime = (tr.time k : WithBot Time) := by
  induction i with
  | zero =>
    left
    change (tr.init y).restartTime = ⊥
    obtain ⟨m, hm⟩ := voteStart_iff.1 (hini y)
    rw [hr.init y hy, hm]; rfl
  | succ i ih =>
    have keep (h : (tr.state y (i + 1)).restartTime = (tr.state y i).restartTime) :
        (tr.state y (i + 1)).restartTime = ⊥ ∨ ∃ k < i + 1, tr.RestartAt y k ∧
          (tr.state y (i + 1)).restartTime = (tr.time k : WithBot Time) := by
      rw [h]
      exact ih.imp_right fun ⟨k, hk, h⟩ => ⟨k, hk.trans (Nat.lt_succ_self i), h⟩
    by_cases hc : ∃ ℓ, tr.CallAt y i ℓ
    · obtain ⟨ℓ, hc⟩ := hc
      have he := hr.exec i ℓ hc.2 (hc.1 ▸ hy)
      rw [hc.1] at he
      by_cases hrs : ℓ.call = .restart
      · refine Or.inr ⟨i, Nat.lt_succ_self i, ⟨ℓ, hc, hrs⟩, ?_⟩
        rw [hrs] at he
        rw [state_succ_of_call hc, show tr.post i = _ from (congrArg Prod.fst he).symm]
        exact ((restart_state sp) FGP y (tr.state y i) ℓ.frame (tr.time i)
          (frameIn_of_callAt hr hy hc).1 (hr.time_nonneg i)).2.2.2.2.2.1
      · refine keep ?_
        rw [state_succ_of_call hc, show tr.post i = _ from (congrArg Prod.fst he).symm]
        exact step_restartTime y _ _ _ _ hrs
    · exact keep (by rw [tr.state_succ_of_not fun ℓ h => hc ⟨ℓ, h⟩])

end Consensus.Goldilocks.AC

end
