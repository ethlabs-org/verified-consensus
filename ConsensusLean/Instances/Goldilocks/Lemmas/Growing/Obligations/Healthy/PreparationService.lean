module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunCommittee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Transport
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Forwarding
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Transport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Sleepy
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.QuerySlot
import ConsensusLean.Lemmas.Model.Constant
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SentForward
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkFacts
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPointLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.HeadLock
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AgreeSetting
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Inclusion
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMapFields

public section

/-! # The fault bound of a healthy query

A healthy fault bound of at most a third, charged at `b`, bounds the faulty validators at every
earlier time too. -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation Blocks Shape

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V]

/-- A healthy fault bound at fraction `β ≤ 1/3`, charged at `b`, bounds every earlier cut. -/
theorem healthy_preparation_faults_at (run : (Sys (goldilocks S) V).Run)
    (hn : 1 ≤ Fintype.card V) {β : ℚ} {g b : Time} (hβ : β ≤ 1 / 3) (hb : b ≤ run.2.horizon)
    (hH : ((Sys (goldilocks S) V).pt run).HealthyOn β g b) :
    ∀ t, 0 ≤ t → t ≤ b →
      3 * (honestKeysAt S run.2 t)ᶜ.ncard ≤ (S.params (Model.pubOf run.1) hn).n - 1 := by
  intro t _ ht
  have hpop := hH.1
  change ((run.2.faultyAt b).card : ℚ) < β * Fintype.card V at hpop
  have heq : (honestKeysAt S run.2 t)ᶜ = run.2.key ⁻¹' (↑(run.2.faultyAt t) : Set V) := by
    ext y
    simp [mem_honestKeysAt_iff S run.2, min_eq_left (ht.trans hb)]
  rw [heq, Set.ncard_preimage_of_injective_subset_range run.2.key.injective
    (by simp [run.2.key.surjective.range_eq]), Set.ncard_coe_finset]
  have hcard := Finset.card_le_card (run.2.faultyAt_mono ht)
  have hV : (0 : ℚ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hnat : 3 * (run.2.faultyAt b).card < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * (run.2.faultyAt b).card < Fintype.card V by
      linarith [mul_le_mul_of_nonneg_right hβ hV])
  change 3 * (run.2.faultyAt t).card ≤ Fintype.card V - 1
  omega

end Consensus.Goldilocks.Obligations.Growing

end
