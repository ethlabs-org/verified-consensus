module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Order
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Core
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.HeadLock

public section

/-! # Goldilocks: what an honest vote's call shows

The state before an honest call is reachable (`pre_reachable`); an honest vote's head extends the
voter's finalized root `F`, and the vote is cast by `Δ` into its slot (`cast_head_fcRoot`); in a
run, the frame of an honest AC cut is `fg_to_ac` of the node's state (`frame_of_projAC`). -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams goldilocksAC Payload)

/-! ### Honest votes on an AC trace of the AC -/

section AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {tr : AC.GTrace sp FGP}

-- Test files pass the unused start premise `hini` by position.
set_option linter.unusedVariables false in
/-- **An honest vote's head extends `F`** (requirement 1, A0.6), and the vote is cast no
later than `Δ` after the start of its slot. -/
theorem cast_head_fcRoot {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : AC.Em sp FGP}
    (hc : AC.CastAt tr y i ℓ e) :
    (∃ Hd ∈ ℓ.frame.tree, Hd.root = e.msg.head ∧ ℓ.frame.Anc ℓ.frame.F Hd) ∧
      tr.time i ≤ sp.ts e.msg.slot + sp.Δ := by
  have hΦ := (AC.frameIn_of_callAt hr hy hc.1).1
  exact ⟨AC.castAt_head_anc hr hy hc (Or.inr rfl) (fun _ hL => AC.compatible_F hΦ hL.1) .refl,
    (AC.castAt_spec hr hy hc).2.1 ▸ AC.vote_time_le hr hy ⟨ℓ, hc⟩⟩

end AC

/-! ### Honest votes in a run -/

variable {sp : ACParams} {tr : GoldilocksTrace sp}
  {H : Set (Fin sp.n)} {proposer : Nat → Fin sp.n}

end Consensus.Goldilocks.Compose

end
