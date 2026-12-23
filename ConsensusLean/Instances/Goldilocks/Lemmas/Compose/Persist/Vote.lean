module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Persist
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Nodes
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore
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

/-- The state before an honest call is reachable, with a frame and time from which the call is
lawful. -/
theorem pre_reachable {ini} (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hcall : tr.CallAt y i ℓ) :
    ∃ Φp tp, (goldilocksAC sp FGP).ReachableAtFrom (ini y) y U (tr.state y i) Φp tp ∧
      tp ≤ tr.time i ∧
      (goldilocksAC sp FGP).CallOK U Φp (tr.time i) ℓ.call ℓ.frame := by
  rcases hr.frameLaw y hy i ℓ hcall with ⟨hn, Φ₀, hi, hf, hok⟩ | ⟨j, ℓ', hj, hc', hnb, hok⟩
  · refine ⟨Φ₀, 0, ?_, hr.time_nonneg i, hok⟩
    rw [tr.state_of_noCall hn, hr.init y hy]
    exact .init Φ₀ hi hf
  · refine ⟨ℓ'.frame, tr.time j, ?_, hr.time_mono hj.le, hok⟩
    rw [tr.state_of_lastCall hc' hj hnb]
    exact localRun_reachable hr y hy j ℓ' hc'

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

/-- The frame of an honest AC cut of a run is `fg_to_ac(Σ)` of the node's state. -/
theorem frame_of_projAC {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini} (hrun : GoldilocksRun proposer dg H tr ini) {y : Fin sp.n} (hy : y ∈ H) {k : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y k ℓ) :
    ℓ.frame = Node.frame (tr.state y k) :=
  (hrun.cutLaw y hy k _ (projAC_callAt.mp hc)).1

end Consensus.Goldilocks.Compose

end
