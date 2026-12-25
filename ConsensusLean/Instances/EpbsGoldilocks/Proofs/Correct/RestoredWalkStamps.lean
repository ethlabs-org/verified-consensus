module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReselectCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredRelayStore
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkTiming
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # Pre-freeze stamps at a restored cast

`restored_cast_origin_line_before_freeze`: at a restored cast of slot `s + 1` (caster `y`,
event `i`, entry `p`), every block of the call store below the block of the pre-stop origin
`P` has a pending stamp in the walk input before `freeze (s + 1) = ts s + 3Δ`. The origin has an
honest supporting HEAD cast by the stop (`outage_origin_supporter`) whose target block `D` is
above `P`'s block. Its caster held `D` by then, so `D`'s whole line is stamped before the freeze
(`restored_line_stamped_of_early_held`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **The pre-stop origin's line is stamped before the restored cast's freeze.** -/
theorem restored_cast_origin_line_before_freeze {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀)
    (post : PostStopService r b₁) {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {σ : Nat} {P : Node} (origin : OriginBy r b₀ σ P)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ Bx ∈ st.tree, Bx.root = P.root → ∀ B ∈ st.tree, st.Anc B Bx →
      A.targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) := by
  intro y st sp Bx hBx hBxr B hB hBBx
  have hv := clean.1
  obtain ⟨len, hy, -⟩ := honestHeadAt_iff.mp cast
  have hst : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv len hy
  -- the origin's honest supporting cast and its target block `D`
  obtain ⟨w, j, k, a, ha, ht, -, hPa⟩ := outage_origin_supporter hv hout pre origin
  obtain ⟨hj, hw, -⟩ := honestHeadAt_iff.mp ha
  have hem := emittedAt_of_honestHeadAt hv ha
  obtain ⟨D, hD, hDr, -⟩ := emitted_target_slot_le hv hem
  have hkey : r.2.key a.signer = w := by
    obtain ⟨q, hq, hqa, -⟩ := tally_of_honestHeadAt hv ha
    exact emitted_signer_key hv hq hqa
  rw [hkey] at hD
  have hDh : D ∈ HonestBlocks r := honestBlocks_of_cut hv ⟨hj, hw⟩ hD
  have hFst : st.F ∈ st.tree :=
    (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y i p)).1
  have hFD := honest_anc_of_runExtends hv clean.2 (floor.trans hPa) (hst hFst) rfl hDh hDr
  have hBxD := honest_anc_of_runExtends hv clean.2 hPa (hst hBx) hBxr hDh hDr
  -- `D` is held by the stop, so its line is stamped before the freeze, and `B` is on it
  have hkt : r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
    ht.trans (hout.1.2.2.1.trans (restore.trans (by linarith [r.1.ΔAC_pos])))
  have hDst := relay_into_store clean post hq hqv cast slot restore hj hw hD hkt hFD
  exact restored_line_stamped_of_early_held clean post hq hqv cast slot restore hj hw hD hkt hFD
    hKeep B hB (hBBx.trans (reachable_anc_of_honest_anc (honestBlocks_root_inj clean)
      (reachable_fgBeforeCall (r := r) y i p) hst hBxD hDst))

end Consensus.EpbsGoldilocks.Correct

end
