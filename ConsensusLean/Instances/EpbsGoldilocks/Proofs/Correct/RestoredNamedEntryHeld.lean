module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredEarlyTimingLow
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkReady
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredFirstLate
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The early restored cast's frozen line, by the height of the origin's block

The `timing` input of `restored_cast_walk_domain_ready_of` for an early restored cast (`EarlyCast`),
when `P`'s block `Bx` is not viable in the call store `st`: some viable `W ⪰ Bx` of `st` (above `P`
when `P` is not PENDING) has its line stamped before the freeze `ts s + 3Δ` or below a current-slot
block. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **The early restored cast's `timing` input.** The store has an honestly named viable entry above
`Bx` at the height below the top, so `Bx` is at least two heights below the top, and `st` has a
viable current-slot block `W`. If an honest row names a block below `W` that is higher than `Bx`,
then `W` serves: it is above `Bx` and `P`, and its line is below itself. This is so when
`h(W) ≥ h(Bx) + 2`, and when the justification is at the height below the top, since `W` is then
above it. Otherwise `h(Bx) = hmax − 2`, every entry at the height below the top is viable, and one
above `Bx` is current-slot or held early (`EarlyCast.held_entry`), hence stamped before the
freeze. -/
theorem restored_early_timing
    {r : (epbsSystem ep V).Run} (clean : CleanRun r) (hfail : FaultyShort r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat} {q : Tally (Fintype.card V)} {P : Node}
    {Bx : Beacon (Fintype.card V)}
    (E : EarlyCast r b₁ v i p s q P Bx (fgBeforeCall r (r.2.key v.signer) i p))
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let st := fgBeforeCall r (r.2.key v.signer) i p
    let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
    ∃ W ∈ st.tree, st.Anc st.F W ∧ st.IsViable W ∧ st.Anc Bx W ∧
      (P.status ≠ .pending → RunExtends r P ⟨W.root, .pending⟩) ∧
      ∀ B ∈ st.tree, st.Anc B W →
        A.targetStamp ⟨B.root, .pending⟩ <
          Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C := by
  intro st sp
  have hv := clean.1
  have hr : st.Reachable _ := E.reachable
  have hHon : st.tree ⊆ HonestBlocks r := E.honest hv
  have hG : st.CertRows (HonestRow r i) := E.certRows clean hfail
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1
  have hFBx : st.Anc st.F Bx := E.finalized_anc clean
  have hslot : sp.slot q.time = s + 1 := E.time_slot hv
  have hBx : Bx ∈ st.tree := E.mem
  have hBxv : ¬ st.IsViable Bx := E.notViable
  -- the honestly named entry above `Bx`, strictly higher than `Bx`
  obtain ⟨N, hN, hBxN, hNv, hNh, hNT, -, -, a, -, ha, haT⟩ :=
    (viable_or_named_above hr hG hBx fun _ _ a _ ha _ N hN hNr => by
      rcases E.rows a ha with h | h
      · exact Or.inr (store_anc_of_runExtends clean hr hHon (hHon hBx) E.root hN hNr h)
      · exact Or.inl (store_anc_of_runExtends clean hr hHon (hHon hN) hNr hBx E.root h)
      ).resolve_left hBxv
  have hlt : (st.σ Bx.root).h < (st.σ N.root).h := by
    refine (Healing.h_le_of_store_anc hr hBxN).lt_of_ne fun heq => ?_
    obtain ⟨⟨Z, hZ, hZr, hZB, -⟩, -⟩ := Goldilocks.Store.entry_state_of_source _ _ _ st hr Bx hBx
    obtain rfl : Z = N := hcoh.1 hZ hN
      (hZr.trans ((Healing.Th_eq_of_anc hr hBxN heq.symm).symm.trans hNT))
    exact hBxv (Goldilocks.Anc.antisymm hcoh hZB hBxN ▸ hNv)
  obtain ⟨W, hW, hFW, hWv, hWs⟩ := E.viable_current_slot clean hfail
    (show (st.σ Bx.root).h + 2 ≤ st.hmax by omega)
  change st.IsViable W at hWv
  by_cases hM : ∃ M ∈ st.tree, st.Anc M W ∧ (st.σ Bx.root).h < (st.σ M.root).h ∧
      ∃ a, HonestRow r i a ∧ a.T = M.root
  · obtain ⟨M, hM, hMW, hlt, a, ha, haT⟩ := hM
    obtain ⟨hBxM, hPM⟩ := E.named_above clean hM hlt ha haT
    exact ⟨W, hW, hFW, hWv, hBxM.trans hMW, fun _ => hPM.trans (runExtends_pending_of_anc
      (honestChildBinds hv clean.2) (hHon hM) (Goldilocks.Anc.mono hHon hMW) .pending),
      fun _ _ hBW => Or.inr ⟨W, hW, hFW, hWs.trans hslot.symm, hBW⟩⟩
  have hlow : (st.σ W.root).h < (st.σ Bx.root).h + 2 := by
    by_contra! h
    obtain ⟨M, hM₁, hMW, hMh, row⟩ := named_entry_of_lt hr hG hW
      (h := (st.σ Bx.root).h + 1) (by omega) (by omega)
    exact hM ⟨M, hM₁, hMW, by omega, row⟩
  have hBxh : (st.σ Bx.root).h + 2 = st.hmax := by rcases hWv with h | ⟨h, -⟩ <;> omega
  have hj : st.hj + 1 < st.hmax := by
    by_contra hj
    have hjm := ProtocolBlocks.hj_lt_hmax_of_reachable hr
    have hJW : st.Anc st.J W := by rcases hWv with h | ⟨-, h | h⟩ <;> first | exact h | omega
    obtain ⟨-, -, a, -, ha, -, haT⟩ := J_honest_att hr hG (H := 0) (by omega)
    have hJh := (ProtocolBlocks.J_self_entry hr).resolve_left fun h => by omega
    exact hM ⟨st.J, (Goldilocks.Store.cache_invariants _ _ _ _ hr).2.1, hJW, by omega, a, ha, haT⟩
  obtain ⟨Z, hZ, hBxZ, hZh, hPZ, hcase⟩ := E.held_entry clean hfail hout pre post hBxh hN hNh ha haT
  have hFZ : st.Anc st.F Z := hFBx.trans hBxZ
  refine ⟨Z, hZ, hFZ, Or.inr ⟨hZh, Or.inl hj⟩, hBxZ, fun _ => hPZ, fun B hB hBZ => ?_⟩
  rcases hcase with hcur | hearly
  · exact Or.inr ⟨Z, hZ, hFZ, hcur.trans hslot.symm, hBZ⟩
  · obtain ⟨x, k, hk, hZk, hkt⟩ := earlyHeld_iff.mp hearly
    exact Or.inl (restored_line_stamped_of_early_held clean post E.tally E.emitted E.cast E.slot
      E.restore hk.1 hk.2 hZk hkt (Goldilocks.Anc.mono hHon hFZ) hKeep B hB hBZ)

end Consensus.EpbsGoldilocks.Correct

end
