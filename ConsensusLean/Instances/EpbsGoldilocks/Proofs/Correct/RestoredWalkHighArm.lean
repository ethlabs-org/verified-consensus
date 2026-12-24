module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The early-cast `timing` witness when the protected block is far below the top

The `timing` input of `restored_cast_walk_domain_ready_of` asks, when `P`'s block `Bx` is not
viable in the call store, for a viable block `W ⪰ Bx` whose line is stamped before the freeze or
below a current-slot block, with `P` below `⟨W, PENDING⟩` when `P` is not PENDING. When `Bx` is
at least three heights below the store's top, a viable current-slot block `W ⪰ Bx` serves: its
whole line is below `W` itself, and `P`'s binding comes from the honestly named entry of the
height below `W`'s, which lies strictly above `Bx` and is comparable with `P` through the honest
rows (`timing_of_current_slot_head`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical FGProjection.RunCuts in
/-- **A viable current-slot block above a deep protected block is a `timing` witness.** At an
honest call `(y, i, p)` whose honest rows are all comparable with `X`, let `Bx` (rooted at `X`)
be at least three heights below the store's top and `W ⪰ Bx` a viable store block of the
current slot. Then `W` satisfies the `timing` existential: its line is below a current-slot
block (itself), and `X` is below `⟨W, PENDING⟩` in the run through the honestly named entry at
height `h(W) − 1`, strictly above `Bx`. -/
theorem timing_of_current_slot_head (clean : CleanRun r) (hfail : FaultyShort r)
    {y : V} {i p : Nat} (hi : HonestCut r y (i + 1)) {X : Node}
    {Bx : Beacon (Fintype.card V)} (hBx : Bx ∈ (fgBeforeCall r y i p).tree)
    (hBxr : Bx.root = X.root) (hFBx : (fgBeforeCall r y i p).Anc (fgBeforeCall r y i p).F Bx)
    (rows : ∀ row, HonestRow r i row → CompatibleNodes r X ⟨row.T, .pending⟩)
    (hdeep : ((fgBeforeCall r y i p).σ Bx.root).h + 3 ≤ (fgBeforeCall r y i p).hmax)
    {A : State (Fintype.card V)} {t : Time} {W : Beacon (Fintype.card V)}
    (hW : W ∈ (fgBeforeCall r y i p).tree) (hWv : (fgBeforeCall r y i p).IsViable W)
    (hBxW : (fgBeforeCall r y i p).Anc Bx W)
    (hWs : W.slot = (Family.params (Reads.atCut r y i)).slot t) :
    ∃ W ∈ (fgBeforeCall r y i p).tree, (fgBeforeCall r y i p).Anc (fgBeforeCall r y i p).F W ∧
      (fgBeforeCall r y i p).IsViable W ∧ (fgBeforeCall r y i p).Anc Bx W ∧
      (X.status ≠ .pending → RunExtends r X ⟨W.root, .pending⟩) ∧
      ∀ B ∈ (fgBeforeCall r y i p).tree, (fgBeforeCall r y i p).Anc B W →
        A.targetStamp ⟨B.root, .pending⟩ < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze
          (Family.params (Reads.atCut r y i)) ((Family.params (Reads.atCut r y i)).slot t)) ∨
        ∃ C ∈ (fgBeforeCall r y i p).tree,
          (fgBeforeCall r y i p).Anc (fgBeforeCall r y i p).F C ∧
          C.slot = (Family.params (Reads.atCut r y i)).slot t ∧
          (fgBeforeCall r y i p).Anc B C := by
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hHon : (fgBeforeCall r y i p).tree ⊆ HonestBlocks r :=
    fgBeforeCall_honestBlocks clean.1 hi.1 hi.2
  have hG := certRows_beforeCall clean hfail hi p
  generalize fgBeforeCall r y i p = st at *
  have hFW := hFBx.trans hBxW
  refine ⟨W, hW, hFW, hWv, hBxW, fun _ => ?_, fun B _ hBW => Or.inr ⟨W, hW, hFW, hWs, hBW⟩⟩
  -- the honestly named entry of the height below `W`'s, strictly above `Bx`
  have hBxle := Healing.h_le_of_store_anc hr hBxW
  have hWh : st.hmax ≤ (st.σ W.root).h + 1 := by
    rcases hWv with h | ⟨h, -⟩ <;> omega
  obtain ⟨Z, -, hZW, hZh, -, -, a', -, haH', -, haT'⟩ :=
    entry_att_of_lt hr hG hW ((st.σ W.root).h - 1) (by omega)
      (show (st.σ W.root).h - 1 < (st.σ W.root).h by omega)
  obtain ⟨E', hE', hE'W, hE'h, hE'T⟩ := Goldilocks.Store.entry_at_height _ _ hr hW
    (h := (st.σ W.root).h - 1) (by omega) (show (st.σ W.root).h - 1 ≤ (st.σ W.root).h by omega)
  have hZT : (st.σ Z.root).Th = E'.root := by
    rcases Anc.total (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1 hZW hE'W with h | h
    · exact (Healing.Th_eq_of_anc hr h (by omega)).symm.trans hE'T
    · exact (Healing.Th_eq_of_anc hr h (by omega)).trans hE'T
  have hcmp := rows a' haH'
  rw [haT', hZT] at hcmp
  -- `⟨E', PENDING⟩` is not below `X`: `E'` is higher than `Bx`
  have hXE : RunExtends r X ⟨E'.root, .pending⟩ := by
    refine hcmp.resolve_right fun h => ?_
    have hinj := honestBlocks_root_inj clean
    obtain ⟨D, hD, hDr, hED⟩ := anc_of_runExtends clean.1 clean.2 (hHon hE') rfl h
    obtain rfl : D = Bx := hinj hD (hHon hBx) (hDr.trans hBxr.symm)
    have := Healing.h_le_of_store_anc hr (reachable_anc_of_honest_anc hinj hr hHon hED hBx)
    omega
  exact hXE.trans (runExtends_pending_of_anc
    (honestChildBinds_iff.mpr (honestChildBinds_of_run clean.1 clean.2))
    (hHon hE') (Goldilocks.Anc.mono hHon hE'W) .pending)

end Consensus.EpbsGoldilocks.Correct

end
