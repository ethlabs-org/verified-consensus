module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.PreAdvance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.CallLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Ancestry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Local report facts before compromise

Candidate compatibility is retained only through the reporter's own call. Warm joinedness
uses honesty at the vote deadline and antitonicity at each earlier restart.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- No restart in `(t, b]` of a node honest at its restart: `NoRestartAfter` for the restarts up
to `b`. -/
def NoRestartUpTo (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (t b : Time) : Prop :=
  ∀ y k, y ∈ H (tr.time k) → tr.RestartAt y k → tr.time k ≤ b → tr.time k ≤ t

/-- The bounded no-restart premise, without exposing the definition's body. -/
theorem noRestartUpTo_iff {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {t b : Time} :
    NoRestartUpTo tr H t b ↔
      ∀ y k, y ∈ H (tr.time k) → tr.RestartAt y k → tr.time k ≤ b → tr.time k ≤ t :=
  Iff.rfl

/-- `joined_voteTime_of_warm_frame_at` with restarts bounded only up to `b`, for a vote deadline
`t_u + Δ ≤ b`. -/
theorem joined_voteTime_of_warm_frame_upTo_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {g b : Time} {s₀ u : Nat} (hnr : NoRestartUpTo tr H (gbar g) b)
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hs : s₀ + 1 ≤ u) (hb : sp.ts u + sp.Δ ≤ b)
    {y : Fin sp.n} (hy : y ∈ H (sp.ts u + sp.Δ)) :
    AC.JoinedAt tr.projAC y (sp.ts u + sp.Δ) := by
  have hΔ := sp.toParams.hΔ
  have hslot : sp.slot (sp.ts u + sp.Δ) = u := by
    apply AC.slot_of_mem sp u
    all_goals simp only [ACParams.ts]; push_cast; linarith
  intro i hi hit
  change tr.time i ≤ sp.ts ((sp.slot (sp.ts u + sp.Δ) : Int) - 1)
  rw [hslot]
  have hiy : y ∈ H (tr.time i) := hrun.toLocalRun.antitone hit hy
  have hrestart := noRestartUpTo_iff.mp hnr y i hiy (Compose.projAC_restartAt.mp hi)
    (hit.trans hb)
  have ht := (AC.ts_le_iff sp).2 (show (s₀ : Int) ≤ (u : Int) - 1 by omega)
  exact hrestart.trans (by linarith)

/-- A warm node is joined at the vote deadline, even if it is compromised afterwards. -/
theorem joined_voteTime_of_warm_frame_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {g : Time} {s₀ u : Nat} (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hs : s₀ + 1 ≤ u)
    {y : Fin sp.n} (hy : y ∈ H (sp.ts u + sp.Δ)) :
    AC.JoinedAt tr.projAC y (sp.ts u + sp.Δ) := by
  exact joined_voteTime_of_warm_frame_upTo_at hrun
    (noRestartUpTo_iff.mpr fun y k hy hk _ => hnr y k hy hk) hm hs le_rfl hy

/-- Candidates at one honest call are compatible in the historical block universe. -/
theorem toFG_candidates_compatible_at_call_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y i ell) {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i)) :
    ∀ C ∈ AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) C P := by
  have hm := hrun.time_mono
  have hd := hrun.time_nonneg i
  have hs := Trace.upTo_state tr.projAC y (d := tr.time i) (i := i) fun k hk => hm hk.le
  have hc' : (tr.upTo (tr.time i)).projAC.CallAt y i ell := by
    rw [RunTrace.upTo_projAC]
    exact (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have h := Healing.toFG_candidates_compatible_at_call (hrun.upTo hd) (hnc.upTo _) hy hc' (P := P)
  simp only [RunTrace.upTo_projAC, hs, Trace.upTo_time] at h
  have hsub := RunTrace.honestBlocks_upTo_subset (H := H) hm hd
  exact fun C hC => (h hP C hC).imp (Anc.mono hsub) (Anc.mono hsub)

/-- An actual report above a slot-`u` block cannot precede slot `u`: the report is a block of
the reporter's frame, whose blocks are of slots at most the call's. Only the reporter's honesty
at the report cut is used. -/
theorem toFG_time_ge_of_ancestor_slot_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i u : Nat}
    (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {P R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : AC.ToFGAt tr.projAC y i ell R) (hPs : P.slot = u)
    (hPR : Anc (tr.HonestBlocksAt H) P R) :
    sp.ts u ≤ tr.time i := by
  have hRs := Compose.Growing.frame_slot_le_at hrun hnc hy hR.1 R (AC.toFG_mem_frame hR.2.2)
  have hPRs := (Anc.slot_le (Compose.Growing.honestBlocksAt_coherent hrun hnc) hPR).1
  exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).2 (by omega)

end Consensus.Goldilocks.Healing.Growing

end
