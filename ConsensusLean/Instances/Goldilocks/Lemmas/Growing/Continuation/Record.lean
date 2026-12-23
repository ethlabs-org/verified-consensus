module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Seed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Accountable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.RecordGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.RecordWriters
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Read
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The record cover past the hand-over

The hand-over seed covers the record of every reader honest at a read point up to `T`: it is the
reader's finalized block, or below a result or optimistic selection of label `≥ r + k − 1` by a
node honest at its cut, written before the read. Past `T` the record's block `R` is genesis, which
is `Σ.F` when the frame holds it, or was last written by the reader itself at a cut `q`, as its own
result or selection (`last_record_writer_at`):

* if `q` is before the read point at `T`, the record there is still `R`
  (`record_lookup_of_later_at`), so the cover up to `T` applies. A block below an origin stays below
  it. A block equal to the old finalized block is still in the frame, hence above the new finalized
  block, which is above the old one; so it is the new finalized block;
* otherwise the write is at a time `≥ T ≥ t_σ + 8Δ`. A result of label `s` is written at
  `t_s + 6Δ`, and an optimistic selection of label `s` in slot `s`, so `s ≥ σ`, and
  `σ ≥ r + k − 1` by the seed's timing.

* `Compose.Growing.seeded_record_cover_at`: the record cover from `t₁` through `b`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}

variable {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g ΔF : Time}

/-- **The record cover from `t₁` through `b`**. From the cover up to `T`, the record of a reader
honest at a read point `t ∈ [t₁, b]` is its `Σ.F` or below an origin of label `≥ r + k − 1`
written before the read. Past `T` the reader's last record write is before the read point at `T`,
where the seed's own cover applies to the kept record, or it is the reader's own result or
selection after `T`, of label `≥ σ`. The service and the drain are not read. -/
theorem seeded_record_cover_at (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {T : Time} {r σ : Nat} (hseed : HandoverSeed tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK))
      {t₁ b : Time}
    (_hTb : T ≤ b) (_hsvc : Healing.Growing.ACResetService tr H g ΔF)
    (_hdt : sp.ts (r + sp.k : Nat) ≤ t₁)
    (hcov : ∀ y n t, t₁ ≤ t → t ≤ T → y ∈ H t → Regimes.ReadPoint tr n t →
      HealedRecordCoverAt tr H (r + sp.k - 1) y n t
        ((AC.lookup (Node.frame (tr.state y n)) (tr.state y n).ac.latestConfirmed).getD
          (tr.state y n).fg.F)) :
    ∀ y n t, t₁ ≤ t → t ≤ b → y ∈ H t → Regimes.ReadPoint tr n t →
      HealedRecordCoverAt tr H (r + sp.k - 1) y n t
        ((AC.lookup (Node.frame (tr.state y n)) (tr.state y n).ac.latestConfirmed).getD
          (tr.state y n).fg.F) := by
  intro y n t ht₁ _ hy hrp
  rcases le_or_gt t T with htT | hTt
  · exact hcov y n t ht₁ htT hy hrp
  obtain ⟨tc, htcT, hcovT⟩ := hseed.covered
  obtain ⟨hσT, hrσ, -⟩ := hseed.timing
  have hΔ := sp.toParams.hΔ
  have hU := honestBlocksAt_coherent hrun hnc
  have ht0 : 0 ≤ t := by linarith [ts_natCast_nonneg (sp := sp) σ]
  have hheld := tree_held_at ht0 hy hrp.1
  rw [healedRecordCoverAt_iff]
  cases hl : AC.lookup (Node.frame (tr.state y n)) (tr.state y n).ac.latestConfirmed with
  | none => exact Or.inl rfl
  | some R =>
  rw [Option.getD_some]
  have hRm := (AC.lookup_eq_some hl).1
  -- a block of the frame below `Σ.F` is `Σ.F`
  have hF (h : Anc (tr.HonestBlocksAt H) R (tr.state y n).fg.F) : R = (tr.state y n).fg.F :=
    Anc.antisymm hU h (hRm.2.mono fun _ hX => hheld hX)
  by_cases hgen : R.root = sp.genesisRoot
  · refine Or.inl (hF ?_)
    rw [honestAt_eq_genesis hrun hU (hheld hRm.1) hgen]
    exact (honestAt_genesis_anc hrun
      (hheld (frameOK_at hrun ht0 hy hrp.1).rooted.1.1)).2
  obtain ⟨q, hqn, _, -, -, hrest, hw⟩ :=
    Obligations.Growing.last_record_writer_at hrun hnc ht0 hrp.1 hy hl hgen
  -- the read point at `T`: the first cut at a time `≥ T`
  classical
  have hex : ∃ k, T ≤ tr.time k := ⟨n, hTt.le.trans hrp.2⟩
  have hn := Nat.find_min' hex (hTt.le.trans hrp.2)
  rcases lt_or_ge q (Nat.find hex) with hq | hq
  · have h := hcovT y _ T htcT le_rfl (hrun.antitone hTt.le hy)
      ⟨fun k hk => (not_le.1 (Nat.find_min hex hk)).le, Nat.find_spec hex⟩
    rw [Obligations.Growing.record_lookup_of_later_at hrun hnc ht0 hrp.1 hy hn
      ((hrest n hqn le_rfl).trans (hrest _ hq hn).symm) hl, Option.getD_some,
      healedRecordCoverAt_iff] at h
    rcases h with h | ⟨x, k, s, C, CV, hx, hk, hkT, h⟩
    · exact Or.inl (hF (h ▸ F_mono_at hrun ht0 hy hrp.1 hn))
    · exact Or.inr ⟨x, k, s, C, CV, hx, hk.trans_le hn, hkT.trans hTt.le, h⟩
  · have hTq : T ≤ tr.time q := (Nat.find_spec hex).trans (hrun.time_mono hq)
    have hqt := hrp.1 q hqn
    have hyq := hrun.antitone hqt hy
    rcases hw with ⟨s, CV, hres⟩ | ⟨⟨CV, hop⟩, -⟩
    · obtain ⟨_, ⟨-, -, hts, -⟩, -⟩ := id hres
      have hts : tr.time q = sp.ts s + 6 * sp.Δ := hts
      have := (AC.ts_le_iff sp).1 (show sp.ts σ ≤ sp.ts s by linarith)
      exact Or.inr ⟨y, q, s, R, CV, hyq, hqn, hqt, by omega, Or.inl hres, .refl⟩
    · have := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg q) σ).1 (by linarith)
      exact Or.inr ⟨y, q, _, R, CV, hyq, hqn, hqt, by omega, Or.inr hop, .refl⟩

end Consensus.Goldilocks.Compose.Growing

end
