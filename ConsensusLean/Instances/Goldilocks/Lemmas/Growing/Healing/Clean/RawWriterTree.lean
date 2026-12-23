module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Service
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.Foundation
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A raw writer's block in a later voter's frozen tree, under growing faults

The writer is honest at its write, and its counted head is genesis or accepted by it while
honest (`Healing.Growing.raw_writer_relay_source_at`); the voter is honest at its cast. An
accepted head reaches the voter before its slot's freeze through the window service or, for an
acceptance before the window, the catch-up, each owed from the writer's acceptance alone. The
rest is the voter's own frozen domain, read on the prefix through its cast. -/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)}

/-- An ancestor of a raw writer's block, for a writer honest at its write, is available in the
frozen block tree of a later voter honest at its cast. -/
theorem raw_writer_voterBlockTree_window_before_at
    (hcommittee : 0 < sp.committeeSize)
    {ini} (hr : Consensus.Goldilocks.Growing.ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y))
    {a b κ : Time} (hsync : ServiceWindowBefore H U a b tr)
    (hcatch : ∀ x i B, x ∈ H (tr.time i) → tr.AcceptAt x i B → tr.time i < a →
      ∀ y j ℓ, y ∈ H (tr.time j) → tr.CallAt y j ℓ → a + κ ≤ tr.time j → tr.time j ≤ b →
        Anc U ℓ.frame.F B → ∃ k ≤ j, tr.AcceptAt y k B ∧ tr.time k < a + κ)
    {x y : Fin sp.n} {j i s : Nat} (hx : x ∈ H (tr.time j)) (hy : y ∈ H (tr.time i))
    {B C : Blk sp.n FGP} {CV : Set (Vote sp.n)}
    (hwriter : ResultAt tr x j s C CV ∨ FastLockAt tr x j s C CV)
    (hBC : Anc U B C) {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (hs : s + 1 ≤ e.msg.slot) (hi : tr.time i ≤ b)
    (hcatchTime : a + κ ≤ sp.ts ((e.msg.slot : Int) - 1) + 3 * sp.Δ)
    (hF : Anc U ℓ.frame.F B) : B ∈ voterBlockTree sp e.readPoint ℓ.frame e.msg.slot := by
  have hm := hr.time_mono
  have hri := hr.upTo (hr.time_nonneg i)
  have hU := hr.coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hc' : CastAt (tr.upTo (tr.time i)) y i ℓ e := upTo_castAt.mpr ⟨le_rfl, hc⟩
  obtain ⟨hΦ, hΦU⟩ := frameIn_of_callAt hri hy hc'.1
  obtain ⟨u, hu⟩ : ∃ u, e.msg.slot = u + 1 := ⟨e.msg.slot - 1, by omega⟩
  obtain ⟨hrs, hti⟩ := Compose.Growing.SleepyKernel.honest_vote_restarts hri hy hc' hu
  change sp.ts u + 4 * sp.Δ ≤ tr.time i at hti
  have hsu : sp.ts s ≤ sp.ts u := (ts_le_iff sp).2 (by omega)
  rw [show (e.msg.slot : Int) - 1 = u by omega] at hcatchTime
  obtain ⟨v, -, D, hDU, -, hBD, hsource⟩ :=
    Healing.Growing.raw_writer_relay_source_at hcommittee hr hini hx hwriter hBC
  have hFD := hF.trans hBD
  -- `D` is genesis, or accepted by the voter before its slot's freeze
  have hacc : AcceptedBefore (tr.upTo (tr.time i)) y D (sp.ts u + 3 * sp.Δ) := by
    refine hsource.imp_right fun ⟨q, hxq, hq, hqt⟩ => ?_
    have hdl : ∀ k ≤ i, tr.deadline y k (tr.time q) < sp.ts u + 3 * sp.Δ := by
      intro k hk
      have h₁ := Compose.ac_deadline_le_of_restarts (T := tr)
        (fun k' hk' hr' => hrs k' (hk'.trans hk)
          (ACTrace.upTo_restartAt.mpr ⟨hm (hk'.trans hk), hr'⟩)) (tr.time q)
      have h₂ : max (tr.time q) (sp.ts u) < sp.ts u + 2 * sp.Δ := max_lt (by linarith) (by linarith)
      change tr.deadline y k (tr.time q) ≤ max (tr.time q) (sp.ts u) + sp.Δ at h₁
      linarith
    obtain ⟨k, hk, hacc, hkt⟩ : ∃ k ≤ i, tr.AcceptAt y k D ∧ tr.time k < sp.ts u + 3 * sp.Δ := by
      by_cases ha : a ≤ tr.time q
      · obtain ⟨k, hk, hacc, hkt⟩ := hsync.relay x q D hxq hq ha y i ℓ hy hc.1
          (by linarith [hdl i le_rfl]) (by linarith [hdl i le_rfl]) hFD
        exact ⟨k, hk, hacc, hkt.trans (hdl k hk)⟩
      · obtain ⟨k, hk, hacc, hkt⟩ := hcatch x q D hxq hq (lt_of_not_ge ha) y i ℓ hy hc.1
          (by linarith) hi hFD
        exact ⟨k, hk, hacc, hkt.trans_le hcatchTime⟩
    exact ⟨k, ACTrace.upTo_acceptAt.mpr ⟨hm hk, hacc⟩, hkt⟩
  have hD := Compose.Growing.SleepyKernel.accepted_voter_tree hri hini hy hc' hu hDU hacc hFD
  rw [← hu] at hD
  exact voterBlockTree_anc hri hini hy hc' D hD B (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU
    (frame_mem_of_between sp hU hΦ hΦU hD.1 hBD hF) hBD hD.1)

end Consensus.Goldilocks.AC.Growing

end
