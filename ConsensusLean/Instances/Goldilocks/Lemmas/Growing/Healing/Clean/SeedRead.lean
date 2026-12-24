module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SeedCall
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Supplier
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.ServedBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Frames
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.UpdateCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut

public section

/-! # A reset seed held at a bounded honest read

An actual earlier update receives the seed. Only that reader's finite local execution is used
to carry its tree forward to the read; the next event need not fall inside the horizon.
-/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- A reset seed is held at a later honest read whenever it extends the finalized tip: the read is
at or after the update of a slot `u` after the drain, and that update's cut is before the read
cut. -/
theorem reset_seed_held_at_read_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {n u : Nat} {t : Time}
    (hrp : Regimes.ReadPoint tr n t) (htb : t ≤ b) (hy : y ∈ H t)
    (hdrain : drainTime sp a ≤ sp.ts u) (hgst : AC.gbar g + 4 * sp.Δ ≤ sp.ts u)
    (htime : sp.ts u + 6 * sp.Δ ≤ t) (hcut : sp.ts u + 6 * sp.Δ < tr.time n) :
    ∃ v r l S, HighOrigin tr H g v r l S ∧ tr.time r ≤ b ∧ l < u ∧
      tr.time r < sp.ts u ∧
      (Anc (tr.HonestBlocksAt H) (tr.state y n).fg.F S → S ∈ (tr.state y n).fg.tree) := by
  have hΔ := sp.toParams.hΔ
  have hm := hp.run.time_mono
  have hu0 := Compose.Growing.ts_natCast_nonneg (sp := sp) u
  have ht : 0 ≤ t := by linarith
  have ha0 : 0 ≤ a := by
    linarith [hp.cutZ_lt_reset_at, ProtocolBlocks.lt_cutZ sp g, AC.gbar_nonneg g]
  have hau : a + sp.Δ ≤ sp.ts u := by
    have ha' : a < sp.ts ((sp.slot a : Int) + 1) := not_le.1 fun h => by
      have := (AC.ts_le_iff_le_slot sp ha0 _).mp h
      omega
    rw [Healing.drainTime_eq] at hdrain
    have := (AC.ts_le_iff sp).mpr
      (show (sp.slot a : Int) + 1 + 1 ≤ (sp.slot a + 2 * sp.k + 5 : Nat) by omega)
    simp only [ACParams.ts] at this ha' hdrain ⊢
    linarith
  obtain ⟨v, r, l, S, hS, hra, hrb, hheld⟩ := hp.reset_seed_held_at_call_at
  have hru : tr.time r < sp.ts u := by linarith
  have hy' : y ∈ H (sp.ts u + 6 * sp.Δ) := hp.run.antitone htime hy
  obtain ⟨j, ell, hup⟩ := hp.update_call_of_awake hy' (by
    have hslot := (AC.ts_le_iff_le_slot sp (AC.gbar_nonneg g)
      (sp.slot (AC.gbar g))).mpr (by omega)
    simp only [ACParams.ts] at hslot hgst ⊢
    push_cast
    linarith) (htime.trans htb)
  have hjt : tr.time j = sp.ts u + 6 * sp.Δ := hup.2.2.1
  have hjn : j ≤ n := by
    by_contra h
    linarith [hm (show n ≤ j by omega)]
  refine ⟨v, r, l, S, hS, hrb, ProposalImpl.label_lt_of_old_at hp.run hS hru, hru, fun hF => ?_⟩
  have hyj : y ∈ H (tr.time j) := hjt ▸ hy'
  refine Compose.Growing.tree_mono_at hp.run ht hy hrp.1 hjn
    ((frame_tree_subset_at hp.run hp.noColl hyj hup.1).2
      (hheld y j ell hyj hup.1 (by linarith) (by linarith) ?_))
  rw [Outcome.frame_of_call hp.run hyj hup.1]
  exact (Compose.Growing.F_mono_at hp.run ht hy hrp.1 hjn).trans hF

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
