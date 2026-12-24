module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Frontier
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Accountable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Seed
import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.GoldilocksBridge
import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HeldSafetyAt
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.CommitteeFaults
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CommitteeFaults

public section

/-! # The healed frontier after the deep quarantine

From reset premises up to a time `T` with the drain of the reset at least `4Δ` before `T`, and the
healthy participation from `ḡ` through `b ≥ T` (awake honest nodes, committee faults below `βK`),
the certificate facts `FaultyFail` and `CertsAgree` through `b` and the reset service, the healed
family of the reset at the floors `(cleanLabel a + k + 2, cleanLabel a + 2k + 1)` is pairwise
compatible and extended by every later honest vote through `b`
(`healthy_high_source_cover_at`). No quorum rule is assumed.

The hand-over core is built at `T` (`HandoverCore.of_reset`); the committee counts from its lock
floor through `b` come from the healthy participation (`faultBoundK_of_awake_at`);
`healed_frontier_at` then gives the frontier at every label. At `T = c_z + 4DΔ` the reset premises
are inside the deep quarantine, so the seed uses only pre-expiry facts. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **CS at a slot committee from `c_z` through `b`**, from reset premises up to `T` and the healthy
participation through `b`: the faulty members at `d ∈ [t, b]` of a slot committee from `ḡ` are fewer
than its members honest at `d`, who are awake and joined at `t`. -/
private theorem faultBoundK_of_awake_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {T hold : Time}
    (hpT : ResetPremisesUpTo tr H proposer dg g ΔF a T cm βK hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hcf : Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g b) {s : Nat}
    (hgs : gbar g ≤ sp.ts s) (hsb : sp.ts s ≤ b)
    {t d : Time} (ht : cutZ sp.toParams g ≤ t) (htd : t ≤ d) (hdb : d ≤ b) :
    AC.FaultBoundK (Generic.dictOfTime sp cm) s tr.projAC (H d) t := by
  have hrun := hpT.run
  have hsize := hpT.committeeFacts.hsize
  have hgt := (ProtocolBlocks.lt_cutZ sp g).trans_le ht
  have ht0 : 0 ≤ t := (AC.gbar_nonneg g).trans (ProtocolBlocks.gbar_le_of_cutZ_le sp ht)
  have hsub : (Generic.dictOfTime sp cm).committee s ∩ H d ⊆
      (Generic.dictOfTime sp cm).committee s ∩
        {y | y ∈ H d ∧ tr.projAC.awake y t ∧ AC.JoinedAt tr.projAC y t} := fun z ⟨hzK, hzd⟩ =>
    ⟨hzK, hzd, (Compose.Growing.mem_awakeJoined_projAC hrun).2 <|
      Obligations.Growing.ready_implies_joined_at hrun.toLocalRun (hrun.antitone htd hzd) ht0
        (c := 8 * sp.Δ - 1) (by simp) fun u hu hut => hawake z u
          (hrun.antitone (hut.trans htd) hzd)
          (by linarith [(le_max_right 0 (t - (8 * sp.Δ - 1) - 1)).trans hu])
          (hut.trans (htd.trans hdb))⟩
  have hf := hcf.committee_cs2_at hpT.beta_le hpT.committee_pos (hsize s) hgs hsb (ht0.trans htd)
    hdb
  have hsplit : ((Generic.dictOfTime sp cm).committee s ∩ H d).ncard +
      ((Generic.dictOfTime sp cm).committee s ∩ (H d)ᶜ).ncard = sp.committeeSize := by
    rw [← hsize s]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)
  unfold AC.FaultBoundK
  exact lt_of_lt_of_le (by omega) (Set.ncard_le_ncard hsub)

/-- **The high-source cover after the deep quarantine** (the post-expiry arm of `deepCover`): from
reset premises up to `T` inside the deep quarantine, with the drain of `a` at least `4Δ` before `T`,
and the healthy participation, the certificate facts and the reset service through `b ≥ T`, the
healed family of `a` at the floors `(cleanLabel a + k + 2, cleanLabel a + 2k + 1)` satisfies S1 and
S2 through `b`; the quarantine ends `4Δ` after the drain at the earliest. The seed is
`HandoverCore.of_reset` at `T` with the split slot `σ = cleanLabel a + 2k + 1`
(`t_σ + 8Δ = drainTime a + 4Δ`); the committee counts from the lock floor through `b` come from the
participation; `healed_frontier_at` gives the frontier at every label. At `T = c_z + 4DΔ` nothing is
circular: the premises up to `T` take the quarantine arm. -/
theorem healthy_high_source_cover_at {T : Time}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    {hold : Time}
    (hpT : ResetPremisesUpTo tr H proposer dg g ΔF a T cm βK hold)
    (hT : ResetPremisesUpTo.InQuarantine sp g T)
    (hdrain : Healing.drainTime sp a + 4 * sp.Δ ≤ T) (hTb : T ≤ b)
    (hsvc : ACResetService tr H g ΔF)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hfail : FaultyFail tr H b) (hagree : CertsAgree tr H b)
    (hcf : Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g b) :
    HighSourceCover tr H g a b := by
  have hrun := hpT.run
  have hΔ := sp.toParams.hΔ
  set r := Healing.cleanLabel sp a + sp.k + 2 with hr
  -- the split slot `σ = r + k − 1`: `t_σ + 8Δ = t_{r+k} + 4Δ = drainTime a + 4Δ`
  have hσ : sp.ts (r + sp.k - 1 : Nat) + 8 * sp.Δ ≤ T := by
    have h1 := AC.ts_succ (r + sp.k - 1) (sp := sp)
    have hk := sp.two_le_k
    rw [show r + sp.k - 1 + 1 = r + sp.k by omega] at h1
    rw [Healing.drainTime_eq,
      show sp.slot a + 2 * sp.k + 5 = r + sp.k by rw [hr, Healing.cleanLabel_eq]; omega] at hdrain
    linarith
  have hcore := Compose.Growing.HandoverCore.of_reset (σ := r + sp.k - 1) hpT hr hσ
    (by have := sp.two_le_k; omega)
  -- the lock floor's slots start after `c_z`
  have hzr {s : Nat} (hs : r ≤ s) : cutZ sp.toParams g ≤ sp.ts s :=
    hpT.clean_window_timing_at hs s (by have := sp.two_le_k; omega)
  have hgz := ProtocolBlocks.lt_cutZ sp g
  -- the committee counts from `r` through `b`
  have hKB : Compose.Growing.CommitteeBoundsFrom tr H (Generic.dictOfTime sp cm) r b := by
    refine ⟨fun s d hs h1 hdb _ => ?_, fun s d hs h0 hdb _ => ?_⟩
    · have hz := hzr hs
      exact faultBoundK_of_awake_at hpT hawake hcf (by linarith) (by linarith) (by linarith) h1 hdb
    · have hz := hzr hs
      rw [hpT.committeeFacts.hsize s]
      exact hcf.committee_cs2_at hpT.beta_le hpT.committee_pos (hpT.committeeFacts.hsize s)
        (by linarith) (h0.trans hdb) (by linarith [AC.gbar_nonneg g]) hdb
  have hF := Compose.Growing.healed_frontier_at hrun hpT.noColl hcore hTb hsvc hfail hagree
    hpT.committeeFacts hKB
  refine ⟨fun D hD => hdrain.trans (hT D hD), fun C s C' s' h h' =>
    Compose.Growing.healedOriginsBelow_iff.1 (hF (max s s' + 1)).1 C s C' s' (by omega)
      (by omega) h h', fun C s h y i e he hib hs => ?_⟩
  exact Compose.Growing.healedVotesBelow_iff.1 (hF e.msg.slot).2 C s h y i e he hib hs le_rfl

end Consensus.Goldilocks.Healing.Growing

end
