module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SourceCoverDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LowFinalized
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LeftEntry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Frames
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.High
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.LeftEntry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldSafety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A high justified block compares with held blocks, under growing faults

The holder is honest at the reading time `t ≤ b`.

* `high_J_source_at`: with a high justified height, `Σ.J` is below a high origin or a healed member
  written before the cut. The block that justified it left its height, so a held row names it that
  its signer signed while honest (`Outcome.high_J_row_at`); the signer's source is that origin or
  member.
* `high_J_root_J_compatible_covered_at`: so `Σ.J` is compatible with every block that is compatible
  with those origins (`CompatibleWithOrigins`). -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- **A high `Σ.J` is below a high origin or a healed member**, written before the cut: the row that
names it was signed while its signer was honest (`Outcome.high_J_row_at`). -/
theorem high_J_source_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t) (hle : ∀ q < k, tr.time q ≤ t)
    (hy : y ∈ H t) (htb : t ≤ b) (hhigh : HZ tr H g + 1 ≤ (tr.state y k).fg.hj) :
    (∃ v r l O, r < k ∧ HighOrigin tr H g v r l O ∧
      Anc (tr.HonestBlocksAt H) (tr.state y k).fg.J O) ∨
    CoveredBefore tr H g a b (sp.slot t) k (tr.state y k).fg.J := by
  have hrun := hp.run
  have hnc := hp.noColl
  have hU := Compose.Growing.honest_blocks_coherent hrun hnc
  have hsnap := hp.snapshot.imp fun _ h => h.1
  have hJ : (tr.state y k).fg.J ∈ tr.HonestBlocksAt H :=
    ⟨y, k, t, ht, hle, hy, (Store.cache_invariants _ _ _ _ (fg_reachable_at hrun ht hle hy)).2.1⟩
  obtain ⟨-, -, att, -, d, hdk, hv, hs, hT, hh⟩ :=
    Outcome.high_J_row_at hrun hnc hp.faulty ht htb hle hy hhigh
  rcases hp.quarantine_or_cover_at htb with hpre | hc
  · obtain ⟨r, hrd, l, O, ho, E, hE, hEO, hEr, -⟩ :=
      Outcome.high_row_source_at hrun hnc (Outcome.honest_at_cutZ_of_signAt hrun hv hs hh)
        hs hh hsnap fun D hD => (hle d hdk).trans (hpre D hD)
    have hsub : (tr.state att.val r).fg.tree ⊆ tr.HonestBlocksAt H :=
      fun _ h => ⟨att.val, r, tr.time r, hrun.time_nonneg r, fun q hq => hrun.time_mono hq.le,
        hrun.antitone (le_max_right _ _) ho.1, h⟩
    obtain rfl := hU.1 (hsub hE) hJ (hEr.trans hT)
    exact Or.inl ⟨_, r, l, O, hrd.trans hdk, ho, hEO.mono hsub⟩
  · obtain ⟨E, hE, hEr, hcov⟩ := Outcome.signed_row_covered_before_at hrun hnc hv hs hh hsnap hc
      ((hle d hdk).trans htb) hp.faulty
    obtain rfl := hU.1 hE hJ (hEr.trans hT)
    exact Or.inr (hcov.mono (AC.slot_mono sp (hrun.time_nonneg d) (hle d hdk)) hdk.le)

/-- **A held block compatible with the earlier origins.** `B` is compatible with every high origin
written before the cut `k`, and, under the high-source cover, with every member of the healed
family of label at most `m` written before `k`. -/
def CompatibleWithOrigins (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (g a b : Time)
    (k m : Nat) (B : AC.Blk sp.n (List (FG.Att sp.n))) : Prop :=
  (∀ v r l O, r < k → HighOrigin tr H g v r l O → Compatible (tr.HonestBlocksAt H) B O) ∧
  (HighSourceCover tr H g a b → ∀ C s, HealedMemberBefore tr H g a b C s k →
      s ≤ m → Compatible (tr.HonestBlocksAt H) B C)

theorem compatibleWithOrigins_iff {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {g a b : Time} {k m : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))} :
    CompatibleWithOrigins tr H g a b k m B ↔
      ((∀ v r l O, r < k → HighOrigin tr H g v r l O → Compatible (tr.HonestBlocksAt H) B O) ∧
      (HighSourceCover tr H g a b → ∀ C s, HealedMemberBefore tr H g a b C s k →
          s ≤ m → Compatible (tr.HonestBlocksAt H) B C)) :=
  Iff.rfl

/-- **A high justified block compares with every block compatible with the earlier origins**,
whether the reset is still quarantined or has source cover. -/
theorem high_J_root_J_compatible_covered_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t) (hle : ∀ q < k, tr.time q ≤ t)
    (hy : y ∈ H t) (htb : t ≤ b) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hhigh : HZ tr H g + 1 ≤ (tr.state y k).fg.hj)
    (hcompare : CompatibleWithOrigins tr H g a b k (sp.slot t) B) :
    Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.J B := by
  have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  obtain ⟨hO, hC⟩ := compatibleWithOrigins_iff.1 hcompare
  rcases hp.high_J_source_at ht hle hy htb hhigh with ⟨v, r, l, O, hr, ho, hJO⟩ | hcov
  · exact Compose.Growing.compatible_of_anc_left hU hJO (hO v r l O hr ho).symm
  · obtain ⟨hc, C, s, hm, hs, hJC⟩ := coveredBefore_iff.1 hcov
    exact Compose.Growing.compatible_of_anc_left hU hJC (hC hc C s hm hs).symm

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
