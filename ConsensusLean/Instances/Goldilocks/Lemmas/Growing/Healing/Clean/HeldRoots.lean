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
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Finality
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Prefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The finalized-chain root at a call compares with held blocks, under growing faults

The caller is honest at its call `≤ b`.

* `high_J_source_at`: with a high justified height, `Σ.J` is below a high origin or a healed member
  written before the call. The block that justified it left its height, so a held row names it that
  its signer signed while honest (`Outcome.high_J_row_at`); the signer's source is that origin or
  member.
* `high_J_root_J_compatible_covered_at`, `high_J_root_at_call_before_covered_at`: so `Σ.J`, and with
  it `Σ.F` and `fc_root`, is compatible with every block that is compatible with those origins.
* `low_root_of_held_seed_at_call_at`: with a low justified height, `Σ.F` is below the held high
  seed `S` (`low_finalized_below_origin_at`), so `fc_root` compares with every block compatible
  with `S`; in the active case a block above `S` held by the caller is a high block above `Σ.F`,
  hence above `Σ.J`. -/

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
  obtain ⟨C, hJC, hBC⟩ : ∃ C, Anc (tr.HonestBlocksAt H) (tr.state y k).fg.J C ∧
      Compatible (tr.HonestBlocksAt H) B C := by
    rcases hp.high_J_source_at ht hle hy htb hhigh with ⟨v, r, l, O, hr, ho, hJO⟩ | hcov
    · exact ⟨O, hJO, hO v r l O hr ho⟩
    · obtain ⟨hc, C, s, hm, hs, hJC⟩ := coveredBefore_iff.1 hcov
      exact ⟨C, hJC, hC hc C s hm hs⟩
  rcases hBC with hBC | hCB
  · exact AC.anc_total hU hJC hBC
  · exact Or.inl (hJC.trans hCB)

/-- A cut of a node honest at it, with a high justified height, has its store's finalized-chain
root compatible with every block compatible with the earlier origins: the high origins, and
under the high-source cover the healed members up to the slot of the cut. -/
theorem high_J_root_before_covered_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {k : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time k)) (hkb : tr.time k ≤ b)
    (hhigh : HZ tr H g + 1 ≤ (tr.state y k).fg.hj)
    (hcompare : CompatibleWithOrigins tr H g a b k (sp.slot (tr.time k)) B) :
    Compatible (tr.HonestBlocksAt H) (Node.frame (tr.state y k)).F B := by
  have hrun := hp.run
  have hk0 := hrun.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => hrun.time_mono hq.le
  have hFJ := (Store.cache_invariants _ _ _ _ (fg_reachable_at hrun hk0 hle hy)).2.2.1.mono
    fun X hX => (⟨y, k, tr.time k, hk0, hle, hy, hX⟩ : X ∈ tr.HonestBlocksAt H)
  rcases hp.high_J_root_J_compatible_covered_at hk0 hle hy hkb hhigh hcompare with hJB | hBJ
  · exact Or.inl (hFJ.trans hJB)
  · exact AC.anc_total (Compose.Growing.honest_blocks_coherent hrun hp.noColl) hFJ hBJ

/-- `high_J_root_before_covered_at` at an AC call. -/
theorem high_J_root_at_call_before_covered_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {k : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time k))
    (hkb : tr.time k ≤ b) {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y k ell)
    (hhigh : HZ tr H g + 1 ≤ (tr.state y k).fg.hj)
    (hcompare : CompatibleWithOrigins tr H g a b k (sp.slot (tr.time k)) B) :
    Compatible (tr.HonestBlocksAt H) ell.frame.F B := by
  rw [Outcome.frame_of_call hp.run hy hc]
  exact hp.high_J_root_before_covered_at hy hkb hhigh hcompare

/-- A cut of a node honest at it, with a low justified height and a held high seed, has its
finalized-chain root compatible with every held block compatible with the seed. -/
theorem low_root_of_held_seed_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y v : Fin sp.n} {i q m : Nat} {B S : AC.Blk sp.n (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hib : tr.time i ≤ b)
    (hS : HighOrigin tr H g v q m S) (hqb : tr.time q ≤ b)
    (_hSy : S ∈ (tr.state y i).fg.tree)
    (hlow : (tr.state y i).fg.hj ≤ HZ tr H g)
    (hBS : Compatible (tr.HonestBlocksAt H) B S)
    (_hheld : Anc (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F B →
      B ∈ (Node.frame (tr.state y i)).tree) :
    Compatible (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F B := by
  have hrun := hp.run
  have hnc := hp.noColl
  have hU := Compose.Growing.honest_blocks_coherent hrun hnc
  have hi0 := hrun.time_nonneg i
  have hlei : ∀ q < i, tr.time q ≤ tr.time i := fun q hq => hrun.time_mono hq.le
  have hFS := hp.low_finalized_below_origin_at hi0 hlei hy hib hlow hS hqb
  change Compatible _ (tr.state y i).fg.F B
  rcases hBS with hBS | hSB
  · exact AC.anc_total hU hFS hBS
  · exact Or.inl (hFS.trans hSB)

/-- `low_root_of_held_seed_at` at an AC call, whose frame is the store's. -/
theorem low_root_of_held_seed_at_call_at {cm : Time → Finset (Fin sp.n)}
    {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y v : Fin sp.n} {r i q m : Nat} {B S : AC.Blk sp.n (List (FG.Att sp.n))}
    (_hx : x ∈ H (tr.time r)) (_hBx : B ∈ (tr.state x r).fg.tree) (_hrb : tr.time r ≤ b)
    (hy : y ∈ H (tr.time i)) (hib : tr.time i ≤ b)
    (hS : HighOrigin tr H g v q m S) (hqb : tr.time q ≤ b)
    {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y i ell) (hSy : S ∈ (tr.state y i).fg.tree)
    (hlow : (tr.state y i).fg.hj ≤ HZ tr H g)
    (hBS : Compatible (tr.HonestBlocksAt H) B S)
    (hheld : Anc (tr.HonestBlocksAt H) ell.frame.F B → B ∈ ell.frame.tree) :
    Compatible (tr.HonestBlocksAt H) ell.frame.F B := by
  rw [Outcome.frame_of_call hp.run hy hc] at hheld ⊢
  exact hp.low_root_of_held_seed_at hy hib hS hqb hSy hlow hBS hheld

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
