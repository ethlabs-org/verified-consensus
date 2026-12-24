module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.RowSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHighRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SnapshotHeight
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignedRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.FGProjection
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SourceCoverDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.UpdateSlot
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift

public section

/-! # A left replay entry has an origin honest at its own write

A held chain leaves an entry with a row that its signer signed while honest (`left_row_at`).
A row above `H_z` is signed after `c_z`, so that signer was also honest at `c_z`. It may have turned
faulty since.
-/

namespace Consensus.Goldilocks.Healing.Growing.Outcome

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g : Time}

/-- The signer of a row above `H_z` was honest at `c_z` if it was honest at the signing
(`cutZ_lt_of_signAt`). -/
theorem honest_at_cutZ_of_signAt {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {v : Fin sp.n} {d : Nat} {att : FG.Att sp.n} (hv : v ∈ H (tr.time d)) (hs : tr.SignAt v d att)
    (hh : HZ tr H g + 1 ≤ att.h) : v ∈ H (max (cutZ sp.toParams g) (tr.time d)) := by
  rwa [max_eq_right (cutZ_lt_of_signAt hrun.toLocalRun hv hs hh).le]

/-- `FaultyFail.certRows` on a Goldilocks run: the store of an honest reader is reachable, and each
certificate on a chain that it holds has a row signed while its signer was honest. -/
theorem certRows_at {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {b : Time} (hfail : FaultyFail tr H b)
    {y : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t) :
    (tr.state y k).fg.Reachable (goldilocksNode sp).genesisPayload ∧
      (tr.state y k).fg.CertRows fun a => ∃ j < k, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j) :=
  hfail.certRows
    (Compose.Growing.fg_projection sp.toParams (goldilocksNode sp) dg H (fun v => v.val) tr proposer
      (fun y => Compose.requirements_from sp (hrun.vstart y)) hrun.genesis_root_ok hrun.toLocalRun
      hnc)
    (Consensus.Goldilocks.Growing.LocalRun.storesFG hrun.toLocalRun) ht htb hle hy

/-- A row signed while honest that names a held block has that block's height. -/
theorem signed_row_height_at {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {v y : Fin sp.n} {d k : Nat} {t : Time} {att : FG.Att sp.n}
    (hv : v ∈ H (tr.time d)) (hs : tr.SignAt v d att) (ht : 0 ≤ t)
    (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t) {E : AC.Blk sp.n (List (FG.Att sp.n))}
    (hE : E ∈ (tr.state y k).fg.tree) (hT : att.T = E.root) :
    att.h = ((tr.state y k).fg.σ E.root).h := by
  have hU := Consensus.Goldilocks.Growing.LocalRun.coherent hrun.toLocalRun hnc
  have hd : ∀ q < d, tr.time q ≤ tr.time d := fun _ hq => hrun.time_mono hq.le
  obtain ⟨E', hE', hEr, hEh⟩ := Consensus.Goldilocks.Growing.LocalRun.signAt_entry
    hrun.toLocalRun hv hs
  obtain rfl : E' = E := hU.1 ⟨v, d, tr.time d, hrun.time_nonneg d, hd, hv, hE'⟩
    ⟨y, k, t, ht, hle, hy, hE⟩ (hEr.trans hT)
  rw [← hEh, σ_eq_honest_at hrun hnc (hrun.time_nonneg d) hd hv ht hle hy hE' hE]

/-- **A held chain that left an own entry holds a row on it that its signer signed while honest**
(`SleepyKernel.left_rows`). -/
private theorem left_row_at {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {b : Time} (hfail : FaultyFail tr H b)
    {y : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    {E C : AC.Blk sp.n (List (FG.Att sp.n))} (hE : E ∈ (tr.state y k).fg.tree)
    (hET : ((tr.state y k).fg.σ E.root).Th = E.root) (hEC : (tr.state y k).fg.Anc E C)
    (hlt : ((tr.state y k).fg.σ E.root).h < ((tr.state y k).fg.σ C.root).h) :
    ∃ W ∈ (tr.state y k).fg.tree, ∃ att ∈ W.fgPayload, ∃ d < k, att.val ∈ H (tr.time d) ∧
      tr.SignAt att.val d att ∧ att.T = E.root ∧
        att.h = ((tr.state y k).fg.σ E.root).h := by
  have hC : C ∈ (tr.state y k).fg.tree := by
    by_cases he : E = C
    · exact he ▸ hE
    · exact (Anc.mem hEC he).2
  obtain ⟨W, hW, att, ha, ⟨d, hd, hs, hv⟩, hT⟩ :=
    Compose.Growing.SleepyKernel.left_rows hrun hnc hfail ht htb hle hy E hE C hC hEC hlt
  exact ⟨W, hW, att, ha, d, hd, hv, hs, hT.trans hET,
    signed_row_height_at hrun hnc hv hs ht hle hy hE (hT.trans hET)⟩

/-- **A high `Σ.J` is named by a row signed while honest**: the block that justified it left its
height. -/
theorem high_J_row_at {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {b : Time} (hfail : FaultyFail tr H b)
    {y : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t) {Hz : Nat}
    (hhigh : Hz + 1 ≤ (tr.state y k).fg.hj) :
    ∃ W ∈ (tr.state y k).fg.tree, ∃ att ∈ W.fgPayload, ∃ d < k, att.val ∈ H (tr.time d) ∧
      tr.SignAt att.val d att ∧ att.T = (tr.state y k).fg.J.root ∧ Hz + 1 ≤ att.h := by
  have hreach := fg_reachable_at hrun ht hle hy
  obtain ⟨-, -, -, ⟨X, hX, hXJ, hXj⟩, -⟩ := Store.cache_invariants _ _ _ _ hreach
  obtain ⟨E, hE, hEr, hEX, ⟨-, h0⟩ | ⟨hEh, hET⟩⟩ := Store.J_entry_hj _ _ hreach hX
  · omega
  have := Consensus.ProtocolBlocks.hj_lt_h hreach hX
  obtain ⟨W, hW, att, ha, d, hd, hv, hs, hT, hh⟩ :=
    left_row_at hrun hnc hfail ht htb hle hy hE hET hEX (by omega)
  exact ⟨W, hW, att, ha, d, hd, hv, hs, hT.trans (hEr.trans hXJ), by omega⟩

/-- A high entry left by a held chain was named by a signer honest at its signing, from a high
origin that it wrote before. -/
theorem left_entry_origin_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {b : Time} (hfail : FaultyFail tr H b)
    {y : Fin sp.n} {k : Nat} {t : Time}
    (ht : 0 ≤ t) (htb : t ≤ b) (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    {E C : AC.Blk sp.n (List (FG.Att sp.n))} (hE : E ∈ (tr.state y k).fg.tree)
    (hET : ((tr.state y k).fg.σ E.root).Th = E.root)
    (hEh : HZ tr H g + 1 ≤ ((tr.state y k).fg.σ E.root).h)
    (hEC : (tr.state y k).fg.Anc E C)
    (hlt : ((tr.state y k).fg.σ E.root).h < ((tr.state y k).fg.σ C.root).h)
    (hsnap : ∃ k, FirstCutAfter tr k (cutZ sp.toParams g))
    (hqt : ResetPremisesUpTo.InQuarantine sp g t) :
    ∃ W ∈ (tr.state y k).fg.tree, ∃ att ∈ W.fgPayload, ∃ v, ∃ d < k, v ∈ H (tr.time d) ∧
      tr.SignAt v d att ∧ att.T = E.root ∧
        ∃ r < d, ∃ l O, HighOrigin tr H g v r l O ∧
          Anc (tr.HonestBlocksAt H) E O := by
  have hU := Consensus.Goldilocks.Growing.LocalRun.coherent hrun.toLocalRun hnc
  obtain ⟨W, hW, att, ha, d, hdk, hv, hs, haT, hah⟩ :=
    left_row_at hrun hnc hfail ht htb hle hy hE hET hEC hlt
  obtain ⟨r, hrd, l, O, ho, E₀, hE₀, hE₀O, hE₀r, -⟩ :=
    high_row_source_at hrun hnc (honest_at_cutZ_of_signAt hrun hv hs (by omega)) hs
      (by omega) hsnap fun D hD => (hle d hdk).trans (hqt D hD)
  have hsub₀ := Compose.Growing.tree_held_at (hrun.time_nonneg r)
    (hrun.antitone (le_max_right _ _) ho.1) (tr := tr) (i := r) fun q hq => hrun.time_mono hq.le
  obtain rfl : E₀ = E := hU.1 (hsub₀ hE₀) ⟨y, k, t, ht, hle, hy, hE⟩ (hE₀r.trans haT)
  exact ⟨W, hW, att, ha, att.val, d, hdk, hv, hs, haT, r, hrd, l, O, ho, hE₀O.mono hsub₀⟩

/-- **The deep quarantine or the high-source cover**, at a time `t ≤ b` of the reset premises:
either `t` is inside the deep quarantine `c_z + 4DΔ` (or deep sources are off), or the bundle
carries the high-source cover. -/
theorem _root_.Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo.quarantine_or_cover_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {ΔF a b hold : Time}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {t : Time} (htb : t ≤ b) :
    ResetPremisesUpTo.InQuarantine sp g t ∨
      HighSourceCover tr H g a b := by
  delta ResetPremisesUpTo.InQuarantine
  cases hdd : sp.deepDepth with
  | none => exact Or.inl fun D hD => by cases hD
  | some D =>
    rcases hp.deepCover D hdd with hb | hc
    · refine Or.inl fun D' hD' => ?_
      cases hD'
      exact htb.trans hb
    · exact Or.inr hc

/-- After the drain, a signed source is below the signer's earlier lock write, or is the
non-genesis finalized cache at the preceding report cut. -/
private theorem signed_source_lock_after_drain_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {a : Time} {v : Fin sp.n} {k : Nat}
    {src : AC.Blk sp.n (List (FG.Att sp.n))} {att : FG.Att sp.n}
    (hv : v ∈ H (tr.time k)) (hs : tr.CallAt v k (.fg (.attest src (some att))))
    (hk : drainTime sp a ≤ tr.time k) :
    src ∈ (tr.state v k).fg.tree ∧ ((∃ c < k, ∃ l D, healedLockFloor sp a ≤ l ∧
      ((∃ CV, AC.FastLockAt tr.projAC v c l D CV) ∨ AC.SlowLockAt tr.projAC v c l D) ∧
      Anc (tr.HonestBlocksAt H) src D) ∨
      ∃ j, k = j + 1 ∧ src = (tr.state v j).fg.F ∧ src.root ≠ sp.toParams.genesisRoot) := by
  obtain ⟨j, rfl, ℓ, hc, -, ht, hto, hfg⟩ := Compose.Growing.attest_source hrun hv hs
  have hvj : v ∈ H (tr.time j) := ht ▸ hv
  have hj := hrun.time_nonneg j
  have hpc := Compose.projAC_callAt.mpr hc
  obtain ⟨hΦ, htree⟩ := frame_tree_subset_at hrun hnc hvj hpc
  have hst : (tr.projAC.upTo (tr.time j)).state v j = (tr.state v j).ac :=
    (Compose.Growing.projAC_upTo_state hrun le_rfl).trans
      (Compose.Growing.projAC_state_at hrun hvj)
  obtain ⟨hsrc, h⟩ := Compose.Growing.selected_source_lock_after_drain_at
    (Compose.Growing.acRun_upTo hrun hnc hj).localRun hrun.vstart hvj hΦ
    (Compose.Growing.frame_upTo_at hrun hnc hvj hpc) (by rw [hst]; exact hto) (ht ▸ hk)
  refine ⟨hfg ▸ htree hsrc, h.imp ?_ ?_⟩
  · rintro ⟨c, hcj, l, D, hfloor, hfl, hDC⟩
    exact ⟨c, by omega, l, D, hfloor,
      hfl.imp (Exists.imp fun _ h => ((AC.upTo_fastLockAt hrun.time_mono).mp h).2)
        fun h => (Compose.Growing.SleepyKernel.slowLockAt_of_upTo hrun.time_mono h).2,
      hDC.mono (Compose.Growing.upTo_subset hrun hj)⟩
  · rintro ⟨heq, -, hng⟩
    exact ⟨j, rfl, by rw [heq, Compose.Growing.frame_of_projAC_at hrun hvj hpc]; rfl, hng⟩

/-- A high signed entry is below a healed member and an honestly written lock of its label,
strictly before the signing, when the quarantine ends after the drain (`hdr`). A finalized fallback
inherits the witness through a strictly earlier row signed while honest; that witness's writer need
not be the original signer. -/
theorem signed_row_lock_member_before_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {a b : Time} {v : Fin sp.n} {d : Nat} {att : FG.Att sp.n}
    (hv : v ∈ H (tr.time d)) (hs : tr.SignAt v d att)
    (hh : HZ tr H g + 1 ≤ att.h) (hsnap : ∃ k, FirstCutAfter tr k (cutZ sp.toParams g))
    (hdr : ∀ D, sp.deepDepth = some D → drainTime sp a ≤ cutZ sp.toParams g + 4 * D * sp.Δ)
    (hdb : tr.time d ≤ b) (hfail : FaultyFail tr H b) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = att.T ∧ ∃ r < d, ∃ s C D,
      HealedMemberBefore tr H g a b C s d ∧
      Anc (tr.HonestBlocksAt H) E C ∧ Anc (tr.HonestBlocksAt H) C D ∧
      ∃ z, z ∈ H (tr.time r) ∧
      ((∃ CV, AC.FastLockAt tr.projAC z r s D CV) ∨ AC.SlowLockAt tr.projAC z r s D) := by
  induction d using Nat.strong_induction_on generalizing v att
  rename_i d ih
  by_cases hq : ∀ D, sp.deepDepth = some D → tr.time d ≤ cutZ sp.toParams g + 4 * D * sp.Δ
  · obtain ⟨r, hrd, l, O, ho, E, hE, hEO, hEr, -⟩ :=
      high_row_source_at hrun hnc (honest_at_cutZ_of_signAt hrun hv hs hh) hs hh hsnap hq
    have hO := hrun.antitone (le_max_right _ _) ho.1
    have hr0 := hrun.time_nonneg r
    have hler : ∀ q < r, tr.time q ≤ tr.time r := fun q hq => hrun.time_mono hq.le
    obtain ⟨CV, ell, D', hcl, hfl, hOD⟩ := ho.2.2.1
    have hOD' : Anc (tr.HonestBlocksAt H) O D' := by
      rw [hOD]
      exact Anc.mono (Compose.Growing.frameIn_at hrun hnc hO hcl).2
        (AC.anc_viableAncestor _ D')
    exact ⟨E, ⟨v, r, tr.time r, hr0, hler, hO, hE⟩, hEr, r, hrd, l, O, D',
      healedMemberBefore_iff.2
        (Or.inr (Or.inr ⟨v, r, hrd, (hrun.time_mono hrd.le).trans hdb, ho⟩)),
      honest_anc_of_store_anc_at hr0 hler hO hEO, hOD', v, hO, Or.inl ⟨CV, hfl⟩⟩
  push Not at hq
  obtain ⟨Dd, hD, hlt⟩ := hq
  obtain ⟨src, hcall⟩ := hs
  have hdt : drainTime sp a ≤ tr.time d := (hdr Dd hD).trans hlt.le
  have hd0 := hrun.time_nonneg d
  have hle : ∀ q < d, tr.time q ≤ tr.time d := fun _ hq => hrun.time_mono hq.le
  obtain ⟨hsrc, hsource⟩ := signed_source_lock_after_drain_at hrun hnc hv hcall hdt
  obtain ⟨E, hE, hEr, hEC, _, _, _, hFh⟩ := ProtocolBlocks.entry_of_createAtt
    (fg_reachable_at hrun hd0 hle hv) hsrc (hrun.cutLaw v d _ hcall hv).1
  have hEU : E ∈ tr.HonestBlocksAt H := ⟨v, d, tr.time d, hd0, hle, hv, hE⟩
  have hEsrc := honest_anc_of_store_anc_at hd0 hle hv hEC
  rcases hsource with ⟨r, hrd, s, D, hfloor, hlock, hsrcD⟩ | ⟨j, rfl, hsrcF, hng⟩
  · have hvr := hrun.antitone (hrun.time_mono hrd.le) hv
    exact ⟨E, hEU, hEr, r, hrd, s, D, D,
      healedMemberBefore_iff.2
        (Or.inr (Or.inl ⟨hfloor, v, r, hrd, hvr, (hrun.time_mono hrd.le).trans hdb, hlock⟩)),
      hEsrc.trans hsrcD, .refl, v, hvr, hlock⟩
  · have hjd := hrun.time_mono j.le_succ
    rcases (Compose.Growing.SleepyKernel.historical_facts hrun hnc hfail).cacheSigned v j _
        (hrun.time_nonneg j) (hjd.trans hdb) (fun _ hq => hrun.time_mono hq.le)
        (hrun.antitone hjd hv) (tr.state v j).fg.F (Or.inr rfl) with
      hg | ⟨-, -, row, -, hrowF, k, hkj, hsign, hvk⟩
    · exact (hng (hsrcF ▸ hg)).elim
    have hkd : k < j + 1 := by omega
    have hrowT : row.T = src.root := hsrcF ▸ hrowF
    obtain ⟨E₁, hE₁, hE₁r, r, hrk, s, C, D, hC, hE₁C, hrest⟩ := ih k hkd hvk hsign
      (by rwa [signed_row_height_at hrun hnc hvk hsign hd0 hle hv hsrc hrowT, hFh])
      ((hrun.time_mono hkd.le).trans hdb)
    obtain rfl : E₁ = src := (Compose.Growing.honest_blocks_coherent hrun hnc).1 hE₁
      ⟨v, j + 1, tr.time (j + 1), hd0, hle, hv, hsrc⟩ (hE₁r.trans hrowT)
    exact ⟨E, hEU, hEr, r, hrk.trans hkd, s, C, D, hC.mono hkd.le, hEsrc.trans hE₁C, hrest⟩

/-- **A high signed row is covered before its signing under the high-source cover**: the row's
entry is below a member of the healed family written before the signing
(`signed_row_lock_member_before_at`), of label at most the signing's slot. -/
theorem signed_row_covered_before_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {a b : Time} {v : Fin sp.n} {d : Nat} {att : FG.Att sp.n}
    (hv : v ∈ H (tr.time d)) (hs : tr.SignAt v d att)
    (hh : HZ tr H g + 1 ≤ att.h) (hsnap : ∃ k, FirstCutAfter tr k (cutZ sp.toParams g))
    (hc : HighSourceCover tr H g a b) (hdb : tr.time d ≤ b)
    (hfail : FaultyFail tr H b) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = att.T ∧
      CoveredBefore tr H g a b (sp.slot (tr.time d)) d E := by
  obtain ⟨E, hE, hEr, r, hrd, s, C, D, hC, hEC, -, z, hvr, hlock⟩ :=
    signed_row_lock_member_before_at hrun hnc hv hs hh hsnap
      (fun D hD => by linarith [hc.drain_le D hD, sp.toParams.hΔ]) hdb hfail
  have hlabel : s ≤ sp.slot (tr.time r) := by
    have hupd : ∀ ell, AC.UpdateAt tr.projAC z r s ell → s ≤ sp.slot (tr.time r) := by
      intro ell hu
      rw [show tr.time r = sp.ts s + 6 * sp.Δ from hu.2.2.1, AC.update_slot]
      omega
    rcases hlock with ⟨-, ⟨ell, -, hu, -⟩ | ⟨-, -, -, hsl, -⟩⟩ | ⟨ell, -, hu, -⟩
    · exact hupd ell hu
    · exact hsl.ge
    · exact hupd ell hu
  exact ⟨E, hE, hEr, coveredBefore_iff.2 ⟨hc, C, s, hC,
    hlabel.trans
      (AC.slot_mono sp (hrun.time_nonneg r) (hrun.time_mono hrd.le)), hEC⟩⟩

/-- `left_entry_origin_at` under the high-source cover: the left entry is the target of a held
attestation whose signer was honest when it signed, and it is covered up to the slot of the
observation time. -/
theorem left_entry_covered_before_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {a b : Time} (hfail : FaultyFail tr H b) {y : Fin sp.n} {k : Nat} {t : Time}
    (ht : 0 ≤ t) (htb : t ≤ b) (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    {E C : AC.Blk sp.n (List (FG.Att sp.n))} (hE : E ∈ (tr.state y k).fg.tree)
    (hET : ((tr.state y k).fg.σ E.root).Th = E.root)
    (hEh : HZ tr H g + 1 ≤ ((tr.state y k).fg.σ E.root).h)
    (hEC : (tr.state y k).fg.Anc E C)
    (hlt : ((tr.state y k).fg.σ E.root).h < ((tr.state y k).fg.σ C.root).h)
    (hsnap : ∃ k, FirstCutAfter tr k (cutZ sp.toParams g))
    (hc : HighSourceCover tr H g a b) :
    ∃ W ∈ (tr.state y k).fg.tree, ∃ att ∈ W.fgPayload, ∃ v, ∃ d < k, v ∈ H (tr.time d) ∧
      tr.SignAt v d att ∧ att.T = E.root ∧ CoveredBefore tr H g a b (sp.slot t) k E := by
  have hU := Consensus.Goldilocks.Growing.LocalRun.coherent hrun.toLocalRun hnc
  obtain ⟨W, hW, att, ha, d, hdk, hv, hs, haT, hah⟩ :=
    left_row_at hrun hnc hfail ht htb hle hy hE hET hEC hlt
  obtain ⟨E₀, hE₀, hE₀r, hch⟩ := signed_row_covered_before_at hrun hnc hv hs (by omega) hsnap hc
    ((hle d hdk).trans htb) hfail
  obtain rfl : E₀ = E := hU.1 hE₀ ⟨y, k, t, ht, hle, hy, hE⟩ (hE₀r.trans haT)
  exact ⟨W, hW, att, ha, att.val, d, hdk, hv, hs, haT,
    hch.mono (AC.slot_mono sp (hrun.time_nonneg d) (hle d hdk)) hdk.le⟩

end Consensus.Goldilocks.Healing.Growing.Outcome

end
