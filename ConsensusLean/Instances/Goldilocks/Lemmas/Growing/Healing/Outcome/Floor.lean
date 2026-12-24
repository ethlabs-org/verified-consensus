module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.LeftEntry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.High
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.RowLabel
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.ViableEntry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.LeftEntry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.RowSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LabelTime
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut

public section

/-! # The voter's height floor is bounded by its old-origin upper bound -/

namespace Consensus.Goldilocks.Healing.Growing.Outcome

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- An older fast-lock label written by the late-vote deadline was written before the slot. -/
theorem fastLock_time_lt_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {x : Fin sp.n} {r m u : Nat} {D : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (AC.Vote sp.n)} (hfl : AC.FastLockAt tr.projAC x r m D CV)
    (hmu : m < u) (htr : tr.time r ≤ sp.ts u + sp.Δ) : tr.time r < sp.ts u := by
  rcases hfl with ⟨ell, C, ⟨_, _, ht, _⟩, _⟩ | ⟨ell, A, _, hsl, _⟩
  · exact time_lt_ts_of_label (hrun.time_nonneg r) (Or.inl ht) hmu htr
  · exact time_lt_ts_of_label (hrun.time_nonneg r) (Or.inr hsl) hmu htr

/-- An older lock written by the late-vote deadline was written before the slot, whether the
write was fast or slow. Slow locks use their update time, never a supporter count. -/
theorem lock_time_lt_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {x : Fin sp.n} {r m u : Nat} {D : AC.Blk sp.n (List (FG.Att sp.n))}
    (hlock : (∃ CV, AC.FastLockAt tr.projAC x r m D CV) ∨ AC.SlowLockAt tr.projAC x r m D)
    (hmu : m < u) (htr : tr.time r ≤ sp.ts u + sp.Δ) : tr.time r < sp.ts u := by
  rcases hlock with ⟨CV, hf⟩ | ⟨ell, C, ⟨_, _, ht, _⟩, _⟩
  · exact fastLock_time_lt_at hrun hf hmu htr
  · exact time_lt_ts_of_label (hrun.time_nonneg r) (Or.inl ht) hmu htr

/-- A high entry named by a held signed row is below a healed member strictly before the cast
slot. Its honest writer precedes the signing; the held row excludes a same-slot optimistic write. -/
theorem row_entry_member_before_cast_at
    {g ΔF a b hold : Time} {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k)) (hkb : tr.time k ≤ b)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) {W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hW : W ∈ (tr.state y k).fg.tree) {att : FG.Att sp.n} (ha : att ∈ W.fgPayload)
    {v : Fin sp.n} {d : Nat} (hvd : v ∈ H (tr.time d))
    (hs : tr.SignAt v d att) (hdk : d < k)
    {E : AC.Blk sp.n (List (FG.Att sp.n))} (hE : E ∈ (tr.state y k).fg.tree)
    (hT : att.T = E.root) (hh : HZ tr H g + 1 ≤ ((tr.state y k).fg.σ E.root).h)
    (hcover : HighSourceCover tr H g a b) :
    ∃ C s, HealedMemberBefore tr H g a b C s k ∧
      s < e.msg.slot ∧ Anc (tr.HonestBlocksAt H) E C := by
  have ht := hp.run.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun _ hq => hp.run.time_mono hq.le
  have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  obtain ⟨E₀, hE₀, hE₀r, r, hrd, s, C, D, hC, hEC, _, z, hz, hlock⟩ :=
    signed_row_lock_member_before_at hp.run hp.noColl hvd hs
      (by rwa [signed_row_height_at hp.run hp.noColl hvd hs ht hle hy hE hT])
      (hp.snapshot.imp fun _ h => h.1)
      (fun D hD => by linarith [hcover.drain_le D hD, sp.toParams.hΔ])
      ((hp.run.time_mono hdk.le).trans hkb) hp.faulty
  obtain rfl : E₀ = E := hU.1 hE₀ ⟨y, k, tr.time k, ht, hle, hy, hE⟩ (hE₀r.trans hT)
  refine ⟨C, s, hC.mono hdk.le, ?_, hEC⟩
  have hΔ := sp.toParams.hΔ
  have hkt := (Compose.Growing.cast_time_at hp.run hp.noColl hy hc).2
  have hrk := hle r (hrd.trans hdk)
  by_contra! hge
  have hl := Compose.ts_le_ts (sp := sp) hge
  -- an update of the label is too late, so the write is optimistic, in the cast slot
  obtain ⟨DV, hopt⟩ : ∃ DV, AC.OptimisticLockAt tr.projAC z r s D DV := by
    have hup (ht : tr.time r = sp.ts s + 6 * sp.Δ) : False := by linarith
    rcases hlock with ⟨DV, ⟨_, _, hu, -⟩ | hopt⟩ | ⟨_, _, hu, -⟩
    · exact (hup hu.2.2.1).elim
    · exact ⟨DV, hopt⟩
    · exact (hup hu.2.2.1).elim
  have hrt := (Compose.Growing.optimistic_time_at hp.run hopt).1
  obtain rfl : s = e.msg.slot := by
    by_contra hne
    have := Compose.ts_le_ts (sp := sp) (show e.msg.slot + 1 ≤ s by omega)
    linarith [AC.ts_succ e.msg.slot (sp := sp)]
  have hcz : cutZ sp.toParams g ≤ sp.ts e.msg.slot := by
    have hk := sp.two_le_k
    rcases Compose.Growing.healedOrigin_iff.1 hC.healedOrigin with
      ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨x, i, _, ho⟩
    · simp only [healedOriginFloor, healedLockFloor] at hs
      exact hp.clean_window_timing_at (s := e.msg.slot) (by omega) _ (by omega)
    · exact hp.clean_window_timing_at hs _ (by omega)
    · exact hp.cutZ_le_ts_of_highOrigin_at ho
  obtain ⟨u, hes⟩ : ∃ u, e.msg.slot = u + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    simp only [h, ACParams.ts, Nat.cast_zero, mul_zero] at hcz
    linarith [ProtocolBlocks.lt_cutZ sp g, AC.gbar_nonneg g]
  obtain rfl := KernelProof.signer_eq hp.run hvd hs
  obtain ⟨m, hmk, hA, -⟩ := Compose.Growing.signed_before_accept_at hp.run ht hle hy hW ha
    ⟨d, hdk, hs, hvd⟩
  have hdm := KernelProof.sign_before_accept hp.run (hp.run.antitone (hle m hmk) hy) ha hA hvd hs
  have hfK := hp.committee_cs2_at (ProtocolBlocks.gbar_le_of_cutZ_le sp hcz)
    (hrt.trans (hrk.trans hkb)) (hp.run.time_nonneg r) (hrk.trans hkb)
  rw [hes] at hopt hfK
  exact Compose.Growing.no_optimistic_before_signed_row_at hp.run hp.noColl hp.committeeFacts hy hc
    hes hA hmk hdm hs hvd hz hrd hopt hfK

end Outcome

namespace ResetPremisesUpTo

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- A pre-slot origin bound and a label-bounded cover bound make a held block viable at the voter
(P-U viability): it is above every high left entry of the store. -/
theorem reset_vote_viable_above_old_or_covered_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {j u : Nat} (hy : y ∈ H (tr.time j)) (hR : drainTime sp a ≤ sp.ts u)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y j ell e) (hes : e.msg.slot = u) (hjb : tr.time j ≤ b)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ (tr.state y j).fg.tree)
    (hBold : ∀ x r l O, HighOrigin tr H g x r l O → tr.time r < sp.ts u → tr.time r ≤ b →
      Anc (tr.HonestBlocksAt H) O B)
    (hcovered : HighSourceCover tr H g a b → ∀ C s,
      HealedMemberBefore tr H g a b C s j → s < u → Anc (tr.HonestBlocksAt H) C B) :
    (tr.state y j).fg.IsViable B := by
  have ht := hp.run.time_nonneg j
  have hj : ∀ q < j, tr.time q ≤ tr.time j := fun q hq => hp.run.time_mono hq.le
  obtain ⟨v₀, r₀, l₀, O₀, ho₀, hrb, _, hrt⟩ := hp.reset_seed_before_slot_at hR
  refine isViable_of_entries_below (fg_reachable_at hp.run ht hj hy) hB
    (Outcome.high_of_anc_at hp.run hp.noColl ho₀ ht hj hy hB
      (hBold v₀ r₀ l₀ O₀ ho₀ hrt hrb))
    fun E hE C hET hEh hEC hlt => store_anc_of_honest_anc_at hp.run hp.noColl ht hj hy ?_ hB
  -- a high left entry is below a pre-slot origin or an earlier covered member
  obtain ⟨W, hW, att, ha, v, d, hv, hdj, hs, hT, ⟨r, hrd, l, O, ho, hEO⟩ | hcov⟩ :=
    hp.left_entry_origin_or_covered_at ht hj hy hjb hE hET hEh hEC hlt
  · have hlu : l < u := hes ▸ KernelProof.row_origin_label_lt_at hp hy hc hW ha hv hs hdj hrd ho
    obtain ⟨CV, ellw, D, _, hf, _⟩ := ho.2.2.1
    have hrj := hj r (hrd.trans hdj)
    have hju := (Compose.Growing.cast_time_at hp.run hp.noColl hy hc).2
    rw [hes] at hju
    exact hEO.trans (hBold v r l O ho
      (Outcome.fastLock_time_lt_at hp.run hf hlu (hrj.trans hju)) (hrj.trans hjb))
  · obtain ⟨hcov, _⟩ := coveredUpTo_iff.1 hcov
    obtain ⟨C, s, hC, hsu, hEC⟩ := Outcome.row_entry_member_before_cast_at hp hy hjb hc hW ha
      hv hs hdj hE hT (by omega) hcov
    exact hEC.trans (hcovered hcov C s hC (hes ▸ hsu))

end ResetPremisesUpTo

end Consensus.Goldilocks.Healing.Growing

end
