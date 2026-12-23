module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.DeepQuarantine

public section

/-! # High origins and the heights above them, under growing faults

The growing forms of the high-origin lemmas of `Healing/Retention/High`, with each node honest at
its own cut and a held-state reader honest at an observation time after the state's cuts:

* `frame_tree_subset_at`: an AC call frame of a node honest at the call is well formed and lies in
  the node's held tree;
* `highOrigin_mem_at`: a high origin's block is held at its write;
* `ResetPremisesUpTo.high_of_anc_at`: a held descendant of a high origin has height above `H_z`. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a : Time}

/-! ### Prefix transport of call-local AC events -/

/-- A fast-lock write at a cut by `d` is one of the prefix through `d`. -/
theorem fastLockAt_upTo_iff (hmono : Monotone tr.time) {d : Time} {x : Fin sp.n} {i s : Nat}
    (hi : tr.time i ≤ d) {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)} :
    AC.FastLockAt (tr.upTo d).projAC x i s B CV ↔ AC.FastLockAt tr.projAC x i s B CV := by
  have hs : (tr.projAC.upTo d).state x i = tr.projAC.state x i :=
    Trace.upTo_state tr.projAC x (fun k hk => (hmono hk.le).trans hi)
  have hc : ∀ ℓ, (tr.projAC.upTo d).CallAt x i ℓ ↔ tr.projAC.CallAt x i ℓ := fun _ =>
    Trace.upTo_callAt_of_le tr.projAC hi
  rw [RunTrace.upTo_projAC]
  simp only [AC.FastLockAt, AC.FastUpdateAt, AC.OptimisticLockAt, AC.OptimisticPoint,
    AC.UpdateAt, hs, hc, Trace.upTo_time]

/-- An `ac_to_fg` call at a cut by `d` is one of the prefix through `d`. -/
theorem toFGAt_upTo_iff (hmono : Monotone tr.time) {d : Time} {x : Fin sp.n} {i : Nat}
    (hi : tr.time i ≤ d) {ℓ : ACLabel (goldilocksNode sp)}
    {C : AC.Blk sp.n (List (FG.Att sp.n))} :
    AC.ToFGAt (tr.upTo d).projAC x i ℓ C ↔ AC.ToFGAt tr.projAC x i ℓ C := by
  have hs : (tr.projAC.upTo d).state x i = tr.projAC.state x i :=
    Trace.upTo_state tr.projAC x (fun k hk => (hmono hk.le).trans hi)
  rw [RunTrace.upTo_projAC]
  simp only [AC.ToFGAt, hs, Trace.upTo_callAt_of_le tr.projAC hi, Trace.upTo_time]

/-- Joinedness at a time `t ≤ d` reads only restarts by `t`, which the prefix through `d` keeps. -/
theorem joinedAt_upTo_iff {d t : Time} (htd : t ≤ d) {y : Fin sp.n} :
    (tr.upTo d).JoinedAt y t ↔ tr.JoinedAt y t := by
  unfold RunTrace.JoinedAt
  simp only [RunTrace.upTo_restartAt, Trace.upTo_time]
  exact ⟨fun h k hk hkt => h k ⟨hkt.trans htd, hk⟩ hkt, fun h k hk hkt => h k hk.2 hkt⟩

/-- The frame of an AC call of a node honest at it is well formed and lies in its held tree. -/
theorem frame_tree_subset_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y k ℓ) :
    FrameOK ℓ.frame ∧ ℓ.frame.tree ⊆ (tr.state y k).fg.tree := by
  refine ⟨(Compose.Growing.frameIn_at hrun hnc hy hc).1, ?_⟩
  rw [Compose.Growing.frame_of_projAC_at hrun hy hc]
  exact fun B hB => hB.1

/-- A high origin's block is held by its writer at the write. -/
theorem highOrigin_mem_at {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {x : Fin sp.n} {i j : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (ho : HighOrigin tr H g x i j B) :
    B ∈ (tr.state x i).fg.tree := by
  obtain ⟨hx, _, ⟨CV, ℓ, D, hc, hfl, rfl⟩, -⟩ := ho
  obtain ⟨ℓ', hc', hD⟩ := Healing.fastLock_mem hfl
  obtain rfl : ℓ = ℓ' := Option.some.inj (hc.2.symm.trans hc'.2)
  obtain ⟨hok, hsub⟩ := frame_tree_subset_at hrun hnc (hrun.antitone (le_max_right _ _) hx) hc
  exact hsub (AC.viableAncestor_anc hok hD).1

/-- A report's block is held in the reporter's tree, for a reporter honest at the report (the
static `toFG_mem_tree` on the prefix through the report). -/
theorem toFG_mem_tree_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} {k : Nat}
    (hy : y ∈ H (tr.time k)) {ℓ : ACLabel (goldilocksNode sp)}
    {C : AC.Blk sp.n (List (FG.Att sp.n))} (hto : AC.ToFGAt tr.projAC y k ℓ C) :
    C ∈ (tr.state y k).fg.tree := by
  have h := Healing.toFG_mem_tree (hrun.upTo (hrun.time_nonneg k)) hy
    ((toFGAt_upTo_iff hrun.time_mono le_rfl).mpr hto)
  rwa [RunTrace.upTo_state_of_le hrun.time_mono le_rfl] at h

namespace ResetPremisesUpTo

variable {b : Time}
variable {hold : Time}

/-- A held descendant of a high origin has high state height, at a holder honest at an
observation time after the held state's cuts. -/
theorem high_of_anc_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold) {x : Fin sp.n}
    {i j : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))} (ho : HighOrigin tr H g x i j B)
    {z : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t) (hle : ∀ q < k, tr.time q ≤ t)
    (hz : z ∈ H t) {W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hW : W ∈ (tr.state z k).fg.tree) (hBW : Anc (tr.HonestBlocksAt H) B W) :
    HZ tr H g + 1 ≤ ((tr.state z k).fg.σ W.root).h := by
  have hrun := hp.run
  have hBx := highOrigin_mem_at hrun hp.noColl ho
  have hBz := mem_of_honest_anc_at hrun hp.noColl ht hle hz hBW hW
  have hh := Healing.h_le_of_store_anc (fg_reachable_at hrun ht hle hz)
    (store_anc_of_honest_anc_at hrun hp.noColl ht hle hz hBW hW)
  have hx := hrun.antitone (le_max_right _ _) ho.1
  rw [← σ_eq_honest_at hrun hp.noColl (hrun.time_nonneg i)
    (fun _ hq => hrun.time_mono hq.le) hx ht hle hz hBx hBz] at hh
  exact ho.2.2.2.trans hh

/-- **A high report has a stored high origin written before it**, under growing faults: the
report's block `C` of a node honest at its report and at `c_z` is below the stored viable image
`O` of an earlier fast-lock write of the same node, and `O` is high as `C ⪯ O` is. This is the
form inside the deep quarantine (`hq`); past it use `high_source_cover_at`. -/
theorem high_report_origin_of_quarantine_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {z : Fin sp.n} {r : Nat} (hzz : z ∈ H (max (cutZ sp.toParams g) (tr.time r)))
    {ell : ACLabel (goldilocksNode sp)}
    {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hrep : AC.ToFGAt tr.projAC z r ell C) (hrb : tr.time r ≤ b)
    (hhC : HZ tr H g + 1 ≤ ((tr.state z r).fg.σ C.root).h)
    (hq : InQuarantine sp g (tr.time r)) :
    ∃ io < r, ∃ jo O D CV, HighOrigin tr H g z io jo O ∧ tr.time io ≤ b ∧
      AC.FastLockAt tr.projAC z io jo D CV ∧ Anc (tr.HonestBlocksAt H) C O ∧
      Anc (tr.HonestBlocksAt H) O D := by
  have hrun := hp.run
  have hnc := hp.noColl
  have hz := hrun.antitone (le_max_right _ _) hzz
  have hd := hrun.time_nonneg r
  have hsub := RunTrace.honestBlocks_upTo_subset hrun.time_mono (H := H) hd
  have hle : ∀ q < r, tr.time q ≤ tr.time r := fun _ hq => hrun.time_mono hq.le
  have hU := (Compose.Growing.honest_blocks_coherent hrun hnc).1
  obtain ⟨hPhi, hPhiU⟩ := Compose.Growing.frameIn_at hrun hnc hz hrep.1
  -- before the deep quarantine ends (`b ≤ c_z + 4DΔ`) the high source is a fast-lock candidate
  have hcand := Healing.Growing.KernelProof.high_toFG_fast_at hrun hnc
    (hp.snapshot.imp fun _ h => h.1) hzz hrep hhC hq
  rw [← Compose.Growing.projAC_state_at hrun hz,
    ← Compose.Growing.projAC_upTo_state hrun (d := tr.time r) le_rfl] at hcand
  obtain ⟨hCv, l, ⟨l₀, hl₀, B₀, hB₀, hB₀r, _, rfl⟩, hlb, hlf, _⟩ := hcand
  obtain ⟨hvat, hva⟩ := AC.viableAncestor_anc hPhi hB₀
  obtain rfl : C = ell.frame.viableAncestor B₀ := hU (hPhiU hCv.1) (hPhiU hvat) hlb.symm
  obtain ⟨io, hio, CV, ellw, D, hcw, hfl, L, hL, hLr, hLO⟩ := Healing.stored_fast_lock_provenance
    (Compose.Growing.acRun_upTo hrun hnc hd).localRun hrun.vstart hz r l₀ hl₀ hlf
  obtain rfl : L = B₀ := hU (hsub hL) (hPhiU hB₀) (hLr.trans hB₀r.symm)
  have hior : tr.time io ≤ tr.time r := hrun.time_mono hio.le
  have hzi : z ∈ H (tr.time io) := hrun.antitone hior hz
  have hcwt := ((Trace.upTo_callAt _).mp hcw).2
  rw [← RunTrace.upTo_projAC] at hfl
  have hflt := (fastLockAt_upTo_iff hrun.time_mono hior).mp hfl
  obtain ⟨ℓ', hc', hDw⟩ := Healing.fastLock_mem hflt
  obtain rfl : ellw = ℓ' := Option.some.inj (hcwt.2.symm.trans hc'.2)
  obtain ⟨hPhiw, hPhiwU⟩ := Compose.Growing.frameIn_at hrun hnc hzi hcwt
  have hOD := AC.viableAncestor_anc hPhiw hDw
  have hCO := (hva.mono hPhiU).trans (hLO.mono hsub)
  have hOt := (frame_tree_subset_at hrun hnc hzi hcwt).2 hOD.1
  have hOr := Consensus.Goldilocks.Growing.LocalRun.tree_mono_at hrun.toLocalRun hd hle hz
    hio.le hOt
  refine ⟨io, hio, l₀.slot, _, D, CV, ⟨hrun.antitone (max_le_max le_rfl hior) hzz,
    (joinedAt_upTo_iff hior).mp (Healing.joinedAt_of_fastLockAt (hrun.upTo hd) (hnc.upTo _) hz hfl),
    ⟨CV, ellw, D, hcwt, hflt, rfl⟩, ?_⟩, hior.trans hrb, hflt, hCO, hOD.2.mono hPhiwU⟩
  rw [← σ_eq_honest_at hrun hnc hd hle hz (hrun.time_nonneg io)
    (fun _ hq => hrun.time_mono hq.le) hzi hOr hOt]
  exact hhC.trans (Healing.h_le_of_store_anc (fg_reachable_at hrun hd hle hz)
    (store_anc_of_honest_anc_at hrun hnc hd hle hz hCO hOr))

end ResetPremisesUpTo

end Consensus.Goldilocks.Healing.Growing

end
