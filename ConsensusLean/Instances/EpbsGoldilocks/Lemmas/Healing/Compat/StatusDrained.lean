module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReady
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RegularSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusAnchor
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReadinessRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusFirst
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusFinal
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCoverLater
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastViewCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.DrainedCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarryLater
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache

/-! # The status carry in a drained admissible run, with the discharged inputs

`statusCarried_of_drained_noSplit` (StatusAssembly.lean) with the anchor's lock clause from the
source comparison (`statusLockNoSplit_of_sources`), the confirmation clause from the earlier
supporter (`statusConfirmNoSplit_of_support`,
`statusEventSupport_of_quorum`), and the readiness inputs from the drained run
(`statusLineSampled_of_drained`, `statusFullRetained_of_drained`), and the final case from the
attestations' sources (`statusFinalCase_of_prior`), and the anchor's lock provenance
(`castLockProvenance_of_valid`). The remaining named inputs: `StatusDomainInput`,
`SlowFirstRead` and `StatusFirstCountFast` (the first-successor cover of slow and fast sources),
`StatusCutSource` (discharged for the high source family by `statusCutSource_highSourceLock`),
and the family's same-slot comparability, beacon carry and committee fault bound. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Full beacon carry for the bounded reset family. The slow source's saved-read floor
supplies its whole window, so the two kinds have the same ballot contract. -/
theorem ballotAbove_of_boundedHighSource [ep.Stock] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) :
    ∀ L n, (HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n ∧
      n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z) → r.2.cutTime n ≤ z →
      ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
        BallotAbove r L.target.root b := by
  intro L n ⟨hL, hn, hnz⟩ _
  cases hf : L.fast
  · exact ballotAbove_of_high_slow_of_reset_floor hv hnc hD hL hnz hf
  · exact ballotAbove_of_high_fast_of_drained hv hnc hD hL hn hnz hf

theorem boundedHighSource_counted (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 2))
    {L : Lock} {n : Nat}
    (hL : HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) :
    (∃ P ∈ HonestBlocks r, P.root = L.target.root) ∧
      ∃ a j, j < n ∧ EmittedAt r a j ∧ a.slot = L.slot ∧ RunExtends r L.target a.target ∧
        r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by
  have hSrc := (highSourceLock_iff.mp hL).1
  by_cases hf : L.fast = true
  · obtain ⟨hP, a, j, hj, ha, hs, hx, hh, -⟩ :=
      refinedCountedBefore_of_run_horizon hv hF L n (hSrc.joint_of_fast hf)
    exact ⟨hP, a, j, hj, ha, hs, hx, hh⟩
  have hf' := Bool.eq_false_iff.mpr hf
  rcases sourceLock_iff.mp hSrc with hJ | ⟨_, v, hvn, hHeld, -⟩
  · obtain ⟨hP, a, j, hj, ha, hs, hx, hh, -⟩ := refinedCountedBefore_of_run_horizon hv hF L n hJ
    exact ⟨hP, a, j, hj, ha, hs, hx, hh⟩
  obtain ⟨P, hP, hPr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 L hHeld
  obtain ⟨w, i, R, x, hin, hRead, hPath⟩ := slowSource_regularRead hv hSrc hf'
  have hiz := (cutTime_le hv (Nat.succ_le_of_lt hin) hn).trans hnz
  have hFloor := slowSource_slot_floor hv hnc heldBelow_resetHeight hL hf'
  have hk := ep.two_le_k
  have hΔ := r.1.ΔAC_pos
  have hg : g ≤ 4 * r.1.ΔAC * (L.slot - 1 : Nat) := (g_lt_slot_start g _ (by positivity)).le.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show
      (g / (4 * r.1.ΔAC)).toNat + 1 ≤ L.slot - 1 by omega)) (by positivity))
  obtain ⟨a, -, j, hji, ha, hs, hh, hExt⟩ :=
    slowCarry_regularSupporter hv hD hRead hiz (by omega) hg
  obtain ⟨hi, hwi, hRq, -⟩ := regularRead_iff.mp hRead
  exact ⟨⟨P, store_subset_honestBlocks hv hn hvn hP, hPr⟩, a, j, by omega, ha, hs,
    runExtends_trans hPath (runExtends_of_tally hv hi hwi hRq hExt), hh⟩

theorem boundedSource_sameSlot (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} {σ : Nat} (hnet : NetService r g z)
    (hF : CommitteeHonestHalf r σ) (hg : g ≤ 4 * r.1.ΔAC * σ)
    {L K : Lock} {n m : Nat} (hL : SourceLock r σ L n) (hK : SourceLock r σ K m)
    (hn : n ≤ r.2.events.length) (hm : m ≤ r.2.events.length)
    (hnz : r.2.cutTime n ≤ z) (hmz : r.2.cutTime m ≤ z) (hs : L.slot = K.slot) :
    NodesComparable r L.target K.target := by
  obtain ⟨v, i, q, x, hW, hOpt⟩ := sourceLock_writer hv hL
  obtain ⟨w, j, R, y, hW', -⟩ := sourceLock_writer hv hK
  have kind {l k a p b x} (hw : WrittenBy r l k a p b x) :
      b.kind = .regular ∨ b.kind = .optimistic := by
    rcases Compat.confirms_iff.mp (writtenBy_iff.mp hw).2.2.2.2.2.2.1 with ⟨hh, -⟩ | ⟨hh, -⟩
    · exact Or.inl hh
    · exact Or.inr hh
  have deadline {l k a p b x} (hw : WrittenBy r l k a p b x) (hk : k ≤ r.2.events.length)
      (hkz : r.2.cutTime k ≤ z) (hr : b.kind = .regular) :
      4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z := by
    obtain ⟨hp, -, -, hb, hs, -⟩ := writtenBy_iff.mp hw
    obtain ⟨-, -, -, ht, _, hR, -⟩ := Family.regular_event hv a hb hr
    have ht' := (AC.regTally_iff.mp hR).1
    change b.time = 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at ht'
    rw [hs] at ht'
    have hz := ht.trans ((cutTime_le hv (Nat.succ_le_of_lt hp) hk).trans hkz)
    push_cast at ht'
    linarith [r.1.ΔAC_pos]
  have comp (hDeadline : 4 * r.1.ΔAC * L.slot + 3 * r.1.ΔAC ≤ z) :=
    sourceLocks_sameSlot_of_netService hv hnc hnet hF hg L n K m hL hK hs hDeadline
  rcases kind hW with hr | ho
  · exact comp (deadline hW hn hnz hr)
  rcases kind hW' with hr | ho'
  · exact comp (hs.symm ▸ deadline hW' hm hmz hr)
  exact optimistic_optimistic_comparable hv hnc hF (honestEmitsOnce_of_run hv) hW hW' ho ho' hs
    hL.slot_ge (jointLock_slot_le_horizon hv (hL.joint_of_fast (hOpt ho)))

/-- Status carry step for the bounded reset family in a drained admissible run. -/
theorem statusCarryStep_of_drained_resetHigh [ep.Stock] (hv : (epbsSystem ep V).Valid r)
    [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) :
    let Q := fun L n =>
      HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n ∧
        n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z
    StatusCarryStep r Q z := by
  intro Q
  have hSrc (L n) (hL : Q L n) := (highSourceLock_iff.mp hL.1).1
  have hσ (L n) (hL : Q L n) := (hSrc L n hL).slot_ge
  have hQh (L n) (hL : Q L n) := (highSourceLock_iff.mp hL.1).2
  have hQz (L n) (hL : Q L n) := hL.2.2
  have hΔ := r.1.ΔAC_pos
  have hgσ : g ≤ 4 * r.1.ΔAC * ((g / (4 * r.1.ΔAC)).toNat + 2 : Nat) :=
    (g_lt_slot_start g _ (by positivity)).le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ _) (by positivity))
  have hg (L n) (hL : Q L n) : g ≤ 4 * r.1.ΔAC * L.slot :=
    hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hσ L n hL) (by positivity))
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g _ (by positivity))
  have hF' := committeeHonestHalf_low hv hD hF
  have hF₂ := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  have hS : RefinedSameSlot r Q := refinedSameSlot_iff.mpr fun L n K m hL hK hs =>
    boundedSource_sameSlot hv hnc hD.2.2.2.1.1 hF₂ hgσ (hSrc L n hL) (hSrc K m hK)
      hL.2.1 hK.2.1 hL.2.2 hK.2.2 hs
  have hCount L n (hL : Q L n) := boundedHighSource_counted hv hnc hD hF₂ hL.1 hL.2.1 hL.2.2
  have hC : RefinedCountedBefore r Q := refinedCountedBefore_iff.mpr fun L n hL => by
    obtain ⟨hP, a, j, hj, ha, hs, hx, -⟩ := hCount L n hL
    exact ⟨hP, a, j, hj, ha, hs, hx⟩
  have hCH : CountedHonest r Q := countedHonest_iff.mpr fun L n hL => by
    obtain ⟨⟨P, hP, hPr⟩, a, j, hj, ha, hs, ⟨F, -, hx⟩, hh⟩ := hCount L n hL
    have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
    obtain ⟨T, hT, hTr, hPT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hP
      (i := L.target.status) (y := a.target) (by rw [hPr]; exact hx)
    exact ⟨a, j, hj, ha, hs, ballotAbove_iff.mpr ⟨P, hP, hPr, T, hT, hTr, hPT⟩, hh⟩
  have hBA := ballotAbove_of_boundedHighSource hv hnc hD
  have hDom := statusDomainInput_of_drained_by hv hnc hD hAdm hC hCH hS
    (attSourcedByLockBy_resetHigh hv hnc hD hF) hQh hg hQz hBA
  have hSlow : SlowFirstRead r Q z := by
    apply slowFirstRead_iff.mpr
    intro L n hL hf _ _ _ _ _ _ _ _ _ _
    obtain ⟨w, i, R, x, hiz, hRead, hPath⟩ :=
      slowSource_regularRead_by hv (hSrc L n hL) (hQz L n hL) hf
    obtain ⟨X, hX, hXr, -⟩ := regularRead_beacon hv hnc hRead
    obtain ⟨hi, hw, -⟩ := regularRead_iff.mp hRead
    exact ⟨w, i, R, x, X, hRead, hiz, hPath, store_subset_honestBlocks hv hi hw hX, hXr⟩
  have hFast := statusFirstCountFast_of_writers_drained hv hnc hD hgσ hσ (fun _ _ hL => hL.2)
    (fun L n hL hf => by
      obtain ⟨v, j, q, x, hW, -, hFW⟩ := jointLock_writer_fast hv ((hSrc L n hL).joint_of_fast hf)
      exact ⟨v, j, q, x, hW, hFW⟩)
  have hH1 : 1 ≤ resetHeight r g := by
    obtain ⟨⟨y, i, _, hy, -⟩, -⟩ := hD.2.2.2.1.2.1
    have hy' : r.2.point.HonestAt y (resetCut r g) :=
      fun hf => hy (r.2.point.faultyAt_mono (le_max_left _ (evtTime r i)) hf)
    exact Nat.one_le_of_lt ((ProtocolBlocks.hj_lt_hmax_of_reachable (reachable_atCut y _)).trans_le
      (hmax_at_resetCut_le_resetHeight hy'))
  have hFirst := statusFirstCover_of_count
    (statusFirstCount_of_parts hv hnc hD hg hH1 hQh hSlow hFast)
  have hLater := statusCoverLater_iff.mpr (statusCoverLater_of_drained hv hnc hD hg hQz hBA)
  have hFin := statusFinalCase_of_resetFast_carry hv hnc hD hD.2.2.1.2.1.1 hF hQh
    (fun _ _ => boundedHighSource_of_resetFast) hC hS hQz hBA
  have hConf := statusConfirmNoSplit_of_support hv hnc hC hQz hBA
    (statusEventSupport_of_quorum hv hF' (fun L n hL => by have := hσ L n hL; omega)
      (honestEmitsOnce_of_run hv) optimisticQuorum_of_run)
  have hN := statusLockNoSplit_of_sources_by_comp hv hnc hC hS
    (statusCutSourceBy_resetHigh hv hnc heldBelow_resetHeight) hQz hBA
    (fun L n hL c j hc hjz hlt l h₀ hHeld hLive hs a i hi ha has => by
        by_cases hf : L.fast = false
        · exact Or.inl (slowSource_comparable_with_live_olderLock hv hnc hD
            (highSourceLock_iff.mp hL.1).1 hf hc hjz hlt hs.le hHeld hLive (hg l j h₀))
        · have hiz :=
            (cutTime_le hv (Nat.succ_le_succ hi.le) (emittedAt_lt_length hv hc)).trans hjz
          exact Or.inr (hBA l j h₀ (hQz l j h₀) a i ha hiz (has ▸ hs))) hConf
  refine statusCarryStep_of_cast hv hnc (castFrameStore_of_run hv) hC
    (honestTargetSlot_of_run hv hnc) hFin (statusCast_of_parts
    (statusWalkInput_of_good
      (statusAnchorGood_of_locks hv (castLockProvenance_of_valid hv) hN) hDom)
    (statusCoverInput_of_first_later hFirst hLater)
    (statusReadyInput_of_lineSampled (statusLineSampled_of_drained_cast hv hnc hD hC hg)
      (statusFullRetained_of_drained hv hnc hD hAdm hC hg)))

/-- Pairwise status carry for the bounded reset family. -/
theorem statusCarried_of_drained_resetHigh [ep.Stock] (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) :
    let Q := fun L n =>
      HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n ∧
        n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z
    StatusCarried r Q z :=
  statusCarried_of_step (statusCarryStep_of_drained_resetHigh hv hnc hD hAdm)

end Consensus.EpbsGoldilocks

end
