module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedStatusFinal
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedAnchor
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ConfWalkDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticCastCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastViewCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The healed carry with every per-cast input discharged

The carry step of the confirmation pseudo-locks in a drained run, from the pending-line walk
domain (`confLineDomain_confLock_of_prior`), the pending anchor (`confAnchorPending_confLock`)
and the cast finality (`fgAtCast_confLock`); the status step from `statusDomainInput_confLock`
and `statusAnchorGood_confLock` on the global beacon carry. The only remaining named input of
the healed readers' agreement is the pre-base tip coverage. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A confirmation pseudo-lock after the base is of a slot above the GST floor. -/
private theorem confLock_slot_floor (hv : (epbsSystem ep V).Valid r) {g z b : Time}
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) {P : Node → Nat → Prop} {l : Lock} {n : Nat}
    (hl : ConfLock r b z P l n) : (g / (4 * r.1.ΔAC)).toNat + 1 ≤ l.slot := by
  have hΔ := r.1.ΔAC_pos
  have hm : max g 0 + 4 * r.1.ΔAC < 4 * r.1.ΔAC * l.slot := by
    linarith [confLock_base_lt hv hl]
  have h4 : (0 : Time) < 4 * r.1.ΔAC := by positivity
  have hq0 : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right _ _) h4.le
  have hfl : 4 * r.1.ΔAC * (max g 0 / (4 * r.1.ΔAC)) ≤ max g 0 := Int.mul_ediv_self_le h4.ne'
  have heq : ((g / (4 * r.1.ΔAC)).toNat : Int) = max g 0 / (4 * r.1.ΔAC) := by
    rw [← toNat_max_ediv g _ h4, Int.toNat_of_nonneg hq0]
  by_contra! hlt
  have hle : (l.slot : Int) ≤ ((g / (4 * r.1.ΔAC)).toNat : Int) := by exact_mod_cast (by omega)
  rw [heq] at hle
  nlinarith

set_option backward.isDefEq.respectTransparency false in
/-- **The carry step of the confirmation pseudo-locks in a drained run**, with no named input: the
majority-cover argument, with the walk domain on the pending line
(`confLineDomain_confLock_of_prior`), the anchor against the pending root
(`confAnchorPending_confLock`), the cast finality (`fgAtCast_confLock`) and the majority cover
(`majorityCastCover_confLock`). -/
theorem lockCarryCore_confLock_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedFrom r g rh aR u z)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b + 1) :
    LockCarryCore r z (ConfLock r b z fun _ _ => True) := by
  have hΔ := r.1.ΔAC_pos
  set σ := (g / (4 * r.1.ΔAC)).toNat + 1
  have hF := committeeHonestHalf_of_healthy_gst hv hD.healthy (g_le_ts_of_floor hΔ (le_refl σ))
  have hC := majorityCastCover_confLock (P := fun _ _ => True) hv hnc hD.reset.net hD.le_horizon
    hD.healthy hF
    (fun l n hl => confLock_slot_floor hv hb hl) (fun l n hl => confLock_gst_le hv hb hl)
  have hFG := fgAtCast_confLock hv hnc hD hb hbu
  refine lockCarryCore_iff.mpr fun l n hl P hP hPr a j ha hjz hlt hlines hprior =>
    lockCarry_of_cover_gen hv hnc (fun _ => True) hFG (confWalkDomainPending_iff.mpr
      fun _ _ hl _ _ _ _ _ ha hjz hlt _ hprior _ hq hqa _ _ hqd _ hFx hxl =>
        confLineDomain_confLock_of_prior hv hnc hD hb hbu hl ha hjz hlt hprior hq hqa hqd hFx hxl)
      (fun _ _ hl _ _ _ _ _ ha hjz hlt _ hprior _ q hq hqa _ _ hqd hFl => by
        obtain ⟨-, -, -, -, -, -, hF, -⟩ := castFrame_facts hv hq hqa
        exact confAnchorPending_confLock hv hnc hD hb hbu hl ha hjz hlt hprior hq hqa hqd
          (extends_tip_mem (y := ⟨_, .pending⟩) hFl ⟨_, hF, rfl⟩))
      hC l n hl P hP hPr a j ha hjz hlt hlines hprior trivial

/-- **`CarriedOn` from the base `b` in a drained run, with no named input**: the carry step
`lockCarryCore_confLock_drained`; the status step from the global beacon carry
(`ballotAbove_of_joint_sources`) through `statusDomainInput_confLock` and
`statusAnchorGood_confLock`, with `statusFinalCase_confLock`. -/
theorem carriedOn_confLock_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedFrom r g rh aR u z)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b + 1) :
    CarriedOn r g rh z b z fun _ _ => True := by
  have hΔ := r.1.ΔAC_pos
  set σ := (g / (4 * r.1.ΔAC)).toNat + 1
  have hnet : NetService r g z := hD.reset.net
  have hzH : z ≤ r.2.horizon := hD.le_horizon
  have hH := hD.healthy
  have hF := committeeHonestHalf_of_healthy_gst hv hH (g_le_ts_of_floor hΔ (le_refl σ))
  have hσ : ∀ l n, ConfLock r b z (fun _ _ => True) l n → σ ≤ l.slot :=
    fun l n hl => confLock_slot_floor hv hb hl
  have hQg : ∀ l n, ConfLock r b z (fun _ _ => True) l n → g ≤ 4 * r.1.ΔAC * l.slot :=
    fun l n hl => confLock_gst_le hv hb hl
  obtain ⟨hC₀, -, hS⟩ := confLock_jointInputs hv hnc hD hb fun _ _ => True
  have hK := lockCarryCore_confLock_drained hv hnc hD hb hbu
  have hC := refinedCountedBefore_confLock hv hnc hD hb (P := fun _ _ => True)
  have hQz : ∀ l n, ConfLock r b z (fun _ _ => True) l n → r.2.cutTime n ≤ z := by
    intro l n hl
    obtain ⟨v, e, p, rfl, -, -, hez, -⟩ := confLock_iff.mp hl
    exact hez
  have hBA := ballotAbove_of_joint_sources hv hnc (headRelay_of_drained hv hD) hC₀ hQg hS
    (resolvedRelay_of_drained hv hnc hD) (lockLineSampled_of_drained hv hD _) hK
  have hSt : StatusCarryStep r (ConfLock r b z fun _ _ => True) z :=
    statusCarryStep_of_cast hv hnc (castFrameStore_of_run hv) hC (honestTargetSlot_of_run hv hnc)
      (statusFinalCase_confLock hv hnc hD hb hbu)
      (statusCast_of_parts
        (statusWalkInput_of_good (statusAnchorGood_confLock hv hnc hD hb hbu hBA)
          (statusDomainInput_confLock hv hnc hD hb hbu hBA))
        (statusCoverInput_of_first_later
          (statusFirstCover_confLock hv hnc hnet hzH hH hF hσ hQg)
          (statusCoverLater_iff.mpr (statusCoverLater_of_drained hv hnc hD hQg hQz
            (fun l n hl _ => hBA l n hl))))
        (statusReadyInput_of_lineSampled (statusLineSampled_of_drained_cast hv hnc hD hC hQg)
          (statusFullRetained_of_drained hv hnc hD hC hQg)))
  exact carriedOn_of_laterCarry hv hnc hD hb (laterCarry_of_steps hv hnc hD hb hK hSt)

/-- **The healed readers agree in a drained run**, with the walk domain and the anchor discharged:
for a base `b ≤ d ≤ z` after the drain slot (`4Δu ≤ b`) with `max g 0 + 10Δ ≤ b`, the only named
input is the pre-base tip coverage. -/
theorem healedReads_compatible_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b d : Time} {u : Nat}
    (hD : DrainedFrom r g rh aR u z)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbu : 4 * r.1.ΔAC * u ≤ b + 1) (hbd : b ≤ d) (hdz : d ≤ z)
    (hPre : PreBaseTipCovered r g rh b z d fun _ _ => True) {y w : V} {j k : Nat}
    (hyj : ReadyCut r y j) (hwk : ReadyCut r w k) (hj : d < r.2.cutTime j)
    (hk : d < r.2.cutTime k) (hjz : r.2.cutTime j ≤ z) (hkz : r.2.cutTime k ≤ z) :
    CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k) := by
  have hCO := carriedOn_confLock_drained hv hnc hD hb hbu
  exact confirmedReads_compatible_of_healedQ hv hnc hD (effStatusCarried_of_drained hv hnc hD)
    (confirmationCarried_iff.mpr (hCO.mono hbd le_rfl))
    (hCO.mono le_rfl hdz)
    (sameSlotConfirmationsComparable_of_drained hv hnc hD
      (by linarith [le_max_left g 0, r.1.ΔAC_pos]) _)
    (fun _ _ _ _ _ _ _ _ _ => trivial) hPre hyj hwk hj hk hjz hkz

end Consensus.EpbsGoldilocks

end
