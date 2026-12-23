module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFirstCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastViewCover
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The status step of the written locks, without a seed

`StatusCarryStepIH` over the written locks of floor `σ` (`WrittenAny r σ z`), assembled per cast as
in a seeded window, for any family `Q` of them. The floor facts are those of the window
(`windowFloor_at`), the finalized case and the walk domain are unconditional in a frame window
(`statusFinalCase_warmFloor`, `statusDomainInput_warmFloor`), the readiness is derived from service
(`statusReadyInput_writtenAny`) and the cover from the counted ballot; the step takes only the
anchor input with the induction hypothesis (`StatusAnchorInputIH`). -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The status step of a family of written locks at a warm floor of a frame window** (for any
family `Q` inside `WrittenAny`, such as the written locks with held provenance for slow
members). -/
theorem statusCarryStepIH_of_writtenAny_warm {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {Q : Lock → Nat → Prop}
    (hQ : ∀ l n, Q l n → WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n)
    (hA : StatusAnchorInputIH r Q (slotStart r N + 2 * r.1.ΔAC)) :
    StatusCarryStepIH r Q (slotStart r N + 2 * r.1.ΔAC) := by
  have hv := hh.clean.1
  have hnc := hh.clean.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  set z := slotStart r N + 2 * r.1.ΔAC with hzdef
  set σ := s₀ + ep.k with hσdef
  rw [statusCarryStepIH_iff]
  intro L n hLQ hst c j hc hjz hlt hab P hP hPr hroots hprev hnode hprior
  have hL := hQ L n hLQ
  have : Nonempty V := ⟨r.2.key c.signer⟩
  obtain ⟨hσ1, hgσ, -, hCH⟩ := windowFloor_at (σ := σ) hh hg (Nat.le_add_right s₀ ep.k)
  have hC : RefinedCountedBefore r Q :=
    refinedCountedBefore_iff.mpr fun l n hl => by
      obtain ⟨hR, a, j, hj, ha, has, hla, -⟩ :=
        writtenAny_counted hv hnc hnet hb hh.healthy hCH hσ1 hgσ (hQ l n hl)
      exact ⟨hR, a, j, hj, ha, has, hla⟩
  have hReady : StatusReadyInput r Q z := by
    have h := statusReadyInput_writtenAny hh hnet hb hCH hσ1 hgσ
    rw [statusReadyInput_iff] at h ⊢
    exact fun L n hL => h L n (hQ L n hL)
  -- the finalized case and the walk domain, from the window
  have hFin : StatusFinalCase r Q z :=
    statusFinalCase_iff.mpr fun L n hL hst c j hc hjz hlt hab _ q hq hqe =>
      statusFinalCase_warmFloor hh hnet hb hW hg (hQ L n hL) hst hc hjz hlt hab hq hqe
  have hD : StatusDomainInput r Q z :=
    statusDomainInput_iff.mpr fun L n hL hst c j hc hjz hlt _ _ q hq hqe hroot a d hd =>
      statusDomainInput_warmFloor hh hnet hb hW hg (hQ L n hL) hst hc hjz hlt hq hqe hroot hd
  -- the cover at the cast, over the family
  have hCover : ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
        (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
          Extends q.frame L.target v.target) ∧
        K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
          2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩ := by
    by_cases h1 : c.slot = L.slot + 1
    · exact statusFirstCover_iff.mp
        (statusFirstCover_writtenAny hv hnc hnet hb hh.healthy hCH hσ1 hgσ) L n hL hst c j hc hjz
        h1 hab
    · have hgL : g ≤ 4 * r.1.ΔAC * L.slot :=
        hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show σ - 1 ≤ L.slot by
          have := hL.2.1; omega)) (by linarith only [hΔ]))
      exact statusCoverLater_of_prior hv hnc hh.healthy hnet hb hLQ hgL hst hc hjz (by omega) hprev
        hprior
  exact statusCarry_at_cast_of_parts hv hnc (castFrameStore_of_run hv) hC
    (honestTargetSlot_of_run hv hnc) hFin hD hReady hLQ hst hc hjz hlt hab hprior
    (statusAnchorInputIH_iff.mp hA L n hLQ hst c j hc hjz hlt hab P hP hPr hroots hprev hnode
      hprior) hCover

end Consensus.EpbsGoldilocks

end
