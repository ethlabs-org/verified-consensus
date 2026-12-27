module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # The reset height as a parameter

The reset proofs use three facts about a height `h` (`ResetBound`), and serve every height that has
them:

* `resetHeight`, in the trusted statements, reads the nodes honest at the reset cut. The stock rule
  gives it the facts from its count over the whole run (`resetBound_resetHeight`, in `Shares`).
* `heldHeight` reads every node by the cut while it was honest. Any quorum rule gives it the facts
  (`resetBound_heldHeight`, in `HeldHeight`).

`IsResetAt` and `ResetPremisesAt` are the trusted premises with `h` for the height. At `resetHeight`
they are the trusted ones by definition. -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Every certificate above `h` has a row that its signer signed after the reset cut, while
honest**, in the store of every reader honest at a time `t ≤ b` after its events. -/
def LateRows (r : (epbsSystem ep V).Run) (g : Time) (h : Nat) (b : Time) : Prop :=
  ∀ y n t, n ≤ r.2.events.length → 0 ≤ t → t ≤ b → (∀ k < n, evtTime r k ≤ t) →
    r.2.point.HonestAt y t → (Reads.atCut r y n).node.fg.CertRows fun a => h < a.h →
      ∃ j < n, SignAt r (r.2.key a.val) j a ∧ r.2.point.HonestAt (r.2.key a.val) (evtTime r j) ∧
        resetCut r g < evtTime r j

theorem lateRows_iff {r : (epbsSystem ep V).Run} {g : Time} {h : Nat} {b : Time} :
    LateRows r g h b ↔ ∀ y n t, n ≤ r.2.events.length → 0 ≤ t → t ≤ b →
      (∀ k < n, evtTime r k ≤ t) → r.2.point.HonestAt y t →
      (Reads.atCut r y n).node.fg.CertRows fun a => h < a.h →
        ∃ j < n, SignAt r (r.2.key a.val) j a ∧
          r.2.point.HonestAt (r.2.key a.val) (evtTime r j) ∧ resetCut r g < evtTime r j := by rfl

/-- **A node honest at the reset cut had at most `h` there.** -/
def HeldBelow (r : (epbsSystem ep V).Run) (g : Time) (h : Nat) : Prop :=
  ∀ x, r.2.point.HonestAt x (resetCut r g) →
    (Reads.atCut r x (((epbsSystem ep V).trace r).endCut (resetCut r g))).node.fg.hmax ≤ h

theorem heldBelow_iff {r : (epbsSystem ep V).Run} {g : Time} {h : Nat} : HeldBelow r g h ↔
    ∀ x, r.2.point.HonestAt x (resetCut r g) →
      (Reads.atCut r x (((epbsSystem ep V).trace r).endCut (resetCut r g))).node.fg.hmax ≤ h := by
  rfl

/-- **What the reset proofs use of a height `h`**, through the time `b`. -/
structure ResetBound (r : (epbsSystem ep V).Run) (g : Time) (h : Nat) (b : Time) : Prop where
  rows : LateRows r g h b
  /-- Some node had `h_max = h` at a time by the reset cut, while it was honest. -/
  attained : ∃ x t, 0 ≤ t ∧ t ≤ resetCut r g ∧ r.2.point.HonestAt x t ∧
    (Reads.atCut r x (((epbsSystem ep V).trace r).endCut t)).node.fg.hmax = h
  held : HeldBelow r g h

/-- `IsReset` with `h` for the reset height. -/
structure IsResetAt (r : (epbsSystem ep V).Run) (g : Time) (h : Nat) (a : Time) : Prop where
  signed : ∃ y k att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r k)) ∧ SignAt r y k att ∧
    att.h = h + 1 ∧ evtTime r k = a
  first : ∀ y k att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r k)) → SignAt r y k att →
    att.h = h + 1 → a ≤ evtTime r k

/-- **A start for the floors after the reset**: a time `a` after the reset cut, with the reset at
most `k` slots after it and by `z`. A slow lock written just after the reset has its window from
before the reset. The window has to start after the reset cut, not after the reset. So the floors
count from `a`, up to `k` slots earlier than the reset. -/
structure ResetWithin (r : (epbsSystem ep V).Run) (g : Time) (h : Nat) (a z : Time) : Prop where
  cut_lt : resetCut r g < a
  reset : ∃ t, IsResetAt r g h t ∧ t ≤ a + 4 * r.1.ΔAC * ep.k ∧ t ≤ z

/-- `ResetPremisesUpTo` with `h` for the reset height and a start `a` in place of the reset. -/
structure ResetPremisesAt (r : (epbsSystem ep V).Run) (g : Time) (h : Nat) (a z : Time) :
    Prop where
  net : NetService r g z
  start : ResetWithin r g h a z
  le : a ≤ z
  event : ∃ k < r.2.events.length, resetCut r g < evtTime r k ∧ evtTime r k ≤ z
  catchUp : CatchRun r g (2*r.1.ΔAC)
  restart : ∀ y k, r.2.point.HonestAt y (evtTime r k) → RestartAt r y k → evtTime r k ≤ z →
    evtTime r k ≤ max g 0

variable {r : (epbsSystem ep V).Run} {g : Time} {h : Nat}

/-- The trusted reset is the reset at the trusted height. -/
theorem isReset_iff {a : Time} : IsReset r g a ↔ IsResetAt r g (resetHeight r g) a :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The trusted reset premises give the premises at the trusted height, with the reset itself as the
start. -/
theorem ResetPremisesAt.of_upTo {a z : Time} (ha : resetCut r g < a)
    (hp : ResetPremisesUpTo ep r g a z) : ResetPremisesAt r g (resetHeight r g) a z :=
  have ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  ⟨h1, ⟨ha, a, isReset_iff.1 h2, le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by decide) r.1.ΔAC_pos.le) (Int.natCast_nonneg _)), h3⟩, h3, h4, h5, h6⟩

set_option linter.unusedSectionVars false in
/-- A time at most `k` slots after `a` is in a slot at most `k` after `a`'s. -/
theorem slot_le_of_within {a t : Time} (ha : 0 ≤ a) (ht : t ≤ a + 4 * r.1.ΔAC * ep.k) :
    (t / (4 * r.1.ΔAC)).toNat ≤ (a / (4 * r.1.ΔAC)).toNat + ep.k := by
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith [r.1.ΔAC_pos]
  have h := Int.ediv_le_ediv hL ht
  rw [Int.add_mul_ediv_left _ _ hL.ne'] at h
  refine Int.toNat_le.mpr (h.trans_eq ?_)
  rw [Nat.cast_add, Int.toNat_of_nonneg (Int.ediv_nonneg ha hL.le)]

/-- A time at most `k` slots after `a` is before the drain slot of `a`. -/
theorem lt_drain_of_within {a t : Time} (ha : 0 ≤ a) (ht : t ≤ a + 4 * r.1.ΔAC * ep.k) :
    t < slotStart r (drainTime ep r a) := by
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith [r.1.ΔAC_pos]
  have h1 := Int.lt_ediv_add_one_mul_self a hL
  have h2 := Int.toNat_of_nonneg (Int.ediv_nonneg ha hL.le)
  have h3 : (4 * r.1.ΔAC) * ((a / (4 * r.1.ΔAC)).toNat + 1 + ep.k : Time) ≤
      4 * r.1.ΔAC * (((a / (4 * r.1.ΔAC)).toNat + 2 * ep.k + 5 : Nat) : Time) :=
    mul_le_mul_of_nonneg_left (by push_cast; linarith only [Int.natCast_nonneg ep.k]) hL.le
  rw [h2] at h3
  change t < 4 * r.1.ΔAC * (((a / (4 * r.1.ΔAC)).toNat + 2 * ep.k + 5 : Nat) : Time)
  linarith

/-- A start `k` slots after the first good slot is itself good, and so is the slot `k` before it:
the slow window of a lock from the start on is after the GST. -/
theorem warm_start {s₀ : Nat} (hg : max g 0 + 4 * r.1.ΔAC + 4 * r.1.ΔAC * ep.k ≤ slotStart r s₀) :
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ ∧ ep.k ≤ s₀ ∧
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r (s₀ - ep.k) := by
  have hΔ : 0 < 4 * r.1.ΔAC := by linarith [r.1.ΔAC_pos]
  have hk : 0 ≤ 4 * r.1.ΔAC * (ep.k : Time) := mul_nonneg hΔ.le (Int.natCast_nonneg _)
  have hle : ep.k ≤ s₀ := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h.le) hΔ.le
    unfold slotStart at hg
    linarith [le_max_right g 0]
  refine ⟨by linarith, hle, ?_⟩
  unfold slotStart at hg ⊢
  rw [Nat.cast_sub hle, mul_sub]
  linarith

theorem resetCut_nonneg : 0 ≤ resetCut r g :=
  mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (Int.natCast_nonneg _)

/-- The snapshot cut is at most three slots after GST. -/
theorem resetCut_bounds (g : Time) :
    max g 0 ≤ resetCut r g ∧ resetCut r g ≤ max g 0 + 12 * r.1.ΔAC := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith only [hΔ]
  have hq : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right g 0) hL.le
  have hmod := Int.emod_lt_of_pos (max g 0) hL
  have hmod₀ := Int.emod_nonneg (max g 0) hL.ne'
  have hdiv := Int.emod_add_mul_ediv (max g 0) (4 * r.1.ΔAC)
  change max g 0 ≤ 4 * r.1.ΔAC * (((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) ∧
    4 * r.1.ΔAC * (((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) ≤
      max g 0 + 12 * r.1.ΔAC
  push_cast
  rw [Int.toNat_of_nonneg hq]
  constructor <;> nlinarith only [hΔ, hmod, hmod₀, hdiv]

/-- **The greatest `h_max` that a node had by the reset cut while it was honest.** A node that turns
faulty before the cut counts with what it held before. -/
noncomputable def heldHeight (r : (epbsSystem ep V).Run) (g : Time) : Nat :=
  sSup {h | ∃ y t, 0 ≤ t ∧ t ≤ resetCut r g ∧ r.2.point.HonestAt y t ∧
    (Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)).node.fg.hmax = h}

private theorem bddAbove_heldHeight : BddAbove {h | ∃ y t, 0 ≤ t ∧ t ≤ resetCut r g ∧
    r.2.point.HonestAt y t ∧
    (Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)).node.fg.hmax = h} := by
  refine (((Set.finite_univ (α := V)).prod (Set.finite_Iic r.2.events.length)).image
    fun p => (Reads.atCut r p.1 p.2).node.fg.hmax).bddAbove.mono ?_
  rintro _ ⟨y, t, -, -, -, rfl⟩
  exact ⟨(y, _), ⟨Set.mem_univ _, Nat.findGreatest_le _⟩, rfl⟩

theorem hmax_le_heldHeight {t : Time} {y : V} {i : Nat} (h0 : 0 ≤ t) (ht : t ≤ resetCut r g)
    (hi : i ≤ ((epbsSystem ep V).trace r).endCut t) (hy : r.2.point.HonestAt y t) :
    (Reads.atCut r y i).node.fg.hmax ≤ heldHeight r g :=
  (hmax_mono_atCut y hi).trans (le_csSup bddAbove_heldHeight ⟨y, t, h0, ht, hy, rfl⟩)

/-- The held height is attained once some node is honest at the reset cut. -/
theorem heldHeight_attained (hne : ∃ v, r.2.point.HonestAt v (resetCut r g)) :
    ∃ x t, 0 ≤ t ∧ t ≤ resetCut r g ∧ r.2.point.HonestAt x t ∧
      (Reads.atCut r x (((epbsSystem ep V).trace r).endCut t)).node.fg.hmax = heldHeight r g := by
  obtain ⟨v, hv⟩ := hne
  have hn : Set.Nonempty {h | ∃ y t, 0 ≤ t ∧ t ≤ resetCut r g ∧ r.2.point.HonestAt y t ∧
      (Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)).node.fg.hmax = h} :=
    ⟨_, v, _, resetCut_nonneg, le_rfl, hv, rfl⟩
  exact Nat.sSup_mem hn bddAbove_heldHeight

namespace HeldBelow

/-- **A block that a node honest at the reset cut held by then is at most `h`.** -/
theorem height_le (hB : HeldBelow r g h) {w : V} (hw : r.2.point.HonestAt w (resetCut r g))
    {i : Nat} (hi : i ≤ r.2.events.length) (ht : r.2.cutTime i ≤ resetCut r g)
    {W : Beacon (Fintype.card V)} (hW : W ∈ (Reads.atCut r w i).node.fg.tree) :
    ((Reads.atCut r w i).node.fg.σ W.root).h ≤ h :=
  ((Goldilocks.Store.cache_invariants _ _ _ _ (reachable_atCut w i)).2.2.2.2.1 W hW).trans
    ((hmax_mono_atCut w (Nat.le_findGreatest hi ht)).trans (heldBelow_iff.1 hB w hw))

/-- **A block above `h`, held by a node honest at the reset cut, is held only after it.** -/
theorem cut_lt_of_high (hB : HeldBelow r g h) {w : V}
    (hw : r.2.point.HonestAt w (resetCut r g)) {i : Nat} (hi : i ≤ r.2.events.length)
    {W : Beacon (Fintype.card V)} (hW : W ∈ (Reads.atCut r w i).node.fg.tree)
    (hh : h < ((Reads.atCut r w i).node.fg.σ W.root).h) : resetCut r g < r.2.cutTime i :=
  lt_of_not_ge fun ht => absurd (hB.height_le hw hi ht hW) (not_le.mpr hh)

end HeldBelow

end Consensus.EpbsGoldilocks

end
