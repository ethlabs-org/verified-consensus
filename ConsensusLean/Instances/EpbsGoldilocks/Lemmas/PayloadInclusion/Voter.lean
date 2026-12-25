module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Choice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The vote of the next slot is for FULL

`tryHead_full`: a HEAD vote of slot `s + 1` that is at or above the block `B` of slot `s` is at or
above `⟨B, FULL⟩`, when the voter has the block, its envelope and an honest YES majority before the
freeze, `B` is a viable head, and the voter's anchor is not on the EMPTY side. This is a statement
about one call: which runs have these inputs is shown elsewhere. -/

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- The payload of `C` is held, and it was received before the deadline of the slot of `t`. -/
def Sampled (A : State sp.n) (t : Time) (C : Beacon sp.n) : Prop :=
  ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
    (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id

/-- **A HEAD vote is at or below the walk's head, and every FULL block at or below it is
sampled**, if this holds of the finalized tip. -/
theorem tryHead_target_sampled (hTree : Φ.tree.Finite) (hF : Φ.F ∈ Φ.tree)
    (hFH : Extends Φ ⟨Φ.F.root, .pending⟩ (walk sp A Φ t false).2.1)
    (hFs : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨Φ.F.root, .pending⟩ → Sampled A t C)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a →
      Extends Φ a.target (walk sp A Φ t false).2.1 ∧
        ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ a.target → Sampled A t C := by
  classical
  unfold tryHead
  dsimp only
  split
  · intro e he; exact (List.not_mem_nil he).elim
  generalize walk sp A Φ t false = w at hFH ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hFH ⊢
  split
  · intro e he; exact (List.not_mem_nil he).elim
  split
  · intro e he; exact (List.not_mem_nil he).elim
  intro e he a ha
  obtain rfl := List.mem_singleton.mp he
  cases ha
  dsimp only
  split
  · rename_i h
    exact ⟨.refl, h⟩
  let ready : Node → Prop := fun x => ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ x → Sampled A t C
  let p := fun x => Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x H ∧ ready x
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree (p := p) ⟨.refl, hFH, hFs⟩
    fun y hy => root_of_extends ⟨Φ.F, hF, rfl⟩ hy.1
  have hpm : p m := Confirmation.deepest_mem hm
  change Extends Φ ((Confirmation.deepest Φ p).getD _) H ∧
    ready ((Confirmation.deepest Φ p).getD _)
  rw [hm]
  exact hpm.2

/-- What a merge adds to the support is of its slot and resolved. -/
private theorem merge_support {n : Nat} {α : Type} (base : Declaration n α) (s : Nat)
    (ds : List (Declaration n α)) (va res : Ballot n α → Prop) {v : Ballot n α}
    (hv : v ∈ (base.merge s ds va res).support) : v ∈ base.support ∨ (v.slot = s ∧ res v) := by
  classical
  unfold Declaration.merge at hv
  induction ds generalizing base with
  | nil => exact Or.inl hv
  | cons d ds ih =>
    rw [List.foldl_cons] at hv
    rcases ih _ hv with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact Or.inl h
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
        exact Or.inr ⟨(Finset.mem_filter.1 (Finset.mem_inter.1 h1).1).2.1, h2⟩
    · exact Or.inr h

/-- A supported vote of the voter's view is of the previous slot and resolved. -/
theorem views_support {v : HeadVote sp.n} (hv : v ∈ (views sp A Φ t false).support)
    (hs : 0 < sp.slot t) : v.slot + 1 = sp.slot t ∧ A.headStamp Φ v < ⊤ := by
  classical
  unfold views at hv
  dsimp only at hv
  split at hv
  · omega
  split at hv
  · exact absurd ‹_› Bool.false_ne_true
  rcases merge_support _ _ _ _ _ hv with h | h
  · unfold State.headView Pool.read at h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at h1
    obtain ⟨⟨w, u⟩, ⟨-, h3, -⟩, rfl⟩ := h1
    exact ⟨by dsimp only at h3 ⊢; omega, h2.trans_le le_top⟩
  · exact ⟨by omega, h.2⟩

/-- What a voter of slot `B.slot + 1` holds about the payload of `B` before the freeze: the block,
an envelope that binds it, and the YES votes of the seats `Y`, more than half of the seats `K` that
have a payload vote in its pool. -/
structure PayloadSeen (sp : ACParams) (A : State sp.n) (t : Time) (B : Beacon sp.n)
    (Y K : Finset (Fin sp.n)) : Prop where
  block : ∃ u < Goldilocks.AC.freeze sp (sp.slot t), (B, u) ∈ A.blocks
  envelope : ∃ P, P.Binds B id ∧ (∃ u < Goldilocks.AC.freeze sp (sp.slot t), (P, u) ∈ A.envelopes) ∧
    ∃ u < Goldilocks.AC.freeze sp (sp.slot t),
      ((⟨P.slot, P.root, P.payload⟩ : SampleObs), u) ∈ A.observations
  more : K.card < 2 * Y.card
  yes : ∀ k ∈ Y, ∃ u < Goldilocks.AC.freeze sp (sp.slot t), (yesBallot B k, u) ∈ A.ptc
  once : ∀ k ∈ Y, ∀ e ∈ A.ptc, e.1.slot = B.slot → e.1.signer = k → e.1 = yesBallot B k
  seats : ∀ e ∈ A.ptc, e.1.slot = B.slot → e.1.signer ∈ K

/-- **The vote of the next slot is for FULL.** -/
theorem tryHead_full (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hrooted : ∀ x : Node, (∃ X ∈ Φ.tree, X.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x)
    {B : Beacon sp.n} (hB : B ∈ Φ.tree) (hs : sp.slot t = B.slot + 1) (hFB : Φ.Anc Φ.F B)
    (hv : B ∈ Φ.viableHeads) {Y K : Finset (Fin sp.n)} (h : PayloadSeen sp A t B Y K)
    (hanchor : ∀ V b, Extends Φ (anchor sp (unlock sp A Φ t V b) Φ t) ⟨B.root, .pending⟩ ∨
      Extends Φ ⟨B.root, .full⟩ (anchor sp (unlock sp A Φ t V b) Φ t))
    {self : Fin sp.n} {e : Em sp} (he : e ∈ (tryHead sp A Φ t self).2) {a : HeadVote sp.n}
    (hm : e.msg = .head a) (habove : Extends Φ ⟨B.root, .pending⟩ a.target) :
    Extends Φ ⟨B.root, .full⟩ a.target := by
  classical
  have hFx := hrooted ⟨B.root, .pending⟩ ⟨B, hB, rfl⟩
  have hFs : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨Φ.F.root, .pending⟩ → Sampled A t C := by
    intro C hC hCF
    exfalso
    obtain ⟨X, hX, hXr, h1⟩ := slot_lt_of_extends_refined hRoot hCF (by simp) hC rfl
    obtain ⟨Y, hY, hYr, h2⟩ := slot_le_of_extends hRoot (hrooted ⟨C.root, .pending⟩ ⟨C, hC, rfl⟩) hF
      rfl
    obtain rfl := hRoot hX hF hXr
    obtain rfl := hRoot hY hC hYr
    rcases h1 with h1 | ⟨-, h1⟩
    · omega
    · exact h1 rfl
  obtain ⟨hTH, hsam⟩ := tryHead_target_sampled hTree hF
    (hrooted _ (walk_root_mem A Φ t hF false)) hFs self e he a hm
  have hΔ := sp.toParams.hΔ
  have hfr : Goldilocks.AC.freeze sp (sp.slot t) < sp.ts (sp.slot t) + sp.Δ := by
    unfold Goldilocks.AC.freeze
    change 4 * sp.Δ * ((sp.slot t : Int) - 1) + 3 * sp.Δ < 4 * sp.Δ * (sp.slot t : Int) + sp.Δ
    linarith
  obtain ⟨P, hPB, ⟨u, hu, hPu⟩, w, hw, hPw⟩ := h.envelope
  have hBs : Sampled A t B := ⟨P, ⟨u, hPu⟩, hPB, w, hw.trans hfr, hPw⟩
  have hedge : Extends Φ ⟨B.root, .pending⟩ ⟨B.root, .full⟩ :=
    .single ⟨B, hB, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩
  -- the walk's head is above FULL
  have hH : Extends Φ ⟨B.root, .full⟩ (walk sp A Φ t false).2.1 := by
    have hend := habove.trans hTH
    unfold walk at hend ⊢
    dsimp only at hend ⊢
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true] at hend ⊢
    have hbm := beacon_mem_of_F (sp := sp) hF
      (anchor sp (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ t)
    have ha := hanchor (views sp A Φ t false) (sp.slot t - 1)
    generalize anchor sp (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ t = a₀ at *
    have hbr : ∃ X ∈ Φ.tree, X.root = a₀.root := by
      rcases ha with ha | ha
      · exact root_of_extends_left ⟨B, hB, rfl⟩ ha
      · exact root_of_extends ⟨B, hB, rfl⟩ ha
    have hba : (⟨(beacon sp Φ a₀).root, a₀.status⟩ : Node) = a₀ := by
      rw [(beacon_spec (sp := sp) Φ hbr).2]
    rcases ha with ha | ha
    swap
    · exact ha.trans (Eq.mp (congrArg (fun x => Extends Φ x _) hba)
        (headWalk_extends _ _ _ _ _ _ _ _ _ _ hbm))
    have hc := headWalk_above_choice hTree hRoot hB _ (beacon sp Φ a₀) hbm a₀.status
      (by rwa [hba]) hend
    have hvotes : ∀ v ∈ (views sp A Φ t false).support, ¬ Extends Φ ⟨B.root, .full⟩ v.target ∧
        ¬ Extends Φ ⟨B.root, .empty⟩ v.target := fun v hv => by
      obtain ⟨h1, h2⟩ := views_support hv (by omega)
      exact ⟨no_support_at_split hRoot hB (by omega) h2 (by simp),
        no_support_at_split hRoot hB (by omega) h2 (by simp)⟩
    have hmaj : directMajority B (splitCount sp A Φ (sp.slot t) false B) := by
      unfold splitCount
      exact yes_majority h.more h.yes h.once h.seats
    rwa [chooses_full hs ?_ ⟨P, ⟨u, hPu⟩, hPB⟩ hvotes hmaj] at hc
    -- FULL is in the domain of the walk
    obtain ⟨ub, hub, hBu⟩ := h.block
    have hblk := stamp_lt_of_entry (ok := fun X : Beacon sp.n => X.root = B.root) hBu rfl hub
    have hstamp : A.targetStamp ⟨B.root, .pending⟩ <
        ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) := by
      unfold State.targetStamp
      dsimp only
      rwa [ite_eq_right (by simp)]
    have hstamp' : A.targetStamp ⟨B.root, .full⟩ <
        ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) := by
      unfold State.targetStamp
      dsimp only
      rw [ite_eq_left rfl]
      exact max_lt hblk (stamp_lt_of_entry (ok := fun p => ∃ X t, (X, t) ∈ A.blocks ∧
        X.root = B.root ∧ p.Binds X id) hPu ⟨B, ub, hBu, rfl, hPB⟩ hu)
    refine ⟨Or.inl ⟨⟨B, ?_, rfl, Or.inr ⟨fun _ => ⟨P, ⟨u, hPu⟩, hPB, w, hPw⟩, Or.inl hv⟩⟩,
      Or.inr (Or.inr (Or.inl (Or.inr trivial)))⟩, Or.inr (Or.inr (Or.inl fun X hX hXs hXB => ?_))⟩
    · split
      · exact ⟨hB, hFB, B, hB, hv, .refl⟩
      · exact ⟨⟨hB, Or.inl hstamp⟩, hFB, B, ⟨hB, Or.inl hstamp⟩, hv, .refl⟩
    · obtain rfl := hRoot hB hX (congrArg Node.root hXB)
      exact Or.inr ⟨⟨_, hBu, rfl, hub⟩, _, hPu, hPB, hu, _, hPw, by
        obtain ⟨-, h1, h2, h3⟩ := hPB
        unfold payloadId
        rw [← h1, ← h2, ← h3]; rfl, hw⟩
  refine tryHead_target_of_walk_le hTree hRoot hF (hFx.trans hedge) hH (fun C hC hCB => ?_) self e
    he a hm
  rcases hCB.cases_tail with h1 | ⟨z, hz, X, hX, hXz, h1 | h1⟩
  · have := congrArg Node.root h1
    exact hRoot hC hB this.symm ▸ hBs
  · obtain ⟨zr, zs⟩ := z
    obtain ⟨h1, h2, -⟩ := h1
    cases h1
    refine hsam C hC (.trans ?_ habove)
    have h3 : X.root = zr := hXz
    have h4 : B.root = X.root := h2
    rwa [h4, h3]
  · cases h1.1

end Consensus.EpbsGoldilocks.AC

end
