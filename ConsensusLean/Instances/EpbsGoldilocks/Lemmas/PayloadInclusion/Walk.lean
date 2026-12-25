module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWildcardCover
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability

public section

/-! # The payload committee's walk ends at the block of its slot

Two delays into a slot, a payload committee member runs the head walk with the HEAD votes of the
current slot. When a majority of these votes is for the block `B` of the slot, nothing competes with
`B` on the member's locks, and the path to `B` is in the walk's domain, the walk ends at `B`
(`ptcWalk_beacon`). The regular update that comes just before it in the same tick writes only locks
at or below its own result (`regular_locks`). -/

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- A refined path from a beacon stays at its root or reaches a beacon of a later slot. -/
theorem extends_root_or_later (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {B : Beacon sp.n} (hB : B ∈ Φ.tree) {st : Status} {y : Node}
    (h : Extends Φ ⟨B.root, st⟩ y) :
    y.root = B.root ∨ ∃ D ∈ Φ.tree, D.root = y.root ∧ B.slot < D.slot := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ e ih =>
    obtain ⟨X, hX, hXr, ⟨-, hy, -⟩ | ⟨-, C, hC, hCr, hbind⟩⟩ := e
    · rcases ih with ih | ⟨D, hD, hDr, hlt⟩
      · exact Or.inl (hy.trans (hXr.trans ih))
      · exact Or.inr ⟨D, hD, hDr.trans (hXr.symm.trans hy.symm), hlt⟩
    · refine Or.inr ⟨C, hC, hCr, ?_⟩
      rcases ih with ih | ⟨D, hD, hDr, hlt⟩
      · obtain rfl := hRoot hX hB (hXr.trans ih)
        exact hbind.2.1
      · obtain rfl := hRoot hX hD (hXr.trans hDr.symm)
        exact hlt.trans hbind.2.1

/-- **The locks after a regular update** are locks from before it, or at or below its result. -/
theorem regular_locks {s : Nat} {l : Lock} (hl : l ∈ (regular sp A Φ t s).locks) :
    l ∈ A.locks ∨ l ∈ live sp A Φ t ∨
      ∃ x, Confirmation.getConfirmation Φ s
          { A.headView Φ s ⊤ with
            support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support } = some x ∧
        Extends Φ l.target x := by
  classical
  unfold regular at hl
  dsimp only at hl
  split at hl
  · exact Or.inl hl
  · rename_i x hx
    rcases List.mem_append.mp hl with hl | hl
    swap
    · exact Or.inr (Or.inl hl)
    refine Or.inr (Or.inr ⟨x, hx, ?_⟩)
    rcases List.mem_append.mp hl with hl | hl <;>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hl) <;>
      exact (Confirmation.deepest_spec hy).1.1.2.2.1

/-- **The payload committee's walk ends at the block of the slot.** -/
theorem ptcWalk_beacon (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {B : Beacon sp.n} (hB : B ∈ Φ.tree) (hBs : B.slot = sp.slot t)
    (hslot : ∀ X ∈ Φ.tree, X.slot ≤ sp.slot t)
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨B.root, .pending⟩)
    (hlocks : ∀ l ∈ A.locks, sp.slot t ≤ l.expiry → (∃ X ∈ Φ.tree, X.root = l.target.root) →
      Extends Φ ⟨B.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨B.root, .pending⟩)
    (hdom : ∀ x, Extends Φ x ⟨B.root, .pending⟩ → domain sp A Φ Φ.tree x)
    {W : Declaration sp.n Node} (hW : A.headView Φ (sp.slot t) ⊤ = W)
    (Hs : Finset (Fin sp.n)) (hHs : Hs ⊆ W.participants)
    (hmaj : (W.participants \ Hs).card < Hs.card)
    (hvote : ∀ i ∈ Hs, ∃ v ∈ W.held, v.signer = i ∧ (∀ v' ∈ W.held, v'.signer = i → v' = v) ∧
      v ∈ W.support ∧ Extends Φ ⟨B.root, .pending⟩ v.target) :
    (walk sp A Φ t false true).2.2.head = B := by
  classical
  subst hW
  let b : Node := ⟨B.root, .pending⟩
  let W := A.headView Φ (sp.slot t) ⊤
  let a := anchor sp (unlock sp A Φ t W (sp.slot t)) Φ t
  let dom : Node → Prop := fun x =>
    ((domain sp A Φ Φ.tree x ∧ (True ∨ x.status ≠ .full ∨
      A.targetStamp x < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
      ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ x ⟨C.root, .pending⟩)) ∨
      (x.root = a.root ∧ x.status ≠ .pending ∧
        beacon sp Φ a ∉ Φ.viableTree Φ.tree ∧ domain sp A Φ Φ.tree x)) ∧
      True
  have hdom' : ∀ x, domain sp A Φ Φ.tree x → dom x := fun x hx =>
    ⟨Or.inl ⟨hx, Or.inl trivial⟩, trivial⟩
  let H := (walk sp A Φ t false true).2.1
  have ha : ∃ X ∈ Φ.tree, X.root = a.root := anchor_root hF
  obtain ⟨haT, har⟩ := beacon_spec (sp := sp) ha
  have hbH : Extends Φ b H := by
    have hH : H = headWalk Φ a (sp.slot t) (views sp A Φ t false)
        (splitCount sp A Φ (sp.slot t) false) W dom A.holds id Φ.tree.ncard
        (beacon sp Φ a) a.status := by
      simp [H, walk, W, a, dom]
    have he : (⟨(beacon sp Φ a).root, a.status⟩ : Node) = a := by rw [har]
    rw [hH]
    rcases anchor_unlock_comparable (sp := sp) (t := t) hRoot hFb hlocks W (sp.slot t) with h | h
    · refine h.trans ?_
      have := headWalk_extends a (sp.slot t) (views sp A Φ t false) W
        (splitCount sp A Φ (sp.slot t) false) dom A.holds Φ.tree.ncard (beacon sp Φ a) a.status haT
      rwa [he] at this
    · refine headWalk_of_cover (sp := sp) (E := ∅) hTree hRoot haT har hB rfl h
        (fun x _ hx => hdom' x (hdom x hx)) (fun C hC st hst _ hCb => ?_) ?_
        (fun v hv => ⟨hHs hv, Or.inr ?_⟩) fun v hv h2 => ?_
      · rcases Relation.ReflTransGen.cases_head hCb with he | ⟨-, ⟨X, hX, hXr, ⟨h1, -⟩ |
          ⟨-, D, hD, -, hbind⟩⟩, -⟩
        · exact absurd (Node.mk.inj he).2 hst
        · exact absurd h1 hst
        obtain rfl : X = C := hRoot hX hC hXr
        refine ⟨hbind.2.1.trans_le (hslot D hD), fun _ hf => ?_⟩
        obtain ⟨Y, hY, hYr, h1 | ⟨h1, -⟩⟩ := hdom _ hCb
        · exact absurd h1 hst
        obtain rfl : Y = X := hRoot (Goldilocks.Frame.viableTree_subset hY) hX hYr
        obtain ⟨P, hP, hPb, -⟩ := h1 hf
        exact ⟨P, hP, hPb⟩
      · have := Finset.card_sdiff_add_card_eq_card hHs
        change (A.headView Φ (sp.slot t) ⊤).participants.card + (∅ : Finset (Fin sp.n)).card < _
        rw [Finset.card_empty]
        omega
      · obtain ⟨c, hc, hcs, -, hsup, hBc⟩ := hvote v hv
        exact ⟨c, hc, hcs, hsup, hBc⟩
      · obtain ⟨c, -, -, hu, -⟩ := hvote v hv
        refine absurd (Finset.card_le_one.mpr fun x hx y hy => ?_) (not_le_of_gt h2)
        obtain ⟨hx, hxs⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy, hys⟩ := Finset.mem_filter.mp hy
        exact (hu x hx hxs).trans (hu y hy hys).symm
  have hHr : H.root = B.root := by
    rcases extends_root_or_later hRoot hB hbH with h | ⟨D, hD, -, hlt⟩
    · exact h
    · have := hslot D hD
      omega
  change beacon sp Φ H = B
  exact beacon_eq_of_mem hRoot hB hHr.symm

end Consensus.EpbsGoldilocks.AC

end
