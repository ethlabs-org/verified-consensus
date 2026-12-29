module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix

/-! # Locks comparable with a batch candidate

State-level steps of the G4(b) lock argument (plan item 3, group B2), in one frame: `live`
only moves a lock target down to an ancestor, `unlock` moves every older lock off a branch
that a committee half opposes, an optimistic lock needs three quarters of actual signers,
and a regular confirmation of an honest supermajority records and fast-locks its target. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {Φ : Frame n}

/-- Mutual extension is equality. -/
theorem extends_antisymm (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {x y : Node}
    (hxy : Extends Φ x y) (hyx : Extends Φ y x) : x = y := by
  by_contra hne
  exact (rank_lt_of_extends hTree hRoot hxy hne).asymm
    (rank_lt_of_extends hTree hRoot hyx (Ne.symm hne))

namespace AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- A live lock is a stored unexpired lock moved down to an ancestor in the domain. -/
theorem mem_live {l : Lock} (hl : l ∈ live sp A Φ t) :
    ∃ l₀ ∈ A.locks, sp.slot t ≤ l₀.expiry ∧ (∃ B ∈ Φ.tree, B.root = l₀.target.root) ∧
      l.slot = l₀.slot ∧ l.fast = l₀.fast ∧
      l.expiry = l₀.expiry ∧ domain sp A Φ Φ.tree l.target ∧ Extends Φ l.target l₀.target := by
  classical
  unfold live at hl
  obtain ⟨l₀, h₀, he⟩ := List.mem_filterMap.mp hl
  split at he
  · rename_i hc
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp he
    have hp := (Confirmation.deepest_spec hx).1
    exact ⟨l₀, h₀, hc.1, hc.2, rfl, rfl, rfl, hp.1, hp.2⟩
  · contradiction

/-- Live targets have roots in the frame. -/
theorem live_root {l : Lock} (hl : l ∈ live sp A Φ t) : ∃ B ∈ Φ.tree, B.root = l.target.root := by
  obtain ⟨_, _, _, _, _, _, _, ⟨B, hB, hr, _⟩, _⟩ := mem_live hl
  exact ⟨B, hB.1, hr⟩

/-- The anchor is the finalized root or a live target. -/
theorem anchor_cases :
    anchor sp A Φ t = ⟨Φ.F.root, .pending⟩ ∨ ∃ l ∈ live sp A Φ t, l.target = anchor sp A Φ t := by
  classical
  unfold anchor
  cases hd : Confirmation.deepest Φ (fun x => ∃ l ∈ live sp A Φ t, l.target = x) with
  | none => exact Or.inl rfl
  | some x => exact Or.inr ((Confirmation.deepest_spec hd).1)

/-- With a live lock, the anchor is a live target, and no live target is deeper. -/
private theorem anchor_live (hTree : Φ.tree.Finite) {l : Lock} (hl : l ∈ live sp A Φ t) :
    (∃ l' ∈ live sp A Φ t, l'.target = anchor sp A Φ t) ∧
      Confirmation.rank Φ l.target ≤ Confirmation.rank Φ (anchor sp A Φ t) := by
  let p := fun x => ∃ l ∈ live sp A Φ t, l.target = x
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree (p := p) ⟨l, hl, rfl⟩
    (by rintro y ⟨l, hl, rfl⟩; exact live_root hl)
  have ha : anchor sp A Φ t = m := by
    change (Confirmation.deepest Φ p).getD _ = m
    rw [hm]; rfl
  obtain ⟨hp, hmax⟩ := Confirmation.deepest_spec hm
  exact ha ▸ ⟨hp, hmax _ ⟨l, hl, rfl⟩⟩

/-- **The anchor is above a supported lock.** An anchor on `b`'s line, with a live lock at or
above `b`, is itself at or above `b`: it is the deepest live target. -/
theorem extends_anchor_of_comparable (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {b : Node}
    (hc : Extends Φ b (anchor sp A Φ t) ∨ Extends Φ (anchor sp A Φ t) b)
    {l : Lock} (hl : l ∈ live sp A Φ t) (hbl : Extends Φ b l.target) :
    Extends Φ b (anchor sp A Φ t) := by
  refine hc.elim id fun hc => ?_
  by_cases e : anchor sp A Φ t = l.target
  · exact e ▸ hbl
  · exact ((rank_lt_of_extends hTree hRoot (hc.trans hbl) e).not_ge (anchor_live hTree hl).2).elim

/-- With every live target comparable with `b` and one of them above it, the anchor is
above `b`. -/
theorem extends_anchor (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {b : Node}
    (h : ∀ l ∈ live sp A Φ t, Extends Φ b l.target ∨ Extends Φ l.target b)
    {l : Lock} (hl : l ∈ live sp A Φ t) (hbl : Extends Φ b l.target) :
    Extends Φ b (anchor sp A Φ t) := by
  obtain ⟨⟨l', hl', ha⟩, -⟩ := anchor_live hTree hl
  exact extends_anchor_of_comparable hTree hRoot (ha ▸ h l' hl') hl hbl

open Classical in
/-- The locks after `unlock` are the live locks, the older ones moved down. -/
theorem unlock_locks {V : Declaration sp.n Node} {batch : Nat} {l : Lock}
    (hl : l ∈ (unlock sp A Φ t V batch).locks) :
    ∃ l₀ ∈ live sp A Φ t, l.slot = l₀.slot ∧ l.fast = l₀.fast ∧ l.expiry = l₀.expiry ∧
      (batch ≤ l₀.slot → l = l₀) ∧
      (l₀.slot < batch → l.target = ⟨Φ.F.root, .pending⟩ ∨
        ∃ x, l.target = x ∧ Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x l₀.target ∧
          2 * (V.participants.filter fun i =>
            1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
              ∃ v ∈ V.support, v.signer = i ∧
              ¬Extends Φ x v.target ∧ ¬Extends Φ v.target x).card < sp.committeeSize) := by
  classical
  unfold unlock at hl
  obtain ⟨l₀, h₀, rfl⟩ := List.mem_map.mp hl
  refine ⟨l₀, h₀, ?_⟩
  by_cases hs : l₀.slot < batch
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    refine ⟨rfl, rfl, rfl, fun h => absurd h (not_le.mpr hs), fun _ => ?_⟩
    dsimp only
    cases hd : Confirmation.deepest Φ _ with
    | none => exact Or.inl rfl
    | some x =>
      have hp := (Confirmation.deepest_spec hd).1
      exact Or.inr ⟨x, rfl, hp⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun h => absurd h hs⟩

/-- New locks of an optimistic step are its own selection, fast and at the current slot. -/
theorem optimistic_locks_sources {l : Lock} (hl : l ∈ (optimistic sp A Φ t).locks) :
    l ∈ A.locks ∨ l ∈ live sp A Φ t ∨ (l.slot = sp.slot t ∧ l.fast = true ∧
      Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t)
        (A.headView Φ (sp.slot t) ⊤) = some l.target) := by
  classical
  unfold optimistic at hl
  dsimp only at hl
  split_ifs at hl <;> split at hl
  all_goals first
    | exact Or.inl hl
    | rename_i x hx
      rcases List.mem_cons.mp hl with rfl | hl
      exacts [Or.inr (Or.inr ⟨rfl, rfl, hx⟩), Or.inr (Or.inl hl)]

/-- New locks of an optimistic step are its own selection, at the current slot. -/
theorem optimistic_locks {l : Lock} (hl : l ∈ (optimistic sp A Φ t).locks) :
    l ∈ A.locks ∨ l ∈ live sp A Φ t ∨ (l.slot = sp.slot t ∧ Confirmation.optimisticSelect sp Φ t
      (joined sp A t) (veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤) = some l.target) :=
  (optimistic_locks_sources hl).imp_right (.imp_right (.imp_right And.right))

theorem receive_locks (m : Message sp.n) :
    (receive sp A t m).locks = A.locks ∧
      (receive sp A t m).latestConfirmed = A.latestConfirmed := by
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

theorem walk_locks (proposer atPtc : Bool) :
    (walk sp A Φ t proposer atPtc).1.locks = (unlock sp A Φ t
      (if atPtc then A.headView Φ (sp.slot t) ⊤ else (views sp A Φ t proposer))
      (if atPtc then sp.slot t else sp.slot t - 1)).locks := rfl

end AC

end Consensus.EpbsGoldilocks

end
