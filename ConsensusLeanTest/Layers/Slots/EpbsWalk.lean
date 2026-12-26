module
public import ConsensusLeanTest.Layers.Slots.EpbsVotes
import ConsensusLeanTest.Layers.Check.EpbsWalk
import Mathlib.Data.Set.Finite.Lattice

public section

/-! # The walk of today's ePBS node is that of the level

`headWalk` goes from block to block, and settles the payload of a block before it looks for the next
one. The walk of the level goes from place to place. `walk` shows that both end at the same place,
if they go by the same votes and settle payloads in the same way (`SameWay`).

They differ at one point. A voter of today's node enters a proposal of the current slot also without
a majority. The walk of a voter in the level ends below it, and the vote then goes to a proposal on
the head (`ballot`). A member of the payload committee enters such a block in both. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRules

open Consensus EpbsGoldilocks Chain Epbs Framed Relation TodayEpbs

variable {V B : Type} [PartialOrder B] {onPayload : B → Prop}

section Best

/-- Among finitely many blocks there is a best one, as today's walk chooses it. -/
theorem best {n : Nat} {E : Set (Beacon n)} (hE : E.Finite) (hne : E.Nonempty)
    (f : Beacon n → Nat) : ∃ C ∈ E, ∀ D ∈ E, f D < f C ∨ f D = f C ∧ C.root ≤ D.root := by
  obtain ⟨C, hC, hmax⟩ := hE.toFinset.exists_max_image f ⟨_, hE.mem_toFinset.2 hne.some_mem⟩
  have hfin : {D ∈ E | f D = f C}.Finite := hE.subset fun _ h => h.1
  obtain ⟨C', hC', hmin⟩ := hfin.toFinset.exists_min_image (fun D => D.root)
    ⟨C, hfin.mem_toFinset.2 ⟨hE.mem_toFinset.1 hC, rfl⟩⟩
  replace hC' := hfin.mem_toFinset.1 hC'
  refine ⟨C', hC'.1, fun D hD => ?_⟩
  rw [hC'.2]
  exact (hmax D (hE.mem_toFinset.2 hD)).lt_or_eq.imp_right fun e =>
    ⟨e, hmin D (hfin.mem_toFinset.2 ⟨hD, e⟩)⟩

end Best

variable {sp : Goldilocks.AC.ACParams} {name slot : B → Nat} {who : V ≃ Fin sp.n}
  {A : State sp.n} {Φ : Frame sp.n} {l : Limits (Place onPayload)} {S : Look V (Place onPayload)}
  {D : Declaration sp.n Node} {place : Node → Place onPayload} {F : Node → Prop}

/-- How today's node settles the payload of a block before slot `k`, if it may go both ways. -/
@[expose] def Picks (Φ : Frame sp.n) (k : Nat) (D : Declaration sp.n Node) (ptc : PtcCount sp.n)
    (C : Beacon sp.n) : Prop :=
  let f := D.score (Extends Φ ⟨C.root, .full⟩) true
  let e := D.score (Extends Φ ⟨C.root, .empty⟩) true
  if C.slot + 1 = k then e < f ∨ e = f ∧ directMajority C ptc else
    D.participants.card < 2 * f ∧ e ≤ f

/-- **How today's node settles the payload of a block.** -/
theorem choose {k : Nat} {c : B} {C : Beacon sp.n} {ptc : PtcCount sp.n} {dom : Node → Prop}
    {paid fresh : Prop} {cross : Set (Place onPayload)}
    (hd : dom ⟨C.root, .empty⟩ ↔ (⟨c, .missed⟩ : Place onPayload) ∈ cross)
    (hp : dom ⟨C.root, .full⟩ ↔ (⟨c, .paid⟩ : Place onPayload) ∈ cross ∧
      (fresh ∨ (⟨c, .missed⟩ : Place onPayload) ∉ cross))
    (hT : C.slot < k → (⟨c, .paid⟩ : Place onPayload) ∈ cross → (paid ↔ fresh ∧ Picks Φ k D ptc C))
    (held : dom ⟨C.root, .full⟩ → FullHeld A.holds id C) (a : Node) (H : Declaration sp.n Node) :
    ∃ q : Payload, status q = chooseStatus Φ a k C H ptc dom A.holds id D ∧
      (q = .open → k ≤ C.slot ∨ (⟨c, .paid⟩ : Place onPayload) ∉ cross ∧
        (⟨c, .missed⟩ : Place onPayload) ∉ cross) ∧
      (q ≠ .open → C.slot < k ∧ (⟨c, q⟩ : Place onPayload) ∈ cross ∧
        ∀ q' ≠ .open, q' ≠ q → (⟨c, q'⟩ : Place onPayload) ∈ cross → (q = .paid ↔ paid)) := by
  classical
  unfold chooseStatus
  by_cases h1 : k ≤ C.slot
  · rw [ite_eq_left h1]
    exact ⟨.open, rfl, fun _ => .inl h1, fun h => absurd rfl h⟩
  rw [ite_eq_right h1]
  replace hT := hT (by omega)
  -- the two ways to say the same
  have key : ∀ st : Status,
      (st = if dom ⟨C.root, .full⟩ ∧ (¬ dom ⟨C.root, .empty⟩ ∨ Picks Φ k D ptc C) then .full
        else if dom ⟨C.root, .empty⟩ then .empty else .pending) →
      ∃ q : Payload, status q = st ∧
        (q = .open → k ≤ C.slot ∨ (⟨c, .paid⟩ : Place onPayload) ∉ cross ∧
          (⟨c, .missed⟩ : Place onPayload) ∉ cross) ∧
        (q ≠ .open → C.slot < k ∧ (⟨c, q⟩ : Place onPayload) ∈ cross ∧
          ∀ q' ≠ .open, q' ≠ q → (⟨c, q'⟩ : Place onPayload) ∈ cross →
            (q = .paid ↔ paid)) := by
    rintro st rfl
    split_ifs with h2 h3
    · refine ⟨.paid, rfl, fun h => (by cases h), fun _ => ⟨by omega, (hp.1 h2.1).1, ?_⟩⟩
      intro q' h4 h5 h6
      have h7 : q' = .missed := by revert h4 h5; cases q' <;> simp
      subst h7
      exact ⟨fun _ => (hT (hp.1 h2.1).1).2 ⟨(hp.1 h2.1).2.resolve_right fun h => h h6,
        h2.2.resolve_left fun h => h (hd.2 h6)⟩, fun _ => rfl⟩
    · refine ⟨.missed, rfl, fun h => (by cases h), fun _ => ⟨by omega, hd.1 h3, ?_⟩⟩
      intro q' h4 h5 h6
      have h7 : q' = .paid := by revert h4 h5; cases q' <;> simp
      subst h7
      refine ⟨fun h => (by cases h), fun h => absurd ?_ h2⟩
      have := (hT h6).1 h
      exact ⟨hp.2 ⟨h6, .inl this.1⟩, .inr this.2⟩
    · refine ⟨.open, rfl, fun _ => .inr ⟨fun h => h2 ?_, fun h => h3 (hd.2 h)⟩,
        fun h => absurd rfl h⟩
      exact ⟨hp.2 ⟨h, .inr fun h => h3 (hd.2 h)⟩, .inl h3⟩
  by_cases h2 : k = C.slot + 1
  · rw [ite_eq_left h2]
    refine key _ ?_
    unfold Picks
    dsimp only
    rw [ite_eq_left h2.symm]
    by_cases hf : dom ⟨C.root, .full⟩ <;> by_cases hm : dom ⟨C.root, .empty⟩ <;>
      simp [hf, hm, held]
  · rw [ite_eq_right h2]
    refine key _ ?_
    unfold Picks
    dsimp only
    rw [ite_eq_right (Ne.symm h2)]
    unfold ForkChoice.olderStatus
    dsimp only
    by_cases hf : dom ⟨C.root, .full⟩ <;> by_cases hm : dom ⟨C.root, .empty⟩ <;>
      simp [hf, hm]

/-- **Both go the same way** in slot `k`: `dom` is what today's node may cross, and `paid` says whether
the level takes the payload of a block. Today's voter does not cross to a payload that came late,
unless there is no other way. `fresh` says for which blocks this did not happen. -/
structure SameWay (name slot : B → Nat) (A : State sp.n) (Φ : Frame sp.n)
    (l : Limits (Place onPayload)) (F : Node → Prop) (D : Declaration sp.n Node) (k : Nat)
    (ptc : Beacon sp.n → PtcCount sp.n) (dom : Node → Prop) (paid fresh : B → Prop) : Prop where
  sees : Sees name slot A.holds A.sampled Φ l
  down : ∀ x y, RefinedEdge Φ x y → F y → F x
  now : ∀ C ∈ Φ.tree, C.slot ≤ k
  opens : ∀ c, ∀ C ∈ Φ.tree, C.root = name c →
    (dom ⟨C.root, .pending⟩ ↔ (⟨c, .open⟩ : Place onPayload) ∈ (only name l F).cross)
  missed : ∀ c, ∀ C ∈ Φ.tree, C.root = name c →
    (dom ⟨C.root, .empty⟩ ↔ (⟨c, .missed⟩ : Place onPayload) ∈ (only name l F).cross)
  pays : ∀ c, ∀ C ∈ Φ.tree, C.root = name c → (dom ⟨C.root, .full⟩ ↔
    (⟨c, .paid⟩ : Place onPayload) ∈ (only name l F).cross ∧
      (fresh c ∨ (⟨c, .missed⟩ : Place onPayload) ∉ (only name l F).cross))
  settles : ∀ c, ∀ C ∈ Φ.tree, C.root = name c → C.slot < k →
    (⟨c, .paid⟩ : Place onPayload) ∈ (only name l F).cross → (paid c ↔ fresh c ∧ Picks Φ k D (ptc C) C)

namespace SameWay

variable {k : Nat} {ptc : Beacon sp.n → PtcCount sp.n} {dom : Node → Prop} {paid fresh : B → Prop}
  (w : SameWay name slot A Φ l F D k ptc dom paid fresh)
include w

theorem cross_in {X : Place onPayload} (hX : X ∈ (only name l F).cross) : In name Φ X :=
  let ⟨⟨C, hC, e, _⟩, _⟩ := (w.sees.cross_iff w.down).1 hX
  ⟨C, hC.1.1, e⟩

/-- Today's node has the payload of a place that it may cross. -/
theorem held {c : B} {C : Beacon sp.n} (hC : C ∈ Φ.tree) (e : C.root = name c)
    (h : (⟨c, .paid⟩ : Place onPayload) ∈ (only name l F).cross) : FullHeld A.holds id C := by
  obtain ⟨⟨C', hC', e', hs⟩, -⟩ := (w.sees.cross_iff w.down).1 h
  obtain rfl := w.sees.ok.coherent.1 hC'.1.1 hC (e'.trans e.symm)
  rcases hs with hs | ⟨hs, -⟩
  · cases hs
  · obtain ⟨P, h3, h4, -⟩ := hs rfl
    exact ⟨P, h3, h4⟩

theorem cross_down {X Y : Place onPayload} (hY : Y ∈ (only name l F).cross) (hX : l.root ≤ X)
    (h : X ≤ Y) : X ∈ (only name l F).cross :=
  let ⟨_, W, hW, h1⟩ := hY
  ⟨hX, W, hW, h.trans h1⟩

/-- A place that may be crossed is one where the head may stop if its block is viable. -/
theorem stop_iff {X : Place onPayload} (hX : X ∈ (only name l F).cross) {C : Beacon sp.n}
    (hC : C ∈ Φ.tree) (e : C.root = name X.block) :
    X ∈ (only name l F).stop ↔ C ∈ Φ.viableHeads := by
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨C', hC', e', -⟩ := (w.sees.stop X).1 h
    exact w.sees.ok.coherent.1 (w.sees.ok.viableHeads_subset hC') hC (e'.trans e.symm) ▸ hC'
  · intro hv
    obtain ⟨⟨C', hC', e', hs⟩, hF⟩ := (w.sees.cross_iff w.down).1 hX
    obtain rfl := w.sees.ok.coherent.1 hC'.1.1 hC (e'.trans e.symm)
    refine ⟨(w.sees.stop X).2 ⟨C', hv, e, fun hp => ?_⟩, hF⟩
    rcases hs with hs | ⟨hs, -⟩
    · rw [show (node name X).status = status X.payload from rfl, hp] at hs
      cases hs
    · exact hs (status_full.2 hp)

/-- Today's node goes no further than a block of the current slot. -/
theorem walk_own {C : Beacon sp.n} (hs : k ≤ C.slot) (a : Node) (H : Declaration sp.n Node)
    (f : Nat) : headWalk Φ a k H ptc D dom A.holds id f C .pending = ⟨C.root, .pending⟩ := by
  classical
  have h1 : chooseStatus Φ a k C H (ptc C) dom A.holds id D = .pending := ite_eq_left hs
  cases f with
  | zero =>
    unfold headWalk
    simp only [ite_true, h1]
  | succ f =>
    unfold headWalk
    simp only [ite_true, h1]
    exact dite_eq_right fun ⟨E, ⟨_, _, hb, _⟩, _⟩ => hb.2.2.elim

omit w in
/-- Where today's walk finds no next block, it settles the payload and ends. -/
theorem walk_stops {C : Beacon sp.n} {st : Status} (a : Node) (H : Declaration sp.n Node)
    (h : ∀ E ∈ Φ.tree, dom ⟨E.root, .pending⟩ → E.parent ≠ some C.root)
    (f : Nat) : headWalk Φ a k H ptc D dom A.holds id f C st = ⟨C.root, if st = .pending then
      chooseStatus Φ a k C H (ptc C) dom A.holds id D else st⟩ := by
  classical
  cases f with
  | zero => rfl
  | succ f =>
    unfold headWalk
    dsimp only
    exact dite_eq_right fun ⟨E, ⟨hE, hd, hb, _⟩, _⟩ =>
      h E hE hd hb.1

/-- **Both walks end at the same place**, if they start at the same one. `m` is the slot of the
votes. A walk of the level that asks for enough votes also at a proposal of slot `k` (`strict`) can
end just below it. -/
theorem walk [Finite V] [OrderBot B] (v : SameVotes name who Φ S D place) {m : Nat} {T : B → Prop} (hT : T = paid)
    {strict : Prop} {c : Place onPayload → Prop}
    (hc : ∀ E, c E ↔ (settling slot name k T (only name l F).cross (only name l F).stop m S).counts E
      ∨ ¬ strict ∧ slot E.block = k ∧ E.payload = .open)
    (a : Node) (H : Declaration sp.n Node) :
    let g : Guide (Place onPayload) :=
      { settling slot name k T (only name l F).cross (only name l F).stop m S with counts := c }
    ∀ (f : Nat) (X : Place onPayload) (C : Beacon sp.n), C ∈ Φ.tree → C.root = name X.block →
      {E ∈ Φ.tree | C.slot < E.slot}.ncard ≤ f →
      let R := headWalk Φ a k H ptc D dom A.holds id f C (status X.payload)
      ∃ Z, In name Φ Z ∧ ReflTransGen g.Step X Z ∧ g.children Z = ∅ ∧
        (R = node name Z ∧ (strict → ∀ E ∈ Φ.tree, dom ⟨E.root, .pending⟩ → E.slot = k →
            ∀ e, E.root = name e → ¬ Z ⋖ ⟨e, .open⟩) ∨
          strict ∧ ∃ e, ∃ E ∈ Φ.tree, E.root = name e ∧ E.slot = k ∧ R = ⟨E.root, .pending⟩ ∧
            Z ⋖ ⟨e, .open⟩ ∧ (⟨e, .open⟩ : Place onPayload) ∈ (only name l F).cross) := by
  classical
  subst hT
  intro g
  have h := w.sees
  have hside : ∀ {E : Place onPayload}, E.payload ≠ .open → (c E ↔ slot E.block < k) := fun {E} hp => by
    rw [hc, side_counts hp]
    exact ⟨fun h1 => h1.elim id fun h1 => absurd h1.2.2 hp, .inl⟩
  have hopen : ∀ {e : B} {E : Beacon sp.n}, E ∈ Φ.tree → E.root = name e →
      (c ⟨e, .open⟩ ↔ D.participants.card < 2 * D.score (Extends Φ ⟨E.root, .pending⟩) true ∨
        ¬ strict ∧ E.slot = k) := fun {e E} hE he => by
    rw [hc, open_counts rfl]
    refine or_congr ?_ (by rw [h.slot e E hE he]; simp)
    change (heard S.all).ncard < 2 * score (fun _ A => A.ncard) m S _ ↔ _
    rw [v.heard_card, v.score_eq h (X := ⟨e, .open⟩) ⟨E, hE, he⟩, he]
    rfl
  have hscore : ∀ {e : B} {E : Beacon sp.n}, E ∈ Φ.tree → E.root = name e →
      g.score ⟨e, .open⟩ = D.score (Extends Φ ⟨E.root, .pending⟩) true := fun {e E} hE he => by
    refine (open_score (slot := slot) (rank := name) (n := k) (T := T)
      (cross := (only name l F).cross) (stop := (only name l F).stop) (s := m) rfl).trans ((v.score_eq h (X := ⟨e, .open⟩) ⟨E, hE, he⟩ m).trans ?_)
    rw [he]
    rfl
  -- the block above is settled first
  have settle : ∀ (X : Place onPayload) (C : Beacon sp.n), C ∈ Φ.tree → C.root = name X.block →
      ∃ q : Payload, status q = (if status X.payload = .pending then
          chooseStatus Φ a k C H (ptc C) dom A.holds id D else status X.payload) ∧
        ReflTransGen g.Step X ⟨X.block, q⟩ ∧ (q = .open → g.children ⟨X.block, q⟩ = ∅) := by
    intro X C hC eC
    by_cases hp : X.payload = .open
    swap
    · exact ⟨X.payload, (ite_eq_right fun h1 => hp (status_pending.1 h1)).symm, .refl,
        fun h1 => absurd h1 hp⟩
    rw [ite_eq_left (status_pending.2 hp)]
    obtain ⟨q, hq, h1, h2⟩ := choose (A := A) (w.missed _ C hC eC) (w.pays _ C hC eC)
      (w.settles _ C hC eC) (fun hd => w.held hC eC ((w.pays _ C hC eC).1 hd).1) a H
    have eX : X = ⟨X.block, .open⟩ := Place.ext rfl hp
    -- above a block come its two sides
    have sides : ∀ E ∈ g.children X, E.payload ≠ .open ∧ E.block = X.block := by
      intro E hE
      obtain ⟨G, -, e, ⟨-, h3, h4⟩ | ⟨-, M, -, -, h3⟩⟩ :=
        h.edge_of ⟨C, hC, eC⟩ (w.cross_in hE.2.1) hE.1
      · refine ⟨fun h5 => h4 (status_pending.2 h5), h.inj ?_⟩
        exact h3.trans e
      · have := h3.2.2
        rw [show (node name X).status = status X.payload from rfl, hp] at this
        exact this.elim
    refine ⟨q, hq, ?_, fun hq0 => ?_⟩
    · by_cases hq0 : q = .open
      · rw [hq0, ← eX]
      obtain ⟨h3, h4, h5⟩ := h2 hq0
      refine .single ⟨⟨by rw [eX]; exact open_cover hq0, h4, fun _ => (hside hq0).2 (by
        rw [h.slot _ C hC eC]; exact h3)⟩, fun E hE hne => .inl ?_⟩
      obtain ⟨h6, h7⟩ := sides E hE
      refine other_side (slot := slot) (rank := name) (n := k)
        (cross := (only name l F).cross) (stop := (only name l F).stop) (s := m) hq0 h6 h7 hne (h5 E.payload h6 (fun h8 => hne (Place.ext h7 h8)) ?_)
      rw [← h7]
      exact hE.2.1
    · subst hq0
      rw [← eX]
      refine Set.eq_empty_iff_forall_notMem.2 fun E hE => ?_
      obtain ⟨h6, h7⟩ := sides E hE
      have hEc : (⟨X.block, E.payload⟩ : Place onPayload) ∈ (only name l F).cross := by
        rw [← h7]; exact hE.2.1
      rcases h1 rfl with h3 | ⟨h3, h4⟩
      swap
      · revert hEc h6
        cases E.payload
        exacts [fun h _ => h rfl, fun _ h => h3 h, fun _ h => h4 h]
      -- nothing lies above a block of the slot, so the walk may stop at it
      have hXc : X ∈ (only name l F).cross :=
        w.cross_down hE.2.1 (h.root_le ⟨C, hC, eC⟩) hE.1.1.le
      have hst : X ∈ (only name l F).stop := by
        refine (w.stop_iff hXc hC eC).2 ?_
        obtain ⟨-, W, hW, hEW⟩ := hE.2.1
        obtain ⟨G, hG, eG, -⟩ := (h.stop W).1 hW.1
        have hGt := h.ok.viableHeads_subset hG
        rcases (h7 ▸ block_le hEW : X.block ≤ W.block).eq_or_lt with h8 | h8
        · exact h.ok.coherent.1 hGt hC (eG.trans (h8 ▸ eC.symm)) ▸ hG
        · obtain ⟨d, hd, hdW⟩ := h.step_block ⟨C, hC, eC⟩ ⟨G, hGt, eG⟩ h8
          obtain ⟨M, hM, eM⟩ := h.below _ G hGt eG d hdW
            ((block_le (h.root_le ⟨C, hC, eC⟩)).trans hd.1.le)
          have := h.ok.coherent.2 C hC M hM ((h.next _ _ C hC M hM eC eM).1 hd)
          have := w.now M hM
          omega
      have := (hside h6).1 (hE.2.2 hst)
      rw [h7, h.slot _ C hC eC] at this
      omega
  -- the blocks that may come next
  let next := fun (C : Beacon sp.n) (q : Payload) => {E : Beacon sp.n | E ∈ Φ.tree ∧
    dom ⟨E.root, .pending⟩ ∧ ChildBinds C E (status q) ∧ (C ∉ Φ.viableHeads ∨ E.slot = k ∨
      D.participants.card < 2 * D.score (Extends Φ ⟨E.root, .pending⟩) true)}
  have binds : ∀ {X : Place onPayload} {C : Beacon sp.n} {e : B} {E : Beacon sp.n},
      C ∈ Φ.tree → C.root = name X.block → E ∈ Φ.tree → E.root = name e → X ⋖ ⟨e, .open⟩ →
        ChildBinds C E (status X.payload) := by
    intro X C e E hC eC hE he h1
    obtain ⟨G, hG, eG, ⟨-, -, h3⟩ | ⟨-, M, hM, eM, h3⟩⟩ :=
      h.edge_of (Y := ⟨e, .open⟩) ⟨C, hC, eC⟩ ⟨E, hE, he⟩ h1
    · exact absurd rfl h3
    · obtain rfl := h.ok.coherent.1 hG hC (eG.trans eC.symm)
      obtain rfl := h.ok.coherent.1 hM hE (eM.trans he.symm)
      exact h3
  have mem_next : ∀ {X : Place onPayload} {C : Beacon sp.n} {E : Place onPayload}, C ∈ Φ.tree →
      C.root = name X.block → X.payload ≠ .open → E ∈ g.children X → E.payload = .open ∧
        ∃ G ∈ next C X.payload, G.root = name E.block := by
    intro X C E hC eC hq hE
    have hp : E.payload = .open := by
      by_contra h1
      exact hq (is_open (from_open hE.1 h1)).2
    have eE : E = ⟨E.block, .open⟩ := Place.ext rfl hp
    obtain ⟨G, hG, eG⟩ := w.cross_in hE.2.1
    refine ⟨hp, G, ⟨hG, (w.opens _ G hG eG).2 (eE ▸ hE.2.1),
      binds hC eC hG eG (eE ▸ hE.1), ?_⟩, eG⟩
    by_cases hv : C ∈ Φ.viableHeads
    · have hXc := w.cross_down hE.2.1 (h.root_le ⟨C, hC, eC⟩) hE.1.1.le
      have := hE.2.2 ((w.stop_iff hXc hC eC).2 hv)
      rw [show g.counts E ↔ c E from Iff.rfl, eE] at this
      exact .inr (((hopen hG eG).1 this).symm.imp_left (·.2))
    · exact .inl hv
  have done : ∀ {X : Place onPayload} {C : Beacon sp.n} {q : Payload}, C ∈ Φ.tree →
      C.root = name X.block → (q = .open → g.children ⟨X.block, q⟩ = ∅) → next C q = ∅ →
      g.children ⟨X.block, q⟩ = ∅ ∧ (strict → ∀ E ∈ Φ.tree, dom ⟨E.root, .pending⟩ → E.slot = k →
        ∀ e, E.root = name e → ¬ (⟨X.block, q⟩ : Place onPayload) ⋖ ⟨e, .open⟩) := by
    intro X C q hC eC h1 h2
    refine ⟨?_, fun _ E hE hd hs e he hcov => ?_⟩
    · by_cases hq : q = .open
      · exact h1 hq
      refine Set.eq_empty_iff_forall_notMem.2 fun E hE => ?_
      obtain ⟨-, G, hG, -⟩ := mem_next (X := ⟨X.block, q⟩) hC eC hq hE
      exact (h2 ▸ hG : G ∈ (∅ : Set _))
    · have : E ∈ next C q :=
        ⟨hE, hd, binds (X := ⟨X.block, q⟩) hC eC hE he hcov, .inr (.inl hs)⟩
      exact (h2 ▸ this : E ∈ (∅ : Set _))
  intro f
  induction f with
  | zero =>
    intro X C hC eC hf
    obtain ⟨q, hq, h1, h2⟩ := settle X C hC eC
    have hn : next C q = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun E hE => ?_
      have h3 : E ∈ {E ∈ Φ.tree | C.slot < E.slot} := ⟨hE.1, hE.2.2.1.2.1⟩
      have := (Set.ncard_eq_zero (h.ok.finite.subset fun _ h => h.1)).1 (Nat.le_zero.1 hf)
      exact (this ▸ h3 : E ∈ (∅ : Set _))
    obtain ⟨h3, h4⟩ := done hC eC h2 hn
    refine ⟨⟨X.block, q⟩, ⟨C, hC, eC⟩, h1, h3, .inl ⟨?_, h4⟩⟩
    unfold headWalk
    exact congrArg₂ Node.mk eC hq.symm
  | succ f ih =>
    intro X C hC eC hf R
    obtain ⟨q, hq, h1, h2⟩ := settle X C hC eC
    have hR : R = if hb : ∃ E, E ∈ next C q ∧ ∀ G, G ∈ next C q →
        D.score (Extends Φ ⟨G.root, .pending⟩) true < D.score (Extends Φ ⟨E.root, .pending⟩) true ∨
          D.score (Extends Φ ⟨G.root, .pending⟩) true = D.score (Extends Φ ⟨E.root, .pending⟩) true ∧
            E.root ≤ G.root then
        headWalk Φ a k H ptc D dom A.holds id f hb.choose .pending else ⟨C.root, status q⟩ := by
      unfold R
      conv_lhs => unfold headWalk
      dsimp only
      rw [← hq]
      rfl
    by_cases hb : ∃ E, E ∈ next C q ∧ ∀ G, G ∈ next C q →
        D.score (Extends Φ ⟨G.root, .pending⟩) true < D.score (Extends Φ ⟨E.root, .pending⟩) true ∨
          D.score (Extends Φ ⟨G.root, .pending⟩) true = D.score (Extends Φ ⟨E.root, .pending⟩) true ∧
            E.root ≤ G.root
    swap
    · have hn : next C q = ∅ := by
        by_contra hne
        exact hb (best (h.ok.finite.subset fun _ h => h.1) (Set.nonempty_iff_ne_empty.2 hne) _)
      obtain ⟨h3, h4⟩ := done hC eC h2 hn
      refine ⟨⟨X.block, q⟩, ⟨C, hC, eC⟩, h1, h3, .inl ⟨?_, h4⟩⟩
      rw [hR, dite_eq_right hb, eC]
      rfl
    rw [dite_eq_left hb] at hR
    have hE := hb.choose_spec
    set E := hb.choose
    obtain ⟨⟨hEt, hEd, hEb, hEc⟩, hmax⟩ := hE
    obtain ⟨e, he⟩ := h.named E hEt
    have hq0 : q ≠ .open := fun h3 => by
      have := hEb.2.2
      rw [h3] at this
      exact this
    have hcov : (⟨X.block, q⟩ : Place onPayload) ⋖ ⟨e, .open⟩ :=
      h.cover_of (X := ⟨X.block, q⟩) hC hEt eC he.symm hEb
    have hcr : (⟨e, .open⟩ : Place onPayload) ∈ (only name l F).cross := (w.opens e E hEt he.symm).1 hEd
    -- the score of other children is lower
    have low : ∀ G ∈ g.children ⟨X.block, q⟩, G ≠ ⟨e, .open⟩ → g.score G < g.score ⟨e, .open⟩ ∨
        g.score G = g.score ⟨e, .open⟩ ∧ name e < name G.block := by
      intro G hG hne
      obtain ⟨hp, M, hM, eM⟩ := mem_next (X := ⟨X.block, q⟩) hC eC hq0 hG
      have eG : G = ⟨G.block, .open⟩ := Place.ext rfl hp
      rw [eG, hscore hM.1 eM, hscore hEt he.symm]
      refine (hmax M hM).imp_right fun h3 => ⟨h3.1, lt_of_le_of_ne (by rw [he, ← eM]; exact h3.2) ?_⟩
      exact fun h4 => hne (Place.ext (h.inj h4).symm hp)
    by_cases hcount : (⟨X.block, q⟩ : Place onPayload) ∈ (only name l F).stop → c ⟨e, .open⟩
    · have hstep : g.Step ⟨X.block, q⟩ ⟨e, .open⟩ := ⟨⟨hcov, hcr, hcount⟩, low⟩
      have hless : {G ∈ Φ.tree | E.slot < G.slot}.ncard ≤ f := by
        have hlt : {G ∈ Φ.tree | E.slot < G.slot} ⊂ {G ∈ Φ.tree | C.slot < G.slot} :=
          ⟨fun G hG => ⟨hG.1, hEb.2.1.trans hG.2⟩, fun h3 =>
            absurd (h3 (a := E) ⟨hEt, hEb.2.1⟩).2 (lt_irrefl _)⟩
        exact Nat.le_of_lt_succ
          ((Set.ncard_lt_ncard hlt (h.ok.finite.subset fun _ h => h.1)).trans_le hf)
      obtain ⟨Z, h3, h4, h5, h6⟩ := ih ⟨e, .open⟩ E hEt he.symm hless
      refine ⟨Z, h3, (h1.tail hstep).trans h4, h5, ?_⟩
      rw [hR]
      exact h6
    · push Not at hcount
      obtain ⟨hst, hnc⟩ := hcount
      rw [hopen hEt he.symm, not_or, not_and, not_lt] at hnc
      have hXc := w.cross_down hcr (h.root_le (X := ⟨X.block, q⟩) ⟨C, hC, eC⟩) hcov.1.le
      have hv := (w.stop_iff hXc hC eC).1 hst
      have hsl : E.slot = k := (hEc.resolve_left fun h3 => h3 hv).resolve_right hnc.1.not_gt
      have hstrict : strict := by_contra fun h3 => hnc.2 h3 hsl
      refine ⟨⟨X.block, q⟩, ⟨C, hC, eC⟩, h1, Set.eq_empty_iff_forall_notMem.2 fun G hG => ?_,
        .inr ⟨hstrict, e, E, hEt, he.symm, hsl, by rw [hR]; exact w.walk_own hsl.ge a H f, hcov, hcr⟩⟩
      obtain ⟨hp, M, hM, eM⟩ := mem_next (X := ⟨X.block, q⟩) hC eC hq0 hG
      have h3 := hG.2.2 hst
      rw [show g.counts G ↔ c G from Iff.rfl, show G = ⟨G.block, .open⟩ from Place.ext rfl hp,
        hopen hM.1 eM] at h3
      have h3 := h3.resolve_right fun h4 => h4.1 hstrict
      have := hmax M hM
      omega

end SameWay

end Consensus.Layers.Slots.EpbsRules
end
