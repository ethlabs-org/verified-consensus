module
public import ConsensusLeanTest.Layers.Slots.EpbsSees
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card

public section

/-! # Votes of today's ePBS node, as votes for places

`SameVotes` says that a look of the level and a view of today's node hold the same votes. Then as
many validators are heard from, and each place has the same score (`score_eq`, `support_eq`). This
covers a vote for an older block that leaves its payload open: it counts for the block and all below
it, and for neither side (`open_vote`). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRules

open Consensus EpbsGoldilocks Chain Epbs Framed Relation

variable {V B : Type} [PartialOrder B] {onPayload : B → Prop}

/-- **The same votes**, and the same of them support blocks. `who` names the validators. A vote that
supports nothing can name what the node does not know, or a side that does not fit its slot. `place`
gives each such target a place of its own, so it still shows who voted, and who voted twice. -/
structure SameVotes {n : Nat} (name : B → Nat) (who : V ≃ Fin n) (Φ : Frame n)
    (S : Look V (Place onPayload)) (D : Declaration n Node) (place : Node → Place onPayload) :
    Prop where
  inj : place.Injective
  all : ∀ x X, (x, X) ∈ S.all ↔ ∃ y ∈ D.held, y.signer = who x ∧ place y.target = X
  resolved : ∀ x X, (x, X) ∈ S.resolved ↔ ∃ y ∈ D.support, y.signer = who x ∧ place y.target = X
  sub : D.support ⊆ D.held
  /-- All votes are of one slot. -/
  slot : ∀ y ∈ D.held, ∀ y' ∈ D.held, y.slot = y'.slot
  known : ∀ y ∈ D.support, node name (place y.target) = y.target ∧ In name Φ (place y.target)

theorem card_eq {n : Nat} {who : V ≃ Fin n} {A : Set V} {F : Finset (Fin n)} (h : ∀ x, x ∈ A ↔ who x ∈ F) :
    A.ncard = F.card := by
  rw [← Set.ncard_image_of_injective A who.injective, ← Set.ncard_coe_finset F]
  refine congrArg Set.ncard (Set.ext fun i => ⟨?_, fun hi => ?_⟩)
  · rintro ⟨x, hx, rfl⟩
    exact (h x).1 hx
  · exact ⟨who.symm i, (h _).2 (by rwa [who.apply_symm_apply]), who.apply_symm_apply i⟩

/-- **The votes that support something fit their slot** `m`: none is for a later block, and one for
a block of the slot leaves its payload open. -/
@[expose] def Fit {n : Nat} (Φ : Frame n) (m : Nat) (D : Declaration n Node) : Prop :=
  ∀ y ∈ D.support, ∀ C ∈ Φ.tree, C.root = y.target.root →
    C.slot ≤ m ∧ (C.slot = m → y.target.status = .pending)

namespace SameVotes

variable {n : Nat} {name slot : B → Nat} {who : V ≃ Fin n} {held sampled : Envelope n → Prop}
  {Φ : Frame n} {l : Limits (Place onPayload)} {S : Look V (Place onPayload)}
  {D : Declaration n Node} {place : Node → Place onPayload} (v : SameVotes name who Φ S D place)
include v

omit [PartialOrder B] in
theorem look_sub : S.resolved ⊆ S.all := fun ⟨x, X⟩ hx =>
  let ⟨y, hy, h1⟩ := (v.resolved x X).1 hx
  (v.all x X).2 ⟨y, v.sub hy, h1⟩

omit [PartialOrder B] in
theorem heard_iff (x : V) : x ∈ heard S.all ↔ who x ∈ D.participants := by
  classical
  unfold Declaration.participants
  rw [Finset.mem_image]
  exact ⟨fun ⟨X, hX⟩ => let ⟨y, hy, h1, _⟩ := (v.all x X).1 hX; ⟨y, hy, h1⟩,
    fun ⟨y, hy, h1⟩ => ⟨_, (v.all x _).2 ⟨y, hy, h1, rfl⟩⟩⟩

theorem heard_card : (heard S.all).ncard = D.participants.card := card_eq v.heard_iff

open Classical in
omit [PartialOrder B] in
theorem twice_iff (x : V) :
    x ∈ votedTwice S.all ↔ 1 < (D.held.filter fun y => y.signer = who x).card := by
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨X, Y, hX, hY, hne⟩
    obtain ⟨y, hy, h1, rfl⟩ := (v.all x X).1 hX
    obtain ⟨z, hz, h2, rfl⟩ := (v.all x Y).1 hY
    exact ⟨y, Finset.mem_filter.2 ⟨hy, h1⟩, z, Finset.mem_filter.2 ⟨hz, h2⟩, fun e => hne (e ▸ rfl)⟩
  · rintro ⟨y, hy, z, hz, hne⟩
    obtain ⟨hy, h1⟩ := Finset.mem_filter.1 hy
    obtain ⟨hz, h2⟩ := Finset.mem_filter.1 hz
    refine ⟨_, _, (v.all x _).2 ⟨y, hy, h1, rfl⟩, (v.all x _).2 ⟨z, hz, h2, rfl⟩, fun e => hne ?_⟩
    have := v.slot y hy z hz
    have e := v.inj e
    cases y; cases z
    simp_all

theorem once_iff' (x : V) : (∀ X Y, (x, X) ∈ S.all → (x, Y) ∈ S.all → X = Y) ↔
    x ∉ votedTwice S.all :=
  ⟨fun h ⟨X, Y, hX, hY, hne⟩ => hne (h X Y hX hY),
    fun h X Y hX hY => by_contra fun hne => h ⟨X, Y, hX, hY, hne⟩⟩

variable (h : Sees name slot held sampled Φ l)
include h

theorem above_iff {X : Place onPayload} (hX : In name Φ X) {y : HeadVote n} (hy : y ∈ D.support) :
    Extends Φ (node name X) y.target ↔ X ≤ place y.target := by
  obtain ⟨h1, h2⟩ := v.known y hy
  conv_lhs => rw [← h1]
  exact h.extends_iff hX h2

theorem below_iff {X : Place onPayload} (hX : In name Φ X) {y : HeadVote n} (hy : y ∈ D.support) :
    Extends Φ y.target (node name X) ↔ place y.target ≤ X := by
  obtain ⟨h1, h2⟩ := v.known y hy
  conv_lhs => rw [← h1]
  exact h.extends_iff h2 hX

open Classical in
/-- Who counts for a place. -/
theorem counted_iff {X : Place onPayload} (hX : In name Φ X) (w : Bool) (x : V) :
    ((x ∈ votedTwice S.all ∧ w = true) ∨ x ∈ support S.resolved S.all X) ↔
      who x ∈ D.participants.filter fun i =>
        let own := D.held.filter fun y => y.signer = i
        if 1 < own.card then w = true
        else ∃ y ∈ own, y ∈ D.support ∧ Extends Φ (node name X) y.target := by
  rw [Finset.mem_filter, ← v.heard_iff]
  dsimp only
  by_cases ht : x ∈ votedTwice S.all
  · rw [ite_eq_left ((v.twice_iff x).1 ht)]
    constructor
    · rintro (⟨-, hw⟩ | ⟨-, h1⟩)
      · obtain ⟨X, -, hX, -⟩ := ht
        exact ⟨⟨X, hX⟩, hw⟩
      · exact absurd ht ((v.once_iff' x).1 h1)
    · exact fun h1 => .inl ⟨ht, h1.2⟩
  · rw [ite_eq_right fun h1 => ht ((v.twice_iff x).2 h1)]
    constructor
    · rintro (⟨h1, -⟩ | ⟨⟨Y, hY, hXY⟩, -⟩)
      · exact absurd h1 ht
      · obtain ⟨y, hy, h1, rfl⟩ := (v.resolved x Y).1 hY
        exact ⟨⟨_, v.look_sub hY⟩, y, Finset.mem_filter.2 ⟨v.sub hy, h1⟩, hy,
          (v.above_iff h hX hy).2 hXY⟩
    · rintro ⟨-, y, hy, hs, he⟩
      exact .inr ⟨⟨_, (v.resolved x _).2 ⟨y, hs, (Finset.mem_filter.1 hy).2, rfl⟩,
        (v.above_iff h hX hs).1 he⟩, (v.once_iff' x).2 ht⟩

/-- **A place has the same score.** Who voted twice counts for each place. -/
theorem score_eq {X : Place onPayload} (hX : In name Φ X) (s : Nat) :
    score (fun _ A => A.ncard) s S X = D.score (Extends Φ (node name X)) true := by
  classical
  refine card_eq (who := who) fun x => ?_
  refine Iff.trans ?_ ((v.counted_iff h hX true x).trans (iff_of_eq (by congr!)))
  simp [Set.mem_union]

/-- As many validators support a place. -/
theorem support_eq {X : Place onPayload} (hX : In name Φ X) :
    (support S.resolved S.all X).ncard = D.score (Extends Φ (node name X)) := by
  classical
  refine card_eq (who := who) fun x => ?_
  refine Iff.trans ?_ ((v.counted_iff h hX false x).trans (iff_of_eq (by congr!)))
  simp

/-- A place has a majority here if it has one for today's node. -/
theorem majority_iff {X : Place onPayload} (hX : In name Φ X) (s : Nat) :
    Majority (fun _ A => A.ncard) s S.resolved S.all X ↔
      D.participants.card < 2 * D.score (Extends Φ (node name X)) := by
  change (heard S.all).ncard < 2 * (support S.resolved S.all X).ncard ↔ _
  rw [v.heard_card, v.support_eq h hX]

/-- **A vote that leaves the payload of a block open** counts for the block and all below it, and
for neither side of its payload. -/
theorem open_vote {b : B} {y : HeadVote n} (hy : y ∈ D.support) (e : y.target = ⟨name b, .pending⟩)
    {X : Place onPayload} (hX : In name Φ X) :
    Extends Φ (node name X) y.target ↔ X ≤ ⟨b, .open⟩ := by
  rw [v.above_iff h hX hy]
  have : place y.target = ⟨b, .open⟩ := h.node_inj ((v.known y hy).1.trans e)
  rw [this]

end SameVotes

/-- **Each view of today's node is such a look**, if every root is the name of a block. The votes of
the view have to be of one slot, and those that support something name blocks of the frame. -/
theorem look_exists {n : Nat} {name : B → Nat} (hn : name.Bijective) (who : V ≃ Fin n) (Φ : Frame n)
    (D : Declaration n Node) (hs : D.support ⊆ D.held)
    (h1 : ∀ y ∈ D.held, ∀ y' ∈ D.held, y.slot = y'.slot)
    (h2 : ∀ y ∈ D.support, ∃ C ∈ Φ.tree, C.root = y.target.root) (t : Nat) :
    ∃ (S : Look V (Place onPayload)) (place : Node → Place onPayload), S.time = t ∧
      SameVotes name who Φ S D place := by
  let e := Equiv.ofBijective name hn
  choose pay hpay using status_onto
  let place : Node → Place onPayload := fun x => ⟨e.symm x.root, pay x.status⟩
  have back : ∀ x, node name (place x) = x := fun x =>
    congrArg₂ Node.mk (e.apply_symm_apply x.root) (hpay x.status)
  refine ⟨⟨{x | ∃ y ∈ D.held, y.signer = who x.1 ∧ place y.target = x.2},
    {x | ∃ y ∈ D.support, y.signer = who x.1 ∧ place y.target = x.2}, t⟩, place, rfl,
    { inj := fun x y h => (back x).symm.trans ((congrArg _ h).trans (back y))
      all := fun _ _ => Iff.rfl
      resolved := fun _ _ => Iff.rfl
      sub := hs
      slot := h1
      known := fun y hy => ⟨back _, ?_⟩ }⟩
  obtain ⟨C, hC, eC⟩ := h2 y hy
  exact ⟨C, hC, eC.trans (congrArg Node.root (back y.target)).symm⟩

end Consensus.Layers.Slots.EpbsRules
end
