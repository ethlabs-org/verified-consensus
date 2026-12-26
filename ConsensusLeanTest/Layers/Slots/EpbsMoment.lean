module
public import ConsensusLeanTest.Layers.Slots.EpbsPayload
public import ConsensusLeanTest.Layers.Slots.EpbsWalk
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Check.Guide
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

public section

/-! # What today's ePBS node and the level know when they look for a head

`Moment` says what is taken as given: both see the same blocks, payloads and votes, and their walks
start at the same lock. Of the state of today's node this asks two things that hold in each run: a
block is stamped no earlier than the payload or block that it builds on (`Moment.grow`), and no
block is of a later slot.

`frozen_iff` is about the vote domain, and `settles_iff` about how a payload is settled. `walk_eq`
says which walk today's node takes. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRules

open Consensus EpbsGoldilocks Chain Epbs Framed Relation TodayEpbs

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop}
  {sp : Goldilocks.AC.ACParams} {name slot : B → Nat} {who : V ≃ Fin sp.n} {A : State sp.n} {Φ : Frame sp.n}
  {t : Time} {l : Limits (Place onPayload)} {S : Look V (Place onPayload)}
  {D : Declaration sp.n Node} {place : Node → Place onPayload} {k : Nat}

/-! ## The places of a voter -/

/-- **A place is in the vote domain** of slot `k`: the node had it before the freeze, or it is on
the way to a proposal of this slot. Without its payload a block is there whenever the block is. -/
@[expose] def InTime (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (k : Nat) (x : Node) : Prop :=
  A.targetStamp x < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp k) ∨ ∃ C ∈ Φ.tree, C.slot = k ∧
    Extends Φ (if x.status = .full then x else ⟨x.root, .pending⟩) ⟨C.root, .pending⟩

/-- The blocks of the vote domain. -/
@[expose] def region (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (k : Nat) :
    Set (Beacon sp.n) :=
  {C ∈ Φ.tree | A.targetStamp ⟨C.root, .pending⟩ < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp k) ∨
    ∃ E ∈ Φ.tree, E.slot = k ∧ Φ.Anc C E}

/-- What a node goes by: the vote domain, unless a head may stop nowhere in it. A proposer and a
member look among all blocks (`p`, `q`). -/
@[expose] def Goes (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (k : Nat) (p q : Prop)
    (x : Node) : Prop :=
  ¬ (p ∨ q ∨ Φ.viableTree (region sp A Φ k) = ∅) → InTime sp A Φ k x

open Classical in
/-- The blocks among which today's node walks. -/
@[expose] noncomputable def among (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (k : Nat) (p q : Prop) : Set (Beacon sp.n) :=
  let u := p ∨ q ∨ Φ.viableTree (region sp A Φ k) = ∅
  if u then Φ.tree else region sp A Φ k

/-- **What both know** when they look for a head in slot `k`. `m` is the slot of the votes. -/
structure Moment (sp : Goldilocks.AC.ACParams) (name slot : B → Nat) (who : V ≃ Fin sp.n) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (l : Limits (Place onPayload)) (S : Look V (Place onPayload))
    (D : Declaration sp.n Node) (place : Node → Place onPayload) (k m : Nat)
    (locks : Set (Place onPayload)) (X : Place onPayload) : Prop where
  sees : Sees name slot A.holds A.sampled Φ l
  time : sp.slot t = k
  now : ∀ C ∈ Φ.tree, C.slot ≤ k
  /-- A node has a block no earlier than what the block builds on. -/
  grow : ∀ C ∈ Φ.tree, ∀ E ∈ Φ.tree, ∀ st, ChildBinds C E st →
    A.targetStamp ⟨C.root, st⟩ ≤ A.targetStamp ⟨E.root, .pending⟩
  votes : SameVotes name who Φ S D place
  fits : Fit Φ m D
  /-- Both walks start at `X`. -/
  highest : IsGreatest (insert l.root locks) X
  start : node name X = AC.anchor sp (AC.unlock sp A Φ t D m) Φ t

theorem stamp_side (x : Nat) : A.targetStamp ⟨x, .empty⟩ = A.targetStamp ⟨x, .pending⟩ := by
  unfold State.targetStamp
  simp

theorem stamp_full (x : Nat) : A.targetStamp ⟨x, .pending⟩ ≤ A.targetStamp ⟨x, .full⟩ := by
  unfold State.targetStamp
  simp

omit [OrderBot B] in
/-- What lies below something in time is in time. -/
theorem inTime_down
    (grow : ∀ C ∈ Φ.tree, ∀ E ∈ Φ.tree, ∀ st, ChildBinds C E st →
      A.targetStamp ⟨C.root, st⟩ ≤ A.targetStamp ⟨E.root, .pending⟩) {x y : Node}
    (he : RefinedEdge Φ x y) (hy : InTime sp A Φ k y) : InTime sp A Φ k x := by
  have he' := he
  obtain ⟨C, hC, eC, ⟨h1, h2, h3⟩ | ⟨h1, E, hE, eE, hb⟩⟩ := he
  · -- from a block to a side of it
    obtain ⟨x, sx⟩ := x
    obtain ⟨y, sy⟩ := y
    obtain rfl : sx = .pending := h1
    obtain rfl : y = x := h2.trans eC
    rcases hy with hy | ⟨E, hE, hs, hy⟩
    · refine .inl (lt_of_le_of_lt ?_ hy)
      cases sy
      exacts [absurd rfl h3, stamp_full _, (stamp_side _).ge]
    · refine .inr ⟨E, hE, hs, ?_⟩
      rw [ite_eq_right (by simp)]
      by_cases hf : sy = .full
      · rw [ite_eq_left hf] at hy
        exact .head he' hy
      · rwa [ite_eq_right hf] at hy
  · obtain ⟨x, sx⟩ := x
    obtain ⟨y, sy⟩ := y
    obtain rfl : sy = .pending := h1
    obtain rfl : C.root = x := eC
    obtain rfl : E.root = y := eE
    rcases hy with hy | ⟨G, hG, hs, hy⟩
    · exact .inl ((grow C hC E hE sx hb).trans_lt hy)
    · refine .inr ⟨G, hG, hs, ?_⟩
      rw [ite_eq_right (by simp)] at hy
      have h4 : Extends Φ ⟨C.root, sx⟩ ⟨G.root, .pending⟩ := .head he' hy
      by_cases hf : sx = .full
      · rwa [ite_eq_left hf]
      · rw [ite_eq_right hf]
        have h5 : sx ≠ .pending := fun h5 => by subst h5; exact hb.2.2
        exact .head ⟨C, hC, rfl, .inl ⟨rfl, rfl, h5⟩⟩ h4

namespace Moment

variable {m : Nat} {locks : Set (Place onPayload)} {X : Place onPayload}
  (M : Moment sp name slot who A Φ t l S D place k m locks X) {p q : Prop}
include M

omit [Finite V] [OrderBot B] in
theorem goes_down {x y : Node} (he : RefinedEdge Φ x y) (hy : Goes sp A Φ k p q y) :
    Goes sp A Φ k p q x := fun h => inTime_down M.grow he (hy h)

omit [Finite V] [OrderBot B] in
theorem region_iff {C : Beacon sp.n} (hC : C ∈ Φ.tree) :
    C ∈ region sp A Φ k ↔ InTime sp A Φ k ⟨C.root, .pending⟩ := by
  have h := M.sees
  unfold region InTime
  rw [ite_eq_right (by simp)]
  refine ⟨fun h1 => h1.2.imp_right fun ⟨E, hE, hs, h2⟩ => ⟨E, hE, hs, ?_⟩,
    fun h1 => ⟨hC, h1.imp_right fun ⟨E, hE, hs, h2⟩ => ⟨E, hE, hs, ?_⟩⟩⟩ <;>
  · obtain ⟨c, hc⟩ := h.named C hC
    obtain ⟨e, he⟩ := h.named E hE
    have h3 := h.anc_iff hC hE hc.symm he.symm
    have h4 := h.extends_iff (X := ⟨c, .open⟩) (Y := ⟨e, .open⟩) ⟨C, hC, hc.symm⟩ ⟨E, hE, he.symm⟩
    rw [open_le, ← h3] at h4
    have e1 : node (onPayload := onPayload) name ⟨c, .open⟩ = ⟨C.root, .pending⟩ := by
      rw [← hc]; rfl
    have e2 : node (onPayload := onPayload) name ⟨e, .open⟩ = ⟨E.root, .pending⟩ := by
      rw [← he]; rfl
    rw [e1, e2] at h4
    first | exact h4.2 h2 | exact h4.1 h2

theorem among_eq : among sp A Φ k p q = {C ∈ Φ.tree | Goes sp A Φ k p q ⟨C.root, .pending⟩} := by
  ext C
  unfold among
  dsimp only
  by_cases hf : p ∨ q ∨ Φ.viableTree (region sp A Φ k) = ∅
  · rw [ite_eq_left hf]
    exact ⟨fun h => ⟨h, fun h1 => absurd hf h1⟩, fun h => h.1⟩
  · rw [ite_eq_right hf]
    exact ⟨fun h => ⟨h.1, fun _ => (M.region_iff h.1).1 h⟩, fun h => (M.region_iff h.1).2 (h.2 hf)⟩

/-- What today's node may cross in its vote domain. -/
theorem frozen_iff {Y : Place onPayload} :
    (AC.domain sp A Φ (among sp A Φ k p q) (node name Y) ∧ ((p ∨ q ∨ Φ.viableTree (region sp A Φ k) = ∅) ∨
      (node name Y).status ≠ .full ∨
        A.targetStamp (node name Y) < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp k) ∨
          ∃ C ∈ Φ.tree, C.slot = k ∧ Extends Φ (node name Y) ⟨C.root, .pending⟩)) ↔
      Y ∈ (only name l (Goes sp A Φ k p q)).cross := by
  rw [M.sees.cross_iff (fun _ _ => M.goes_down), M.among_eq]
  refine and_congr_right fun ⟨C, hC, eC, _⟩ => ?_
  by_cases hf : p ∨ q ∨ Φ.viableTree (region sp A Φ k) = ∅
  · exact iff_of_true (.inl hf) fun h => absurd hf h
  have h1 : InTime sp A Φ k ⟨C.root, .pending⟩ := hC.1.2 hf
  constructor
  · rintro (h | h | h) _
    · exact absurd h hf
    · unfold InTime at h1 ⊢
      rw [ite_eq_right (by simp)] at h1
      rw [ite_eq_right h, ← eC]
      refine h1.imp_left fun h2 => ?_
      have : A.targetStamp (node name Y) = A.targetStamp ⟨C.root, .pending⟩ := by
        rw [show node name Y = ⟨C.root, (node name Y).status⟩ from by rw [eC]]
        revert h
        cases (node name Y).status
        exacts [fun _ => rfl, fun h => absurd rfl h, fun _ => stamp_side _]
      rwa [this]
    · unfold InTime
      by_cases hs : (node name Y).status = .full
      · rwa [ite_eq_left hs]
      · rw [ite_eq_right hs]
        refine h.imp_right fun ⟨E, hE, he, h2⟩ => ⟨E, hE, he, .trans ?_ h2⟩
        by_cases hp : (node name Y).status = .pending
        · rw [← hp]
        · exact .single ⟨C, hC.1.1, eC, .inl ⟨rfl, eC.symm, hp⟩⟩
  · intro h
    have h := h hf
    unfold InTime at h
    by_cases hs : (node name Y).status = .full
    · rw [ite_eq_left hs] at h
      exact .inr (.inr h)
    · exact .inr (.inl hs)

/-- The start of the walk is a block of the frame. -/
theorem start_in : In name Φ X := by
  rcases AC.anchor_cases (sp := sp) (A := AC.unlock sp A Φ t D m) (Φ := Φ) (t := t) with h | ⟨l, hl, h⟩
  · rw [← M.start] at h
    exact ⟨Φ.F, M.sees.ok.rooted.1, (congrArg Node.root h).symm⟩
  · obtain ⟨C, hC, e⟩ := AC.live_root hl
    exact ⟨C, hC, e.trans (congrArg Node.root (h.trans M.start.symm))⟩

/-- The votes of a slot say nothing about the payload of its block. -/
theorem sides_tie {c : B} {C : Beacon sp.n} (hC : C ∈ Φ.tree) (eC : C.root = name c)
    (hm : C.slot = m) : D.score (Extends Φ ⟨C.root, .empty⟩) true =
      D.score (Extends Φ ⟨C.root, .full⟩) true := by
  have h := M.sees
  have none : ∀ q : Payload, q ≠ .open →
      support S.resolved S.all (⟨c, q⟩ : Place onPayload) = ∅ := by
    intro q hq
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨⟨Y, hY, hle⟩, -⟩
    obtain ⟨y, hy, -, rfl⟩ := (M.votes.resolved x Y).1 hY
    obtain ⟨h1, G, hG, eG⟩ := M.votes.known y hy
    have e1 : G.root = y.target.root := eG.trans (congrArg Node.root h1)
    obtain ⟨h2, h3⟩ := M.fits y hy G hG e1
    rcases (block_le hle).eq_or_lt with e | e
    · obtain rfl : G = C := h.ok.coherent.1 hG hC (eG.trans ((congrArg name e.symm).trans eC.symm))
      have h4 := (same_block hle e).resolve_left hq
      have h5 := h3 hm
      rw [← h1, ← h4] at h5
      exact hq (status_pending.1 h5)
    · have h4 := Goldilocks.Anc.slot_le h.ok.coherent ((h.anc_iff hC hG eC eG).2 (block_le hle))
      have h5 := h4.2 fun e' => e.ne (h.inj (eC.symm.trans ((congrArg _ e').trans eG)))
      omega
  have key : ∀ q : Payload, q ≠ .open → D.score (Extends Φ ⟨C.root, status q⟩) true =
      (votedTwice S.all).ncard := by
    intro q hq
    have := M.votes.score_eq h (X := ⟨c, q⟩) ⟨C, hC, eC⟩ 0
    rw [show node name (⟨c, q⟩ : Place onPayload) = ⟨C.root, status q⟩ by rw [eC]; rfl] at this
    rw [← this]
    unfold score
    rw [none q hq, Set.union_empty]
  exact (key .missed (by decide)).trans (key .paid (by decide)).symm

/-- **Both settle a payload in the same way**, when a proposer or a voter looks. -/
theorem settles_iff (hk : k = m + 1) {came : V → (s time : Nat) → B → Prop} {v : V}
    {ptc : PtcCount sp.n} {fresh : Prop} {c : B} {C : Beacon sp.n} (hC : C ∈ Φ.tree)
    (eC : C.root = name c) (hf : C.slot ≠ m → fresh)
    (hcame : C.slot = m → (came v m S.time c ↔ fresh ∧ directMajority C ptc)) :
    Settles slot name came v m S c ↔ fresh ∧ Picks Φ k D ptc C := by
  have h := M.sees
  unfold Settles Picks
  dsimp only
  rw [h.slot c C hC eC]
  by_cases hm : C.slot = m
  · rw [ite_eq_left (show C.slot + 1 = k by omega), M.sides_tie hC eC hm]
    simp only [hm, true_implies, ne_eq, not_true, false_implies, and_true, lt_self_iff_false,
      true_and, false_or]
    exact hcame hm
  · rw [ite_eq_right (show ¬ C.slot + 1 = k by omega)]
    simp only [hm, false_implies, ne_eq, not_false_iff, true_implies, true_and, hf hm]
    have key : ∀ q : Payload, score (fun _ A => A.ncard) m S (⟨c, q⟩ : Place onPayload) =
        D.score (Extends Φ ⟨C.root, status q⟩) true := fun q =>
      (M.votes.score_eq h (X := ⟨c, q⟩) ⟨C, hC, eC⟩ m).trans (by rw [eC]; rfl)
    change (heard S.all).ncard < 2 * score (fun _ A => A.ncard) m S (⟨c, .paid⟩ : Place onPayload) ∧
      score (fun _ A => A.ncard) m S (⟨c, .missed⟩ : Place onPayload) ≤
        score (fun _ A => A.ncard) m S (⟨c, .paid⟩ : Place onPayload) ↔ _
    rw [key, key, M.votes.heard_card]
    rfl

end Moment

/-! ## The walk of today's node -/

/-- **The nodes that today's walk may cross.** `a` is where it starts. -/
@[expose] def crosses (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (k : Nat)
    (a : Node) (p q : Prop) (x : Node) : Prop :=
  let S := among sp A Φ k p q
  let frozen := fun x => AC.domain sp A Φ S x ∧ ((p ∨ q ∨ Φ.viableTree (region sp A Φ k) = ∅) ∨
    x.status ≠ .full ∨ A.targetStamp x < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp k) ∨
      ∃ C ∈ Φ.tree, C.slot = k ∧ Extends Φ x ⟨C.root, .pending⟩)
  let start := fun (x : Node) => x.root = a.root ∧ x.status ≠ .pending ∧
    AC.beacon sp Φ a ∉ Φ.viableTree S ∧ AC.domain sp A Φ Φ.tree x
  (frozen x ∨ start x) ∧ (p ∨ q ∨ AC.freshFullReady sp A Φ k x ∨
    (frozen x ∧ x.status = .full ∧ ¬ AC.domain sp A Φ S ⟨x.root, .empty⟩))

/-- The node got the payload of a block before the freeze of slot `k`: the block, its envelope and
the data. -/
@[expose] def Received (sp : Goldilocks.AC.ACParams) (A : State sp.n) (k : Nat) (C : Beacon sp.n) :
    Prop :=
  (∃ e ∈ A.blocks, e.1 = C ∧ e.2 < Goldilocks.AC.freeze sp k) ∧ ∃ e ∈ A.envelopes, e.1.Binds C id ∧
    e.2 < Goldilocks.AC.freeze sp k ∧ ∃ o ∈ A.observations, o.1 = payloadId C ∧
      o.2 < Goldilocks.AC.freeze sp k

omit [Finite V] [OrderBot B] in
theorem fresh_iff (h : Sees name slot A.holds A.sampled Φ l) {C : Beacon sp.n} (hC : C ∈ Φ.tree) :
    AC.freshFullReady sp A Φ k ⟨C.root, .full⟩ ↔
      (C.slot + 1 = k → AC.fullBound sp A Φ k C ∨ Received sp A k C) := by
  constructor
  · exact fun h1 h2 => h1 C hC h2 rfl
  · intro h1 E hE h2 e
    obtain rfl := h.ok.coherent.1 hE hC (congrArg Node.root e).symm
    exact h1 h2

theorem walk_eq (proposer atPtc : Bool) (hk : sp.slot t = k) :
    let V := AC.views sp A Φ t proposer
    let latest := if atPtc then A.headView Φ k ⊤ else V
    let a := AC.anchor sp (AC.unlock sp A Φ t latest (if atPtc then k else k - 1)) Φ t
    (AC.walk sp A Φ t proposer atPtc).2.1 = headWalk Φ a k V (AC.splitCount sp A Φ k proposer) latest
      (crosses sp A Φ k a (proposer = true) (atPtc = true)) A.holds id Φ.tree.ncard
        (AC.beacon sp Φ a) a.status := by
  subst hk
  unfold AC.walk crosses among region
  dsimp only
  congr!

end Consensus.Layers.Slots.EpbsRules
end
