module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix

/-! # A head walk under a cover of a refined node

`headWalk_cover` (Compat/Carry) drives a walk to a beacon's PENDING node under a cover. A lock
target can also be a FULL or EMPTY node `⟨b, st⟩`; a walk under a cover of that node reaches it
when `b` is old enough that its split is an older split (`headWalk_cover_node`): the split at
`b` then selects `st` by the same counts as every split on the way. The walk itself is
`headWalk_through_edges` (StartPrefix). -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {Φ : Frame n}

/-- **A walk started at a PENDING beacon node is at or below the status its split selects.** -/
theorem headWalk_pending_status (a : Node) (s : Nat) (H V : Declaration n Node)
    (P : Beacon n → PtcCount n) (dom : Node → Prop) (held : Envelope n → Prop) (fuel : Nat)
    {B : Beacon n} (hB : B ∈ Φ.tree) :
    Extends Φ ⟨B.root, chooseStatus Φ a s B H (P B) dom held id V⟩
      (headWalk Φ a s H P V dom held id fuel B .pending) := by
  simpa only [ite_true] using headWalk_extends_status a s H V P dom held fuel B .pending hB

/-- A split node is reached from its own beacon only from PENDING or from itself. -/
theorem status_of_extends_same (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {b : Beacon n} (hb : b ∈ Φ.tree)
    {i st : Status} (h : Extends Φ ⟨b.root, i⟩ ⟨b.root, st⟩) : i = .pending ∨ i = st := by
  by_cases hi : i = .pending
  · exact Or.inl hi
  by_cases hs : st = .pending
  · subst hs
    have := extends_antisymm hTree hRoot h (split_extends hb .pending i (fun h => (h rfl).elim))
    simp only [Node.mk.injEq] at this
    exact (hi this.2).elim
  · exact Or.inr (split_exclusive hRoot hb hi h .refl hs)

namespace AC

variable {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}

open Classical in
/-- **A walk under a cover of a refined node reaches it** (`headWalk_cover` with a node target
`⟨b, st⟩`). Every signer of `S` equivocates in the walk's vote view or holds a resolved vote at
or above `⟨b, st⟩`, fewer participants are outside `S` or equivocating than `S` has members,
every node on the line to `⟨b, st⟩` is in the walk domain, and `b` is older than the walk's slot,
two slots older when `st` is not PENDING, so every split on the way, `b`'s included, is an older
split (no PTC count is read). -/
theorem headWalk_cover_node (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {a : Node} {s : Nat}
    {H V : Declaration sp.n Node} {P : Beacon sp.n → PtcCount sp.n} {dom : Node → Prop}
    {held : Envelope sp.n → Prop} {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot < s)
    {st : Status} (hst : st ≠ .pending → b.slot + 1 < s) (S : Finset (Fin sp.n))
    (hS : ∀ k ∈ S, k ∈ V.participants ∧
      (1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ a ∈ V.held, a.signer = k ∧ a ∈ V.support ∧ Extends Φ ⟨b.root, st⟩ a.target))
    (hCount : (V.participants.filter fun k => k ∉ S ∨
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card)
    (hDom : ∀ x, Extends Φ x ⟨b.root, st⟩ → dom x)
    {B : Beacon sp.n} {i : Status} (hB : B ∈ Φ.tree)
    (hpath : Extends Φ ⟨B.root, i⟩ ⟨b.root, st⟩) :
    Extends Φ ⟨b.root, st⟩ (headWalk Φ a s H P V dom held id Φ.tree.ncard B i) := by
  classical
  have hpart : V.participants.card < 2 * S.card := by
    have hsub : V.participants ⊆ (V.participants.filter fun k => k ∉ S ∨
        1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card) ∪ S := by
      intro k hk
      by_cases hkS : k ∈ S
      · exact Finset.mem_union_right _ hkS
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, Or.inl hkS⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have up {x : Node} (hx : Extends Φ x ⟨b.root, st⟩) :
      S.card ≤ V.score (Extends Φ x) true :=
    (score_bounds_cover hRoot S hS).1 hx
  have down {x : Node} (hx : ¬ Extends Φ x ⟨b.root, st⟩)
      (hx' : ¬ Extends Φ ⟨b.root, st⟩ x) :
      V.score (Extends Φ x) true < S.card :=
    lt_of_le_of_lt ((score_bounds_cover hRoot S hS).2 hx hx') hCount
  -- an older split on the line selects the status towards `⟨b, st⟩`
  have split : ∀ B, B ∈ Φ.tree → B.slot + 1 < s → ∀ st', st' ≠ .pending →
      Extends Φ ⟨B.root, st'⟩ ⟨b.root, st⟩ →
      (∀ u, u ≠ .pending → u ≠ st' → ¬ Extends Φ ⟨b.root, st⟩ ⟨B.root, u⟩) →
      chooseStatus Φ a s B H (P B) dom held id V = st' := by
    intro B hB hBs st' hst' hline hbelow
    have hoff {u : Status} (hu : u ≠ .pending) (hne : u ≠ st') :
        ¬ Extends Φ ⟨B.root, u⟩ ⟨b.root, st⟩ :=
      fun h => hne (split_exclusive hRoot hB hu h hline hst')
    unfold chooseStatus
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    unfold ForkChoice.olderStatus
    dsimp only
    cases st' with
    | pending => exact (hst' rfl).elim
    | full =>
      have hf := up hline
      have he := down (hoff (u := .empty) (by decide) (by decide))
        (hbelow .empty (by decide) (by decide))
      rw [ite_eq_left_of_eq_true _ _
        (eq_true ⟨⟨hDom _ hline, Or.inr (by omega)⟩, Or.inr (by omega)⟩)]
    | empty =>
      have he := up hline
      have hf := down (hoff (u := .full) (by decide) (by decide))
        (hbelow .full (by decide) (by decide))
      rw [ite_eq_right_of_eq_false _ _ (eq_false ?_),
        ite_eq_left_of_eq_true _ _ (eq_true (hDom _ hline))]
      rintro ⟨-, h | h⟩
      · exact h (hDom _ hline)
      · omega
  -- a node of a beacon strictly older than `b` is not above `⟨b, st⟩`
  have below {X : Beacon sp.n} (hX : X ∈ Φ.tree) (hXb : X.slot < b.slot) (u : Status) :
      ¬ Extends Φ ⟨b.root, st⟩ ⟨X.root, u⟩ := fun h => by
    obtain ⟨Y, hY, hYr, hle⟩ := slot_le_of_extends hRoot h hb rfl
    obtain rfl := hRoot hY hX hYr
    omega
  refine headWalk_through_edges hTree hRoot (a₀ := ⟨B.root, i⟩) hb rfl ?_ ?_ (fun hs =>
    split b hb (hst hs) st hs .refl fun u hu hne h => hne (split_exclusive hRoot hb hu .refl h hs))
    _ B i hB .refl hpath ?_
  · intro B C st' hB hC hbind _ hCb
    have hCslot : C.slot ≤ b.slot := by
      obtain ⟨X, hX, hXr, hle⟩ := slot_le_of_extends hRoot hCb hC rfl
      obtain rfl := hRoot hX hb hXr
      exact hle
    have hBb : B.slot < b.slot := by have := hbind.2.1; omega
    have hst' : st' ≠ .pending := fun h => by rw [h] at hbind; exact hbind.2.2
    exact split B hB (by omega) st' hst'
      ((Relation.ReflTransGen.single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩).trans hCb)
      fun u _ _ => below hB hBb u
  · intro B C st' hB hC hbind _ hCb
    have hs := up hCb
    refine ⟨⟨hDom _ hCb, Or.inr (Or.inr (by omega))⟩, fun D hD hbD hDC => ?_⟩
    have hDoff : ¬ Extends Φ ⟨D.root, .pending⟩ ⟨b.root, st⟩ :=
      fun h => hDC (child_unique hRoot hB hD hC hbD hbind h hCb)
    have hDoff' : ¬ Extends Φ ⟨b.root, st⟩ ⟨D.root, .pending⟩ :=
      fun h => hDC (child_unique hRoot hB hD hC hbD hbind .refl (hCb.trans h))
    have := down hDoff hDoff'
    omega
  · have := rank_pending_le hTree (sp := sp) b
    omega

open Classical in
/-- **A three-quarter quorum with fewer than half of the seats faulty is a cover's count.** Let
the participants of `V` be seats, `Q` a set of seats with `3 |seats| ≤ 4 |Q|`, and `F` a set
with `2 |F| < |seats|` containing every signer of `Q` that equivocates in `V`. Then fewer
participants are outside `Q` or equivocating than `Q` has members: the `hCount` of
`headWalk_cover_node` and `walk_proposer_cover` with `S := Q`. -/
theorem cover_count {V : Declaration sp.n Node} (seats Q F : Finset (Fin sp.n))
    (hPart : V.participants ⊆ seats) (hQ : Q ⊆ seats)
    (hQc : 3 * seats.card ≤ 4 * Q.card) (hFc : 2 * F.card < seats.card)
    (hEq : ∀ k ∈ Q, 1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card → k ∈ F) :
    (V.participants.filter fun k => k ∉ Q ∨
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < Q.card := by
  have hsub : (V.participants.filter fun k => k ∉ Q ∨
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card) ⊆ (seats \ Q) ∪ F := by
    intro k hk
    obtain ⟨hp, hk⟩ := Finset.mem_filter.mp hk
    by_cases hkQ : k ∈ Q
    · exact Finset.mem_union_right _ (hEq k hkQ (hk.resolve_left (not_not.mpr hkQ)))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hPart hp, hkQ⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_sdiff_add_card_inter seats Q
  rw [Finset.inter_eq_right.mpr hQ] at h2
  omega

variable {A : State sp.n} {t : Time}

open Classical in
/-- **The proposer's walk head is at or above a covered node.** In the proposer's frame at time
`t`, let `S` cover `⟨b, st⟩` in the proposer's view (`views … true`, the full slot-`(s-1)` view):
each signer equivocates or holds a resolved vote at or above `⟨b, st⟩`, outnumbering the
participants outside `S` or equivocating. If `b` is older than the slot (two slots older when
`st` is not PENDING), the anchor after the unlock is on `⟨b, st⟩`'s line, and every node on that
line is in the proposer's (unrestricted) domain, then the walk head is at or above `⟨b, st⟩`. -/
theorem walk_proposer_cover (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot < sp.slot t) {st : Status}
    (hst : st ≠ .pending → b.slot + 1 < sp.slot t) (S : Finset (Fin sp.n))
    (hS : ∀ k ∈ S, k ∈ (views sp A Φ t true).participants ∧
      (1 < ((views sp A Φ t true).held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ a ∈ (views sp A Φ t true).held, a.signer = k ∧ a ∈ (views sp A Φ t true).support ∧
          Extends Φ ⟨b.root, st⟩ a.target))
    (hCount : ((views sp A Φ t true).participants.filter fun k => k ∉ S ∨
      1 < ((views sp A Φ t true).held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card <
        S.card)
    (hAnchor : Extends Φ ⟨b.root, st⟩
        (anchor sp (unlock sp A Φ t (views sp A Φ t true) (sp.slot t - 1)) Φ t) ∨
      Extends Φ (anchor sp (unlock sp A Φ t (views sp A Φ t true) (sp.slot t - 1)) Φ t)
        ⟨b.root, st⟩)
    (hDom : ∀ x, Extends Φ x ⟨b.root, st⟩ → domain sp A Φ Φ.tree x) :
    Extends Φ ⟨b.root, st⟩ (walk sp A Φ t true).2.1 := by
  classical
  unfold walk
  simp only [Bool.false_eq_true, ↓reduceIte, true_or]
  have hroot := anchor_root (sp := sp) (A := unlock sp A Φ t (views sp A Φ t true)
    (sp.slot t - 1)) (t := t) hF
  generalize anchor sp (unlock sp A Φ t _ _) Φ t = a at hAnchor hroot ⊢
  obtain ⟨hB, hBr⟩ := beacon_spec (sp := sp) hroot
  have ha : (⟨(beacon sp Φ a).root, a.status⟩ : Node) = a := by rw [hBr]
  rcases hAnchor with h | h
  · refine h.trans ?_
    nth_rewrite 1 [← ha]
    exact headWalk_extends _ _ _ _ _ _ _ _ _ _ hB
  · rw [← ha] at h
    exact headWalk_cover_node hTree hRoot hb hbs hst S hS hCount
      (fun x hx => ⟨Or.inl ⟨hDom x hx, trivial⟩, trivial⟩) hB h

end AC

end Consensus.EpbsGoldilocks

end
