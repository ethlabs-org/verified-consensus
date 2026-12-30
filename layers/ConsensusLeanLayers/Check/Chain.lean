module
public import ConsensusLeanLayers.Paper.Glue
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice

public section

/-! # A check that the contracts are the right ones

Not part of the design and not measured. It proves the obligations of the chain and of the paper
level, to be sure that they are true and that the contracts say enough. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Chain
variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B} {k life : Nat}
open Run
theorem size_union_le {size : Nat → Set V → Nat} (h : Counts size) (s A A') : size s (A ∪ A') ≤ size s A + size s A' := by
  have := h.union s A A'; omega

/-! ### Votes that count the same -/

omit [PartialOrder B] [OrderBot B] in
theorem backed_of {S S' : Votes V B} (h : S ⊆ S') : Backed S S' := fun _ _ hX => Or.inl (h hX)
omit [PartialOrder B] [OrderBot B] in
theorem twice_mono {S S' : Votes V B} (h : S ⊆ S') : votedTwice S ⊆ votedTwice S' := fun _ ⟨X, Y, hX, hY, hn⟩ => ⟨X, Y, h hX, h hY, hn⟩
omit [PartialOrder B] [OrderBot B] in
theorem Backed.twice {S S' : Votes V B} (h : Backed S S') : votedTwice S ⊆ votedTwice S' := fun x ⟨X, Y, hX, hY, hn⟩ =>
  (h x X hX).elim (fun h1 => (h x Y hY).elim (fun h2 => ⟨X, Y, h1, h2, hn⟩) id) id
omit [PartialOrder B] [OrderBot B] in
theorem Backed.trans {S S' S'' : Votes V B} (h : Backed S S') (h' : Backed S' S'') : Backed S S'' := fun x X hX =>
  (h x X hX).elim (h' x X) fun h1 => Or.inr (h'.twice h1)
omit [PartialOrder B] [OrderBot B] in
theorem Backed.heard {S S' : Votes V B} (h : Backed S S') : heard S ⊆ heard S' := fun x ⟨X, hX⟩ =>
  (h x X hX).elim (fun h => ⟨X, h⟩) fun ⟨Y, _, hY, _⟩ => ⟨Y, hY⟩
omit [PartialOrder B] [OrderBot B] in
theorem Backed.union {S S' S'' : Votes V B} (h : Backed S S'') (h' : Backed S' S'') : Backed (S ∪ S') S'' := fun x X hX => hX.elim (h x X) (h' x X)
omit [PartialOrder B] [OrderBot B] in
theorem once_iff {S : Votes V B} {x : V} : x ∉ votedTwice S ↔ ∀ X Y, (x, X) ∈ S → (x, Y) ∈ S → X = Y :=
  ⟨fun h X Y hX hY => by_contra fun hn => h ⟨X, Y, hX, hY, hn⟩, fun h ⟨X, Y, hX, hY, hn⟩ => hn (h X Y hX hY)⟩
/-- As `Alike`, for one set of votes. -/
@[expose] def Alike' {V B : Type} (S S' : Votes V B) : Prop := votedTwice S = votedTwice S' ∧
  ∀ x ∉ votedTwice S, ∀ X, (x, X) ∈ S ↔ (x, X) ∈ S'

omit [PartialOrder B] [OrderBot B] in
/-- More votes count the same if the smaller set backs them. -/
theorem alike_of {S S' : Votes V B} (h : S ⊆ S') (h' : Backed S' S) : Alike' S S' :=
  ⟨(twice_mono h).antisymm h'.twice, fun x hx X => ⟨fun hX => h hX, fun hX => (h' x X hX).resolve_right hx⟩⟩
omit [PartialOrder B] [OrderBot B] in
theorem alike_all {T : Set B} {S S' : Look V B} (h : Alike T S S') : heard S.all = heard S'.all := by
  ext x
  by_cases hx : x ∈ votedTwice S.all
  · obtain ⟨X, _, hX, _⟩ := id hx
    obtain ⟨Y, _, hY, _⟩ := h.1 ▸ hx
    exact ⟨fun _ => ⟨Y, hY⟩, fun _ => ⟨X, hX⟩⟩
  · exact exists_congr fun X => (h.2 x hx X).1
omit [OrderBot B] in
theorem Alike.support {T : Set B} {S S' : Look V B} (h : Alike T S S') {C : B} (hC : ∀ X, C ≤ X → X ∈ T) : support S.resolved S.all C = support S'.resolved S'.all C := by
  ext x
  by_cases hx : x ∈ votedTwice S.all
  · exact ⟨fun h1 => absurd hx (once_iff.2 h1.2), fun h1 => absurd (h.1 ▸ hx) (once_iff.2 h1.2)⟩
  · exact and_congr (exists_congr fun X => and_congr_left fun hX => (h.2 x hx X).2 (hC X hX))
      ⟨fun _ => once_iff.1 (h.1 ▸ hx), fun _ => once_iff.1 hx⟩
omit [OrderBot B] in
theorem Alike.majority {T : Set B} {S S' : Look V B} (h : Alike T S S') {size : Nat → Set V → Nat} {s : Nat} {C : B} (hC : ∀ X, C ≤ X → X ∈ T) :
    Majority size s S.resolved S.all C ↔ Majority size s S'.resolved S'.all C := by
  unfold Majority
  rw [alike_all h, h.support hC]

theorem genuine_of (h : r.Follows P) {v s d} {S : Votes V B} (hS : Backed S (r.seen v s d)) {x X} (hX : (x, X) ∈ S) :
    (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x) := by
  rcases hS x X hX with h1 | ⟨Y, Z, hY, hZ, hn⟩
  · exact h.genuine v s d x X h1
  · have g := h.genuine v s d x Y hY
    exact ⟨g.1, fun hx => absurd ((g.2 hx).trans ((h.genuine v s d x Z hZ).2 hx).symm) hn⟩
omit [OrderBot B] in
theorem look_sub {v s d t} : (r.look v s d t).resolved ⊆ (r.look v s d t).all := fun _ h => h.1
omit [OrderBot B] in
theorem view_sub {b : Ballot V B} {v s} : (r.view b v s).resolved ⊆ (r.view b v s).all :=
  Set.union_subset_union look_sub (Set.image_mono fun _ h => h.1)
theorem root_mono (h : r.Follows P) {v t t'} (ht : t ≤ t') : r.root v t ≤ r.root v t' := by
  rw [h.roots, h.roots]; exact h.climbs v _ _ ht
theorem resolved_mono (h : r.Follows P) {v s d d' t t'} (hv : v ∈ r.up s d') (hd : d ≤ d') (h6 : d' ≤ 6) (ht : t' ≤ t) :
    (r.look v s d t).resolved ⊆ (r.look v s d' t').resolved :=
  fun _ hx => ⟨h.keeps s d' h6 v hv d hd hx.1, h.stores v _ _ (by omega) hx.2.1, (root_mono h ht).trans hx.2.2⟩
/-- What a node uses is backed by what it has. -/
theorem view_le (h : r.Follows P) {v s} (hv : v ∈ r.up s 5) : Backed (r.view P.ballot v s).all (r.seen v s 5) :=
  (backed_of (h.keeps s 5 (by omega) v hv 3 (by omega))).union (by rintro x X ⟨y, hy, he⟩; obtain ⟨_, _, h3⟩ := hy; rw [he] at h3; exact h3)
/-! ### Runs in which every node has every block -/

omit [PartialOrder B] [OrderBot B] in
theorem among_one (s v S) : (oneProposal (V := V) (B := B)).takes s v S ⊆ S := fun Q hQ => by
  rw [show S = {Q} from hQ]; rfl

theorem look_full (h : ∀ v t, r.has v t = Set.univ) (h0 : ∀ v t, r.root v t = ⊥) {v s d t} : r.look v s d t = full (r.seen v s d) t := by
  simp [Run.look, full, h, h0]
theorem view_full (h : ∀ v t, r.has v t = Set.univ) (h0 : ∀ v t, r.root v t = ⊥) {b : Ballot V B} {v s} (hb : ∀ s v S, b.takes s v S ⊆ S) (hQ : ∀ Q ∈ r.received (s + 1) v, Q.votes.resolved = Q.votes.all) :
    r.view b v s = full (r.seen v s 3 ∪ Prod.snd '' r.taken b v s) (4 * s + 5) := by
  have e : {x ∈ r.taken b v s | x.2 ∈ x.1.votes.resolved ∧ x.2.2 ∈ r.has v (4 * s + 5) ∧ r.root v (4 * s + 5) ≤ x.2.2} = r.taken b v s :=
    Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, by rw [hQ _ (hb _ _ _ hx.1)]; exact hx.2.1, h v _ ▸ trivial, (h0 v _).le.trans bot_le⟩⟩
  unfold Run.view
  rw [look_full h h0, e]
  rfl


theorem countingWorks : CountingWorks := by
  intro V B _ _ _ P r hc h
  have all : ∀ s C, r.OnTime P.toCount s → (r.outcome P).AllVoteFor s C → ∀ v ∈ r.up s 2, ∀ t, 4 * s + 2 ≤ t → (r.outcome P).AllVoteFor s (P.root v t) → ∀ w d (E S : Votes V B),
    (r.look v s 2 t).resolved ⊆ E → Backed S (r.seen w s d) → Majority P.size s E S C := by
    intro s C hs hC v hv t ht hrt w d E S h2 h6
    have s1 : r.voters s ⊆ support E S C := fun x hx =>
      ⟨⟨_, h2 ⟨hs.arrive x hx v hv, hs.blocks x hx v hv ((h.climbs v _ _ ht).trans (hrt x hx)), (h.roots v t).le.trans (hrt x hx)⟩, hC x hx⟩, fun X Y hX hY =>
        ((genuine_of h h6 hX).2 hx).trans ((genuine_of h h6 hY).2 hx).symm⟩
    have s2 : heard S ⊆ r.voters s ∪ r.others s := fun x ⟨X, hX⟩ => (genuine_of h h6 hX).1
    have h4 := hc.mono s _ _ s1
    have h5 := hc.mono s _ _ s2
    have h7 := size_union_le hc s (r.voters s) (r.others s)
    have h8 := hs.majority
    unfold Majority; omega
  -- who voted twice in the smaller set of votes also did in the larger one
  have lift : ∀ s (E E' S S' : Votes V B) C, (∀ x X, (x, X) ∈ E → C ≤ X → (x, X) ∈ E' ∨ x ∈ votedTwice S') → Backed S' S → Majority P.size s E S C → Majority P.size s E' S' C := by
    intro s E E' S S' C he hs hC
    have h1 : heard S' ⊆ heard S := hs.heard
    have h2 : support E S C ⊆ support E' S' C := fun x ⟨⟨X, hX, hCX⟩, hv⟩ =>
      have hx : x ∉ votedTwice S' := fun hx => once_iff.2 hv (hs.twice hx)
      ⟨⟨X, (he x X hX hCX).resolve_right hx, hCX⟩, once_iff.1 hx⟩
    have h3 := hc.mono s _ _ h1
    have h4 := hc.mono s _ _ h2
    unfold Majority at hC ⊢; omega
  have voter : ∀ s C, r.OnTime P.toCount s → ∀ v ∈ r.awake s, Majority P.size s (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C →
      ∃ x ∈ r.voters s, C ≤ r.vote s x := by
    intro s C hs v hv hC
    by_contra hn
    have gen := fun x X (hX : (x, X) ∈ r.seen v s 2) => h.genuine v s 2 x X hX
    have s1 : support (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C ⊆ r.others s := fun x ⟨⟨X, hX, hCX⟩, _⟩ =>
      (gen x X hX.1).1.resolve_left fun hx => hn ⟨x, hx, (gen x X hX.1).2 hx ▸ hCX⟩
    have s2 : r.voters s ⊆ heard (r.seen v s 6) := fun x hx => ⟨_, h.keeps s 6 le_rfl v hv 2 (by omega) (hs.arrive x hx v (h.before s 2 6 (by omega) hv))⟩
    have s3 : support (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C ⊆ heard (r.seen v s 6) := fun x ⟨⟨X, hX, _⟩, _⟩ => ⟨X, h.keeps s 6 le_rfl v hv 2 (by omega) hX.1⟩
    have s4 : r.voters s ∩ support (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨hx, ⟨X, hX, hCX⟩, _⟩ =>
      hn ⟨x, hx, (gen x X hX.1).2 hx ▸ hCX⟩
    have h1 := hc.mono s _ _ s1
    have h2 := hc.mono s _ _ (Set.union_subset s2 s3)
    have h3 := hc.union s (r.voters s) (support (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C)
    rw [s4, hc.empty] at h3
    have h4 := hs.majority
    unfold Majority at hC
    omega
  refine ⟨fun s hs => ?_, voter, fun s S C D hsub hC hD => ?_, all, fun s C v hv hC => ?_, fun s C hs v hv hC w hw hrt => ?_⟩
  · by_contra hn
    have h := hs.majority
    rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at h
    omega
  · have s1 : ∀ C, support S.resolved S.all C ⊆ heard S.all := fun _ _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, hsub hX⟩
    obtain ⟨v, ⟨⟨X, hX, hCX⟩, hv⟩, ⟨Y, hY, hDY⟩, -⟩ : (support S.resolved S.all C ∩ support S.resolved S.all D).Nonempty := by
      by_contra hn
      have h1 := hc.union s (support S.resolved S.all C) (support S.resolved S.all D)
      have h2 := hc.mono s _ _ (Set.union_subset (s1 C) (s1 D))
      rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at h1
      unfold Majority at hC hD; omega
    exact h.tree _ _ X hCX (hv X Y (hsub hX) (hsub hY) ▸ hDY)
  · exact lift s _ _ _ _ C (fun x X hX _ => Or.inl (Or.inl (resolved_mono h (h.before s 3 6 (by omega) hv) (by omega) (by omega) (by omega) hX)))
      ((view_le h (h.before s 5 6 (by omega) hv)).trans (backed_of (h.keeps s 6 le_rfl v hv 5 (by omega)))) hC
  · obtain ⟨b1, b2⟩ := hs.relay 2 le_rfl (by omega) v (h.before s 2 6 (by omega) hv) w (h.before s 3 5 (by omega) hw) (by omega)
    refine ⟨?_, ?_⟩
    swap
    · obtain ⟨x, ⟨X, hX, hCX⟩, _⟩ : (support (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C).Nonempty := by
        by_contra hn
        rw [Majority, Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at hC
        omega
      exact ⟨X, b2 X hX.2.1 ((h.climbs w _ _ (by omega)).trans (hrt.trans hCX)), hCX⟩
    exact lift s _ _ _ _ C (fun x X hX hCX => (b1 x X hX.1).imp (fun h1 => Or.inl ⟨h1, b2 X hX.2.1 ((h.climbs w _ _ (by omega)).trans (hrt.trans hCX)), (h.roots w _).le.trans (hrt.trans hCX)⟩) fun h1 => twice_mono Set.subset_union_left h1)
      ((view_le h hw).trans (hs.relay 5 (by omega) le_rfl w hw v hv (by omega)).1) hC

theorem awake_of (h : r.Follows P) {s v R} (hR : r.result v s = some R) : v ∈ r.awake s := by
  by_contra hv; rw [h.asleep s v hv] at hR; exact Option.some_ne_none R hR.symm
theorem used_view {v s} (hv : v ∈ r.up s 5) : r.used P.ballot v s = r.view P.ballot v s :=
  congrArg₂ (fun a b => (⟨a, b, 4 * s + 5⟩ : Look V B)) (Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, hv⟩⟩) (Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, hv⟩⟩)
theorem one_down (ht : Tree B) {X X' Y Y' : B} (h : OneChain X X') (h1 : Y ≤ X) (h2 : Y' ≤ X') : OneChain Y Y' :=
  h.elim (fun h => ht _ _ X' (h1.trans h) h2) fun h => ht _ _ X h1 (h2.trans h)
/-- What all voters voted for is on one chain. -/
theorem both (h : r.Follows P) (c : r.Counted P) {s} (hs : r.OnTime P.toCount s) {C D} (hC : (r.outcome P).AllVoteFor s C)
    (hD : (r.outcome P).AllVoteFor s D) : OneChain C D :=
  let ⟨x, hx⟩ := c.someone s hs
  h.tree _ _ _ (hC x hx) (hD x hx)
/-- Every root is followed that a node has until it counts the slot. -/
@[expose] def _root_.Consensus.Layers.Chain.Run.RootsFollowed (r : Run V B) (P : Parts V B) (s : Nat) : Prop := ∀ v, (r.outcome P).AllVoteFor s (P.root v (4 * (s + 1) + 2))
theorem followed_at (h : r.Follows P) {s} (hR : r.RootsFollowed P s) {v t} (ht : t ≤ 4 * (s + 1) + 2) : (r.outcome P).AllVoteFor s (P.root v t) :=
  fun x hx => (h.climbs v _ _ ht).trans (hR v x hx)
/-- The vote after a good slot. -/
theorem maj_next (h : r.Follows P) (c : r.Counted P) {t C v} (ht : r.OnTime P.toCount t) (hR : r.RootsFollowed P t) (hC : (r.outcome P).AllVoteFor t C)
    (hv : v ∈ r.up t 5) : Majority P.size t (r.view P.ballot v t).resolved (r.view P.ballot v t).all C :=
  c.all t C ht hC v (h.before t 2 5 (by omega) hv) (4 * t + 5) (by omega) (followed_at h hR (by omega)) v 5 _ _ ((resolved_mono h (h.before t 3 5 (by omega) hv) (by omega) (by omega) le_rfl).trans Set.subset_union_left) (view_le h hv)
/-- What all voted for, a node has in time. -/
theorem vote_there (h : r.Follows P) (c : r.Counted P) {t C v} (ht : r.OnTime P.toCount t) (hC : (r.outcome P).AllVoteFor t C) (hv : v ∈ r.up t 5)
    (hR : (r.outcome P).AllVoteFor t (P.root v (4 * t + 2))) : ∃ W ∈ r.has v (4 * t + 3), C ≤ W :=
  let ⟨x, hx⟩ := c.someone t ht
  ⟨_, h.stores v _ _ (by omega) (ht.blocks x hx v (h.before t 2 5 (by omega) hv) (hR x hx)), hC x hx⟩
/-- After a slot on time, a voter is ready if every lock lies below a vote of that slot. -/
theorem ready_in (h : r.Follows P) {t v} (ht : r.OnTime P.toCount t) (hv : v ∈ r.up t 5)
    (hL : ∀ u, ∀ t' ≤ t, ∀ X ∈ P.holds r u t', ∃ x ∈ r.voters t, X ≤ r.vote t x) : r.Ready P v t := fun u t' ht' X hX hR =>
  let ⟨x, hx, h1⟩ := hL u t' ht' X hX
  ⟨_, h.stores v _ _ (by omega) (ht.blocks x hx v (h.before t 2 5 (by omega) hv) ((h.climbs v _ _ (by omega)).trans (hR.trans h1))), h1⟩
/-- If all locks are followed, every voter is ready. -/
theorem ready_of (h : r.Follows P) (c : r.Counted P) {t v} (ht : r.OnTime P.toCount t) (hL : r.LocksFollowed P t) (hR : r.RootsFollowed P t) (hv : v ∈ r.up t 5) :
    r.Ready P v t := fun u t' ht' X hX _ => vote_there h c ht (hL u t' ht' X hX) hv (followed_at h hR (by omega))

/-- What a node found has a majority for all in the next slot, if roots are followed. -/
theorem found_view (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) {s} (hs : r.Good P.toCount s)
    (hf : r.RootsFollowed P s) {C} (hC : r.Found s C) {w} (hw : w ∈ r.up s 5) :
    Majority P.size s (r.view P.ballot w s).resolved (r.view P.ballot w s).all C ∧ ∃ W ∈ r.has w (4 * s + 3), C ≤ W := by
  have all : ∀ {C}, (r.outcome P).AllVoteFor s C → Majority P.size s (r.view P.ballot w s).resolved (r.view P.ballot w s).all C ∧ ∃ W ∈ r.has w (4 * s + 3), C ≤ W :=
    fun hC => ⟨maj_next h c hs.toOnTime hf hC hw, vote_there h c hs.toOnTime hC hw (followed_at h hf (by omega))⟩
  obtain ⟨v, R, hR, hCR⟩ := hC
  have hv := awake_of h hR
  have hm := q.sound v s R C hR hCR
  -- both have a majority at `v`
  have hr := followed_at h hf (v := w) (t := 4 * s + 5) (by omega)
  rcases c.one s (⟨r.seen v s 6, (r.look v s 2 (4 * s + 6)).resolved, 0⟩ : Look V B) _ _ (fun _ hx => h.keeps s 6 le_rfl v hv 2 (by omega) hx.1) hm (c.all s _ hs.toOnTime hr v (h.before s 2 6 (by omega) hv) (4 * s + 6) (by omega) (followed_at h hf (by omega)) v 6 _ _ le_rfl (backed_of le_rfl)) with h1 | h1
  · exact all fun x hx => h1.trans (hr x hx)
  · exact c.passed s C hs v hv hm w hw h1
theorem voter_head (h : r.Follows P) {s v} (hv : v ∈ r.voters (s + 1)) :
    ∃ H ∈ P.heads v s (r.locks P v (s + 1)) (r.view P.ballot v s), P.ballot.picks (s + 1) v (r.open P v s) H (r.vote (s + 1) v) := by
  obtain ⟨H, hH, hp, _⟩ := h.votes s v hv
  refine ⟨H, ?_, hp⟩
  rw [Run.locks, used_view (h.joined s hv)]
  exact hH
theorem vote_majority (h : r.Follows P) (q : r.Reading P) (hb : Balloting P.ballot) {s v} (hv : v ∈ r.voters (s + 1)) {C}
    (hC : Majority P.size s (r.view P.ballot v s).resolved (r.view P.ballot v s).all C) (hX : ∀ X ∈ r.locks P v (s + 1), OneChain C X) (hc : q.clear (s + 1) C) (ha : q.able v s C) :
    C ≤ r.vote (s + 1) v := by
  obtain ⟨H, hH, hp⟩ := voter_head h hv
  exact (q.reaches s v C _ (Or.inr ⟨h.joined s hv, rfl, ha⟩) _ H hH hC hX hc).trans (hb.up _ _ _ _ _ (fun Q hQ => (h.onParent _ _ Q hQ.1).1) hp)
theorem vote_locks (h : r.Follows P) (q : r.Reading P) (hb : Balloting P.ballot) {s v} (hv : v ∈ r.voters (s + 1)) {X}
    (hX : X ∈ r.locks P v (s + 1)) : X ≤ r.vote (s + 1) v := by
  obtain ⟨H, hH, hp⟩ := voter_head h hv
  exact ((q.aboveLocks v s _ _ H hH).2 X hX).trans (hb.up _ _ _ _ _ (fun Q hQ => (h.onParent _ _ Q hQ.1).1) hp)
theorem vote_root (h : r.Follows P) (q : r.Reading P) (hb : Balloting P.ballot) {s v} (hv : v ∈ r.voters (s + 1)) : P.root v (4 * s + 5) ≤ r.vote (s + 1) v := by
  obtain ⟨H, hH, hp⟩ := voter_head h hv
  exact (q.aboveLocks v s _ _ H hH).1.trans (hb.up _ _ _ _ _ (fun Q hQ => (h.onParent _ _ Q hQ.1).1) hp)
theorem root_one (h : r.Follows P) (q : r.Reading P) {s C} (hC : r.Uncontested P s C) (v) : OneChain C (P.root v (4 * s + 2)) := by
  rcases q.fromLock v s with h0 | ⟨u, t, h1, X, hX, h2⟩
  · exact h0 ▸ Or.inr bot_le
  · exact one_down h.tree (hC u t h1 X hX) le_rfl h2
/-- **What all voters voted for is in every result**, if it is clear and does not lie below the
root. -/
theorem in_result (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) {s C v} (hs : r.OnTime P.toCount s) (hC : (r.outcome P).AllVoteFor s C)
    (hcl : q.clear (s + 1) C) (one : OneChain C (P.root v (4 * s + 6))) (hv : v ∈ r.awake s) : (∃ R, r.result v s = some R ∧ C ≤ R) ∨ C < P.root v (4 * s + 6) := by
  rcases em (P.root v (4 * s + 6) ≤ C) with h1 | h1
  · exact Or.inl (q.complete s v hv C (c.all s C hs hC v (h.before s 2 6 (by omega) hv) _ (by omega) (fun x hx => h1.trans (hC x hx)) v 6 _ _ le_rfl (backed_of le_rfl)) hcl h1)
  · exact Or.inr ((one.resolve_right h1).lt_of_not_ge h1)
/-- So it is in every output. -/
theorem in_output (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) {s C v} (hs : r.OnTime P.toCount s) (hC : (r.outcome P).AllVoteFor s C)
    (hcl : q.clear (s + 1) C) (one : OneChain C (P.root v (4 * s + 6))) (hv : v ∈ r.awake s) : ∃ R, r.Outputs P v s R ∧ C ≤ R := by
  rcases in_result h c q hs hC hcl one hv with ⟨R, hR, h1⟩ | h1
  · exact ⟨R, Or.inl hR, h1⟩
  rcases e : r.result v s with _ | R
  · rcases q.falls v s with h2 | ⟨-, h2⟩
    · exact ⟨_, Or.inr ⟨e, hv, h2⟩, h1.le⟩
    · exact absurd (h2 ▸ h1) not_lt_bot
  · exact ⟨R, Or.inl e, h1.le.trans (q.aboveRoot v s R e)⟩
/-- If there is a result, it extends what all voted for. -/
theorem result_has (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) {s C v R} (hs : r.OnTime P.toCount s) (hC : (r.outcome P).AllVoteFor s C)
    (hu : r.Uncontested P (s + 1) C) (hR : r.result v s = some R) : C ≤ R := by
  rcases in_result h c q hs hC (q.isClear _ _ hu) (root_one h q hu v) (awake_of h hR) with ⟨R', hR', h1⟩ | h1
  · exact Option.some.inj (hR.symm.trans hR') ▸ h1
  · exact h1.le.trans (q.aboveRoot v s R hR)
/-- A node outputs one block only. -/
theorem outputs_one {v s R R'} (hR : r.Outputs P v s R) (hR' : r.Outputs P v s R') : R = R' := by
  rcases hR with h1 | ⟨h1, -, h2⟩ <;> rcases hR' with h3 | ⟨h3, -, h4⟩
  · exact Option.some.inj (h1.symm.trans h3)
  · cases h1.symm.trans h3
  · cases h1.symm.trans h3
  · exact Option.some.inj (h2.symm.trans h4)
/-- So the output extends what all voted for. -/
theorem output_has (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) {s C v R} (hs : r.OnTime P.toCount s) (hC : (r.outcome P).AllVoteFor s C)
    (hu : r.Uncontested P (s + 1) C) (hR : r.Outputs P v s R) : C ≤ R :=
  let ⟨_, hR', h1⟩ := in_output h c q hs hC (q.isClear _ _ hu) (root_one h q hu v) (hR.elim (awake_of h) fun h => h.2.1)
  outputs_one hR hR' ▸ h1
/-- What a node outputs is its result, or its root. -/
theorem output_from (q : r.Reading P) {v s R C} (hR : r.Outputs P v s R) (hC : C ≤ R) : r.Found s C ∨ C ≤ P.root v (4 * s + 6) := by
  rcases hR with hR | ⟨-, -, h1⟩
  · exact Or.inl ⟨v, R, hR, hC⟩
  · rcases q.falls v s with h2 | ⟨h2, -⟩
    · obtain rfl := Option.some.inj (h1.symm.trans h2); exact Or.inr hC
    · rw [h1] at h2; cases h2
/-- And it extends the root. -/
theorem output_root (q : r.Reading P) {v s R} (hR : r.Outputs P v s R) : P.root v (4 * s + 6) ≤ R := by
  rcases hR with hR | ⟨-, -, h1⟩
  · exact q.aboveRoot v s R hR
  · rcases q.falls v s with h2 | ⟨h2, -⟩
    · exact (Option.some.inj (h1.symm.trans h2)).ge
    · rw [h1] at h2; cases h2
/-- And in every vote of the next slot. -/
theorem in_vote (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) (hb : Balloting P.ballot) {s C v} (hs : r.OnTime P.toCount s) (hC : (r.outcome P).AllVoteFor s C)
    (hu : r.Uncontested P (s + 1) C) (hv : v ∈ r.voters (s + 1)) (hr : r.Ready P v s) (hX : ∀ X ∈ r.locks P v (s + 1), OneChain C X) : C ≤ r.vote (s + 1) v := by
  rcases one_down h.tree (root_one h q hu v) le_rfl (h.climbs v (4 * s + 5) _ (by omega)) with h1 | h1
  · exact h1.trans (vote_root h q hb hv)
  · have hvt := h.joined s hv
    have hR : (r.outcome P).AllVoteFor s (P.root v (4 * s + 2)) := fun x hx => (h.climbs v _ _ (by omega)).trans (h1.trans (hC x hx))
    exact vote_majority h q hb hv (c.all s C hs hC v (h.before s 2 5 (by omega) hvt) (4 * s + 5) (by omega) (fun x hx => h1.trans (hC x hx)) v 5 _ _
      ((resolved_mono h (h.before s 3 5 (by omega) hvt) (by omega) (by omega) le_rfl).trans Set.subset_union_left) (view_le h hvt)) hX (q.isClear _ _ hu) (q.isAble s v hv hr C (vote_there h c hs hC hvt hR))
/-- Roots are followed if earlier locks are. -/
theorem roots_followed (q : r.Reading P) {t : Nat} (hL : r.LocksFollowed P t) : r.RootsFollowed P t := by
  intro v
  rcases q.fromLock v (t + 1) with h | ⟨u, t', h1, X, hX, h2⟩
  · rw [h]; exact fun _ _ => bot_le
  · exact fun x hx => h2.trans (hL u t' (by omega) X hX x hx)

/-- g = 0: whatever is in a result is followed. -/
theorem follow0 (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) (hl : r.Resting P) (hb : Balloting P.ballot) :
    ∀ s, (∀ i < s, r.Good P.toCount i) → ∀ j < s, ∀ {X}, r.Found j X → (r.outcome P).AllVoteFor s X := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs j hj X hX
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hgt := hs t (by omega)
  have lk : ∀ u, ∀ t' ≤ t, ∀ M ∈ r.mayBind P u t', (r.outcome P).AllVoteFor t M := by
    intro u t' ht' M hM
    rcases hl u t' M hM with rfl | ⟨i, h1, hM⟩
    · exact fun _ _ => bot_le
    · exact ih t (by omega) (fun i hi => hs i (by omega)) i (by omega) hM
  have hR : r.RootsFollowed P t := roots_followed q fun u t' ht' M hM => lk u t' ht' M (Or.inl hM)
  intro v hv
  have hvt := h.joined t hv
  have lf : r.LocksFollowed P t := fun u t' ht' M hM => lk u t' ht' M (Or.inl hM)
  obtain ⟨hm, hW⟩ : Majority P.size t (r.view P.ballot v t).resolved (r.view P.ballot v t).all X ∧ ∃ W ∈ r.has v (4 * t + 3), X ≤ W := by
    rcases Nat.lt_or_ge j t with hjt | hjt
    · have hX := ih t (by omega) (fun i hi => hs i (by omega)) j hjt hX
      exact ⟨maj_next h c hgt.toOnTime hR hX hvt, vote_there h c hgt.toOnTime hX hvt (followed_at h hR (by omega))⟩
    · obtain rfl : j = t := by omega
      exact found_view h c q hgt hR hX hvt
  exact vote_majority h q hb hv hm (fun M hM => c.one t _ _ _ view_sub hm (maj_next h c hgt.toOnTime hR (lk v _ le_rfl M (Or.inr (Or.inl ⟨_, hM⟩))) hvt))
    (q.isClear _ _ fun u t' ht' M hM => c.one t _ _ _ view_sub hm (maj_next h c hgt.toOnTime hR (lk u t' (by omega) M (Or.inl hM)) hvt))
    (q.isAble t v hv (ready_of h c hgt.toOnTime lf hR hvt) X hW)

/-- In a run that was good so far, all voters have voted for every lock. -/
theorem bind0 (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) (hl : r.Resting P) (hb : Balloting P.ballot) {t : Nat}
    (hs : ∀ i < t, r.Good P.toCount i) {v} : ∀ X ∈ r.mayBind P v t, (r.outcome P).AllVoteFor t X := by
  intro X hX
  rcases hl v t X hX with rfl | ⟨i, h1, hM⟩
  · exact fun _ _ => bot_le
  · exact follow0 h c q hl hb t hs i h1 hM
theorem lock0 (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) (hl : r.Resting P) (hb : Balloting P.ballot) {t : Nat}
    (hs : ∀ i < t, r.Good P.toCount i) : r.LocksFollowed P t := by
  intro u t' ht' X hX
  rcases hl u t' X (Or.inl hX) with rfl | ⟨i, h1, hM⟩
  · exact fun _ _ => bot_le
  · exact follow0 h c q hl hb t hs i (by omega) hM

/-- A voter whose only proposal is that of an awake proposer uses votes that count the same as those of the proposer, for the blocks that neither root is against. -/
theorem leader_view_of (h : r.Follows P) {s : Nat} (hg : r.Good P.toCount s) {p w : V} {Q : Proposal V B} (hp : p ∈ r.up s 4) (hD : Q.votes = r.look p s 4 (4 * s + 4))
    (hws : w ∈ r.up s 5) (he : w ∉ r.early (s + 1)) (hrec : r.received (s + 1) w = {Q}) (ht : P.ballot.takes (s + 1) w {Q} = {Q}) :
    Alike {X | P.root p (4 * s + 4) ≤ X ∧ P.root w (4 * s + 5) ≤ X} (r.look p s 4 (4 * s + 4)) (r.view P.ballot w s) := by
  have htk : ∀ y, y ∈ r.taken P.ballot w s ↔ y.1 = Q ∧ y.2 ∈ r.seen p s 4 ∧ (y.2 ∈ r.seen w s 5 ∨ y.2.1 ∈ votedTwice (r.seen w s 5)) := by
    rintro ⟨Q', y⟩
    unfold Run.taken
    rw [hrec, ht]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by obtain rfl : Q' = Q := h1; rw [hD] at h2; exact h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, by obtain rfl : Q' = Q := h1; change y ∈ Q'.votes.all; rw [hD]; exact h2, h3⟩⟩
  -- the voter takes all votes of the proposal, and the others that it uses are from validators that voted twice
  obtain ⟨b1, b2⟩ := hg.relay 4 (by omega) (by omega) p hp w hws fun _ => he
  obtain ⟨b3, b4⟩ := hg.relay 3 (by omega) (by omega) w (h.before s 3 5 (by omega) hws) p hp (by omega)
  have a : Alike' (r.seen p s 4) (r.view P.ballot w s).all := alike_of (fun x hx => Or.inr ⟨(Q, x), (htk _).2 ⟨rfl, hx, b1 x.1 x.2 hx⟩, rfl⟩)
    (b3.union (backed_of (by rintro _ ⟨y, hy, rfl⟩; exact ((htk y).1 hy).2.1)))
  refine ⟨a.1, fun x hx X => ⟨a.2 x hx X, fun ⟨hT, hT'⟩ => ⟨fun hX => ?_, ?_⟩⟩⟩
  · exact Or.inr ⟨(Q, x, X), ⟨(htk _).2 ⟨rfl, hX.1, b1 x X hX.1⟩, by change (x, X) ∈ Q.votes.resolved; rw [hD]; exact hX, b2 X hX.2.1 hT', (h.roots w _).le.trans hT'⟩, rfl⟩
  · rintro (hX | ⟨⟨Q', y⟩, ⟨h1, h2, h3⟩, rfl⟩)
    · exact ⟨(b3 x X hX.1).resolve_right hx, b4 X hX.2.1 hT, (h.roots p _).le.trans hT⟩
    · obtain rfl : Q' = Q := ((htk _).1 h1).1
      change _ ∈ Q'.votes.resolved at h2
      rw [hD] at h2
      exact h2
theorem leader_view (h : r.Follows P) (hb : Balloting P.ballot) {s : Nat} (hg : r.Good P.toCount s) {p w : V} {Q : Proposal V B} (hp : p ∈ r.up s 4) (hD : Q.votes = r.look p s 4 (4 * s + 4))
    (hws : w ∈ r.up s 5) (he : w ∉ r.early (s + 1)) (hrec : r.received (s + 1) w = {Q}) :
    Alike {X | P.root p (4 * s + 4) ≤ X ∧ P.root w (4 * s + 5) ≤ X} (r.look p s 4 (4 * s + 4)) (r.view P.ballot w s) :=
  leader_view_of h hg hp hD hws he hrec (hb.takes _ _ _)

/-- An honest leader builds on all that everybody voted for. -/
theorem leader_parent (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) (hb : Balloting P.ballot) {s : Nat} (hg : r.OnTime P.toCount s)
    (L : ∀ v ∈ r.up s 4, ∀ X ∈ r.mayBind P v s, (r.outcome P).AllVoteFor s X) (Fl : r.RootsFollowed P s)
    (Cl : ∀ C, (∀ X, (r.outcome P).AllVoteFor s X → OneChain C X) → q.clear (s + 1) C) {p : V} {Q : Proposal V B}
    (hQ : (p, Q) ∈ r.leaders (s + 1)) {C : B} (hC : (r.outcome P).AllVoteFor s C) : C ≤ Q.parent := by
  obtain ⟨hp, -, hD, H, hH, hbd⟩ := h.proposes s p Q hQ
  rw [hD] at hH
  have maj : ∀ {X}, (r.outcome P).AllVoteFor s X → Majority P.size s (r.look p s 4 (4 * s + 4)).resolved (r.look p s 4 (4 * s + 4)).all X := fun hX =>
    c.all s _ hg hX p (h.before s 2 4 (by omega) hp) (4 * s + 4) (by omega) (followed_at h Fl (by omega)) p 4 _ _ (resolved_mono h hp (by omega) (by omega) le_rfl) (backed_of le_rfl)
  exact (q.reaches s p _ _ (Or.inl ⟨hp, rfl⟩) _ H hH (maj hC) (fun X hX => c.one s _ _ _ look_sub (maj hC) (maj (L p hp X (Or.inr (Or.inl ⟨_, hX⟩)))))
    (Cl _ fun X hX => both h c hg hC hX)).trans (hb.builds _ _ _ _ hbd)

/-- **Voters vote for the proposal of a sole leader**, and for nothing beyond it. -/
theorem exact_vote (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) (hb : Balloting P.ballot) {s : Nat} (hg : r.Good P.toCount s) (ha : q.HeadsAgree s)
    (L : ∀ v ∈ r.up s 4, ∀ X ∈ r.mayBind P v s, (r.outcome P).AllVoteFor s X) (Fl : r.RootsFollowed P s)
    (Cl : ∀ C, (∀ X, (r.outcome P).AllVoteFor s X → OneChain C X) → q.clear (s + 1) C) {p : V} {Q : Proposal V B}
    (ho : r.OnlyLeader s p Q) (hsm : P.ballot.Smooth (s + 1)) : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block := by
  obtain ⟨hlead, honly⟩ := ho
  obtain ⟨hp, hlt, hD, H, hH, hbd⟩ := h.proposes s p Q (hlead ▸ rfl)
  rw [hD] at hH
  have maj : ∀ {X}, (r.outcome P).AllVoteFor s X → Majority P.size s (r.look p s 4 (4 * s + 4)).resolved (r.look p s 4 (4 * s + 4)).all X := fun hX =>
    c.all s _ hg.toOnTime hX p (h.before s 2 4 (by omega) hp) (4 * s + 4) (by omega) (followed_at h Fl (by omega)) p 4 _ _ (resolved_mono h hp (by omega) (by omega) le_rfl) (backed_of le_rfl)
  intro w hw
  have hws := h.joined s hw
  obtain ⟨H', hH', hpk, hea⟩ := h.votes s w hw
  -- who votes early votes for a proposal, and there is only this one
  by_cases he : w ∈ r.early (s + 1)
  · obtain ⟨Q', hQ', hv⟩ := hea he
    rw [hv, honly w hws hQ']
  -- the voter's root is not against the proposal
  have hroot : P.root w (4 * s + 5) ≤ Q.parent := leader_parent (p := p) h c q hb hg.toOnTime L Fl Cl (hlead ▸ rfl) (followed_at h Fl (by omega))
  have hrec : r.received (s + 1) w = {Q} := (honly w hws).antisymm (Set.singleton_subset_iff.2
    (hg.proposal (p, Q) (hlead ▸ rfl) w hws he (hroot.trans hlt.le)))
  have hview := leader_view h hb hg hp hD hws he hrec
  obtain ⟨hent, hsame⟩ := ha p hp w hws hview (fun x hx => resolved_mono (t := 4 * s + 4) h hp (by omega) (by omega) le_rfl ⟨hg.arrive x hx p (h.before s 2 4 (by omega) hp), hg.blocks x hx p (h.before s 2 4 (by omega) hp) (followed_at h Fl (by omega) x hx), (h.roots p _).le.trans (followed_at h Fl (by omega) x hx)⟩) (maj (followed_at h Fl (by omega))) (maj (followed_at h Fl (by omega)))
    (fun C hC => Cl C fun X hX => c.one s _ _ _ look_sub hC (maj hX)) _ _ (fun X hX => maj (L p hp X (Or.inr (Or.inl ⟨_, hX⟩)))) (fun X hX => maj (L w (h.before s 4 5 (by omega) hws) X (Or.inr (Or.inl ⟨_, hX⟩)))) H hH Q (hrec ▸ rfl) ((hb.builds _ _ _ _ hbd).trans hlt.le)
  obtain rfl := hsame H' hH'
  rw [show r.open P w s = {Q} from Set.ext fun Q' => ⟨fun h => hrec ▸ h.1, fun h => by obtain rfl : Q' = Q := h; exact ⟨hrec ▸ rfl, hent⟩⟩] at hpk
  exact hsm p w H Q _ hbd hpk

omit [OrderBot B] in
theorem settled_next {o : Outcome V B} {g s : Nat} (hs : o.Settled life g s) (hg : o.good (s + 1)) : o.Settled life g (s + 1) := by
  have := hs.2
  exact ⟨fun i h1 h2 => (Nat.lt_or_ge s i).elim (fun h3 => (by omega : i = s+1) ▸ hg) fun h3 => hs.1 i h1 h3, by omega, by omega⟩

omit [OrderBot B] in
theorem settled_upTo {o : Outcome V B} {g s t i : Nat} (hs : o.Settled life g s) (ht : o.GoodFrom (s + 1) t) (h1 : s ≤ i) (h2 : i ≤ t) : o.Settled life g i := by
  have := hs.2
  exact ⟨fun j a b => (Nat.lt_or_ge s j).elim (fun h3 => ht j h3 (by omega)) fun h3 => hs.1 j a h3, by omega, by omega⟩

/-- A vote for a block that has a majority for the voter, if all locks are followed. -/
theorem next_vote (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) (hb : Balloting P.ballot) {t X v} (ht : r.OnTime P.toCount t) (hR : r.RootsFollowed P t)
    (hv : v ∈ r.voters (t + 1)) (L : ∀ M ∈ r.mayBind P v t, (r.outcome P).AllVoteFor t M) (hm : Majority P.size t (r.view P.ballot v t).resolved (r.view P.ballot v t).all X)
    (hc : q.clear (t + 1) X) (ha : q.able v t X) : X ≤ r.vote (t + 1) v :=
  vote_majority h q hb hv hm (fun M hM => c.one t _ _ _ view_sub hm (maj_next h c ht hR (L M (Or.inr (Or.inl ⟨_, hM⟩))) (h.joined t hv))) hc ha

/-- The claims, once results, locks and floors are followed. -/
theorem safe_live (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) (hb : Balloting P.ballot) {g : Nat} {agree : Nat → Prop}
    (T : ∀ s, (r.outcome P).Settled life g s → ∀ X, r.Found s X ∨ (r.outcome P).AllVoteFor s X → (r.outcome P).AllVoteFor (s + 1) X)
    (L : ∀ s, (r.outcome P).Settled life g s → ∀ v ∈ r.up s 4, ∀ X ∈ r.mayBind P v s, (r.outcome P).AllVoteFor s X)
    (Fl : ∀ s, (r.outcome P).Settled life g s → r.RootsFollowed P s)
    (Cl : ∀ s, (r.outcome P).Settled life g s → ∀ C, (∀ X, (r.outcome P).AllVoteFor s X → OneChain C X) → q.clear (s + 1) C)
    (A : ∀ s, (r.outcome P).Settled life g s → agree s → q.HeadsAgree s) :
    (r.outcome P).Safe life g ∧ r.LiveIf P agree life g := by
  have gd : ∀ {s}, (r.outcome P).Settled life g s → r.Good P.toCount s := fun hs => hs.1 _ hs.2.1 le_rfl
  have F : ∀ {s X}, (r.outcome P).Settled life g s → r.Found s X ∨ (r.outcome P).AllVoteFor s X → ∀ t ≥ s, (r.outcome P).GoodFrom (s + 1) t → (r.outcome P).AllVoteFor (t + 1) X := by
    intro s X hs hX t ht hst
    induction t, ht using Nat.le_induction with
    | base => exact T s hs X hX
    | succ t ht ih => exact T (t + 1) (settled_upTo hs hst (by omega) le_rfl) X (Or.inr (ih fun i a b => hst i a (by omega)))
  have F' : ∀ {s X}, (r.outcome P).Settled life g s → r.Found s X ∨ (r.outcome P).AllVoteFor s X → ∀ t > s, (r.outcome P).GoodFrom (s + 1) t → (r.outcome P).AllVoteFor t X := by
    intro s X hs hX t ht hst
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    exact F hs hX t (by omega) fun i a b => hst i a (by omega)
  have from' : ∀ {s t}, (r.outcome P).Settled life g s → (r.outcome P).Settled life g t → (r.outcome P).GoodFrom (s + 1) t := fun hs ht i a b => ht.1 i (by have := hs.2.1; omega) b
  have conf : ∀ {t C v}, (r.outcome P).Settled life g t → (r.outcome P).AllVoteFor t C → v ∈ r.awake t → r.Confirms P v t C := by
    intro t C v ht hC hv
    have hg := (gd ht).toOnTime
    exact ⟨in_output h c q hg hC (Cl t ht C fun X hX => both h c hg hC hX) (both h c hg hC (followed_at h (Fl t ht) (by omega))) hv,
      fun X hX => both h c hg hC (L t ht v (h.before t 4 6 (by omega) hv) X (Or.inr (Or.inr hX)))⟩
  have on : ∀ {s v C}, (r.outcome P).Settled life g s → r.Confirms P v s C → r.Found s C ∨ (r.outcome P).AllVoteFor s C := fun hs ⟨⟨R, hR, hC⟩, _⟩ =>
    (output_from q hR hC).imp_right fun h1 x hx => h1.trans (followed_at h (Fl _ hs) (by omega) x hx)
  have one : ∀ {s C C'}, (r.outcome P).Settled life g s → r.Found s C ∨ (r.outcome P).AllVoteFor s C → r.Found s C' ∨ (r.outcome P).AllVoteFor s C' → OneChain C C' := by
    intro s C C' hs hC hC'
    have hg := gd hs
    have maj : ∀ {w X}, w ∈ r.up s 5 → r.Found s X ∨ (r.outcome P).AllVoteFor s X → Majority P.size s (r.view P.ballot w s).resolved (r.view P.ballot w s).all X := fun hw hX =>
      hX.elim (fun hX => (found_view h c q hg (Fl s hs) hX hw).1) fun hX => maj_next h c hg.toOnTime (Fl s hs) hX hw
    have fin : ∀ {X}, r.Found s X → OneChain C C' := fun ⟨u, R, hR, _⟩ =>
      have hu := h.before s 5 6 (by omega) (awake_of h hR)
      c.one s _ _ _ view_sub (maj hu hC) (maj hu hC')
    rcases hC with h1 | h1
    · exact fin h1
    rcases hC' with h2 | h2
    · exact fin h2
    · exact both h c hg.toOnTime h1 h2
  constructor
  · intro s v C hs hC
    refine ⟨fun s' hs' ht => F hs (on hs hC) s' hs' (from' hs ht), fun s' hs' ht w hw => conf ht (F' hs (on hs hC) s' hs' (from' hs ht)) hw, ?_⟩
    have key : ∀ {s s' v v' C C'}, (r.outcome P).Settled life g s → (r.outcome P).Settled life g s' → s ≤ s' → r.Confirms P v s C → r.Confirms P v' s' C' → OneChain C C' := by
      intro s s' v v' C C' hs hs' hle hC hC'
      refine one hs' ?_ (on hs' hC')
      rcases hle.lt_or_eq with h1 | rfl
      · exact Or.inr (F' hs (on hs hC) s' h1 (from' hs hs'))
      · exact on hs hC
    intro s' v' C' hs' hC'
    rcases le_total s s' with hle | hle
    · exact key hs hs' hle hC hC'
    · exact (key hs' hs hle hC' hC).symm
  · intro s p Q hs ho hsm ha s' hs' hg v hv
    have h1 : (r.outcome P).AllVoteFor (s + 1) Q.block := fun w hw =>
      (exact_vote h c q hb (gd hs) (A s hs ha) (L s hs) (Fl s hs) (Cl s hs) ho hsm w hw).ge
    refine conf (settled_upTo hs hg hs'.le le_rfl) ?_ hv
    rcases Nat.lt_or_ge (s + 1) s' with h2 | h2
    · exact F' (settled_upTo hs hg (Nat.le_succ s) hs') (Or.inr h1) s' h2 fun i a b => hg i (by omega) b
    · obtain rfl : s' = s + 1 := by omega
      exact h1

theorem startWorks : StartWorks := by
  intro V B _ _ P r life q c hl hb h
  have lf : ∀ s, (r.outcome P).Settled life 0 s → r.LocksFollowed P s := fun s hs => lock0 h c q hl hb fun i _ => hs.1 i (by omega) (by omega)
  have L : ∀ s, (r.outcome P).Settled life 0 s → ∀ v, ∀ X ∈ r.mayBind P v s, (r.outcome P).AllVoteFor s X := fun s hs v => bind0 h c q hl hb fun i _ => hs.1 i (by omega) (by omega)
  refine safe_live h c q hb (fun s hs X hX => ?_) (fun s hs v _ => L s hs v)
    (fun s hs => roots_followed q (lf s hs))
    (fun s hs C hC => q.isClear _ _ fun u t' ht' X hX => hC X (lf s hs u t' (by omega) X hX))
    fun s hs ha => ha (lf s hs)
  rcases hX with hX | hX
  · exact follow0 h c q hl hb _ (fun i _ => hs.1 i (by omega) (by omega)) s (by omega) hX
  have hg := (hs.1 s hs.2.1 le_rfl).toOnTime
  have hR := roots_followed q (lf s hs)
  intro v hv
  have hvt := h.joined s hv
  exact next_vote h c q hb hg hR hv (L s hs v) (maj_next h c hg hR hX hvt) (q.isClear _ _ fun u t' ht' M hM => both h c hg hX (lf s hs u t' (by omega) M hM))
    (q.isAble s v hv (ready_of h c hg (lf s hs) hR hvt) X (vote_there h c hg hX hvt (followed_at h hR (by omega))))

theorem plain_root {q : r.Reading P} (p : q.Plain) (s) : r.RootsFollowed P s := fun v => by
  rw [p.root]; exact fun _ _ => bot_le
theorem exact_chain (h : r.Follows P) (c : r.Counted P) {q : r.Reading P} (p : q.Plain) {s} (hs : r.Good P.toCount s) {w C D}
    (hC : r.Found s C) (hD : r.Found s D) (hw : w ∈ r.up s 5) : OneChain C D :=
  c.one s _ C D view_sub (found_view h c q hs (plain_root p s) hC hw).1 (found_view h c q hs (plain_root p s) hD hw).1
theorem all_exact (h : r.Follows P) (c : r.Counted P) {q : r.Reading P} (p : q.Plain) {s} (hs : r.Good P.toCount s) {C D} (hC : (r.outcome P).AllVoteFor s C)
    (hD : r.Found s D) : OneChain C D :=
  have hv := h.before s 5 6 (by omega) (awake_of h hD.choose_spec.choose_spec.1)
  c.one s _ C D view_sub (maj_next h c hs.toOnTime (plain_root p s) hC hv) (found_view h c q hs (plain_root p s) hD hv).1

theorem lock_followed (h : r.Follows P) (c : r.Counted P) {q : r.Reading P} (p : q.Plain) (hr : r.Rooted P life) (hb : Balloting P.ballot)
    {g j s : Nat} (hs : ∀ i, g ≤ i → i < s → r.Good P.toCount i) (hg : g + life ≤ j + 1) (hjs : j < s) (h1 : 1 ≤ life) {X}
    (hX : ∀ i ≤ j, j < i + life → r.Found i X) : (r.outcome P).AllVoteFor s X := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hgt := hs t (by omega) (by omega)
  have after : ∀ i, j < i → i ≤ t → (r.outcome P).AllVoteFor i X := fun i h1 h2 => ih i (by omega) (fun i' h1 h2 => hs i' h1 (by omega)) h1
  intro v hv
  have hvt := h.joined t hv
  refine vote_majority h q hb hv ?_ (fun M hM => ?_) (p.clear _ _) (p.able _ _ _)
  · rcases Nat.lt_or_ge j t with hjt | hjt
    · exact maj_next h c hgt.toOnTime (plain_root p t) (after t hjt le_rfl) hvt
    · obtain rfl : j = t := by omega
      exact (found_view h c q hgt (plain_root p j) (hX j le_rfl (by omega)) hvt).1
  · obtain ⟨i, h1, h2, h3, hw⟩ := hr v t M (Or.inr (Or.inl ⟨_, hM⟩))
    obtain ⟨R, hR, hMR⟩ := hw i le_rfl (by omega)
    have hR : r.Found i M := ⟨v, R, hR, hMR⟩
    rcases Nat.lt_or_ge j i with hji | hij
    · exact all_exact h c p (hs i (by omega) (by omega)) (after i hji (by omega)) hR
    · have hv := h.before i 5 6 (by omega) (awake_of h hR.choose_spec.choose_spec.1)
      exact exact_chain h c p (hs i (by omega) (by omega)) (hX i hij (by omega)) hR hv

/-- In a settled run every lock that somebody holds is followed. -/
theorem locks_followed (h : r.Follows P) (c : r.Counted P) {q : r.Reading P} (p : q.Plain) (hl : r.Resting P) (hr : r.Rooted P life) (hb : Balloting P.ballot)
    {g s : Nat} (hs : (r.outcome P).Settled life g s) : ∀ v, ∀ X ∈ r.mayBind P v s, (r.outcome P).AllVoteFor s X := by
  intro v X hX
  obtain ⟨hs, h1, h2⟩ := hs
  rcases Nat.eq_zero_or_pos g with rfl | hg0
  · exact bind0 h c q hl hb (fun i _ => hs i (by omega) (by omega)) X hX
  obtain ⟨j, h3, h4, h5, hw⟩ := hr v s X hX
  exact lock_followed h c p hr hb (g := g) (fun i h h' => hs i h h'.le) (by omega) h3 (by omega)
    fun i h6 h7 => let ⟨R, hR, hX⟩ := hw i h6 h7; ⟨v, R, hR, hX⟩

theorem recoveryWorks : RecoveryWorks := by
  intro V B _ _ P r life q p c hl hr hb h g
  rcases Nat.eq_zero_or_pos g with rfl | hg0
  · have := startWorks V B P r life q c hl hb h
    exact ⟨this.1, fun s p Q hs ho hsm ha => this.2 s p Q hs ho hsm fun _ => ha⟩
  have lf : ∀ s, (r.outcome P).Settled life g s → ∀ v, ∀ X ∈ r.mayBind P v s, (r.outcome P).AllVoteFor s X :=
    fun s hs => locks_followed h c p hl hr hb hs
  refine safe_live h c q hb (fun s hs X hX v hv => ?_) (fun s hs v _ => lf s hs v) (fun s hs => plain_root p s) (fun _ _ _ _ => p.clear _ _) fun _ _ ha => ha
  have hg := hs.1 s hs.2.1 le_rfl
  have hvt := h.joined s hv
  exact next_vote h c q hb hg.toOnTime (plain_root p s) hv (lf s hs v) (hX.elim (fun hX => (found_view h c q hg (plain_root p s) hX hvt).1)
    fun hX => maj_next h c hg.toOnTime (plain_root p s) hX hvt) (p.clear _ _) (p.able _ _ _)

theorem Steady.resting {k} (hS : r.Steady P k) : r.Resting P := fun v s X hX => (hS v s X hX).imp_right fun ⟨j, h1, h2, _⟩ => ⟨j, h1, h2⟩

theorem outage_time {k m e : Nat} (O : (r.outcome P).Outage k life m e) {i : Nat} (h : i ≤ m) : r.OnTime P.toCount i :=
  h.lt_or_eq.elim (fun h => (O.before i h).toOnTime) fun h => h ▸ O.last

/-- What is confirmed gets all votes from the next slot on, up to an outage. -/
theorem confirmed_early (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) (hl : r.Resting P) (hb : Balloting P.ballot) {m s v C} (hg : ∀ i < m, r.Good P.toCount i)
    (hC : r.Confirms P v s C) : ∀ i, s < i → i ≤ m → (r.outcome P).AllVoteFor i C := by
  intro i h1 h2
  have f : ∀ j < i, r.Found j C → (r.outcome P).AllVoteFor i C := fun j hj => follow0 h c q hl hb i (fun a _ => hg a (by omega)) j hj
  obtain ⟨⟨R, hR, hCR⟩, -⟩ := hC
  rcases output_from q hR hCR with h3 | h3
  · exact f s h1 h3
  rcases q.fromLock v (s + 1) with h0 | ⟨u, t, ht, X, hX, h4⟩
  · exact fun _ _ => (h3.trans h0.le).trans bot_le
  rcases hl u t X (Or.inl hX) with h5 | ⟨j, hj, w, R', hR', h5⟩
  · exact fun _ _ => ((h3.trans h4).trans h5.le).trans bot_le
  · exact f j (by omega) ⟨w, R', hR', (h3.trans h4).trans h5⟩

/-- **Every lock fits what was confirmed before an outage**, as long as voters vote for it. -/
theorem locks_fit (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) (hb : Balloting P.ballot)
    {k : Nat} (hk : life ≤ k) (hS : r.Steady P k) {m e s w : Nat} {C : B} (O : (r.outcome P).Outage k life m e) (hsm : s < m)
    (hC : ∀ i, s < i → i ≤ m → (r.outcome P).AllVoteFor i C) (hg : ∀ i, e ≤ i → i < w → r.Good P.toCount i) (hw : ∀ i, s < i → i < w → (r.outcome P).AllVoteFor i C) :
    ∀ t ≤ w, ∀ x, ∀ X ∈ r.mayBind P x t, OneChain C X := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht x X hX
  have h0 := O.short
  rcases hS x t X hX with rfl | ⟨j, h2, hj, hf⟩
  · exact Or.inr bot_le
  rcases Nat.lt_or_ge s j with hsj | hjs
  · refine hf.one s C (fun i a b => hw i a (by omega)) ?_ fun u t' ht' Y hY => ih t' (by omega) (by omega) u Y (Or.inl hY)
    rcases Nat.lt_or_ge m j with hmj | hjm
    · rcases Nat.lt_or_ge j e with hje | hej
      · exact ⟨m, hsm, hmj.le, by omega, O.last⟩
      · exact ⟨j, hsj, le_rfl, by omega, (hg j hej (by omega)).toOnTime⟩
    · exact ⟨j, hsj, le_rfl, by omega, outage_time O hjm⟩
  · have f := follow0 h c q (Steady.resting hS) hb (s + 1) (fun i _ => O.before i (by omega))
    exact both h c (outage_time O hsm) (hC _ (Nat.lt_succ_self s) hsm) (f j (by omega) hj)

theorem voted_mono {i j : Nat} {X : B} (h : r.Voted i X) (hij : i ≤ j) : r.Voted j X := h.imp_right fun ⟨a, h1, h2⟩ => ⟨a, h1.trans hij, h2⟩
/-- **Every lock lies below a vote**, also through an outage. -/
theorem locks_voted {k : Nat} (hk : life ≤ k) (hS : r.Steady P k) {m e w : Nat} (O : (r.outcome P).Outage k life m e)
    (hg : ∀ i, e ≤ i → i < w → r.Good P.toCount i) : ∀ t ≤ w, ∀ x, ∀ X ∈ r.mayBind P x t, r.Voted t X := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht x X hX
  have h0 := O.short
  have h9 := O.binds
  rcases hS x t X hX with rfl | ⟨j, h2, _, hf⟩
  · exact Or.inl rfl
  refine voted_mono (hf.voted ?_ fun u t' ht' Y hY => voted_mono (ih t' (by omega) (by omega) u Y (Or.inl hY)) ht') h2.le
  rcases Nat.lt_or_ge m j with hmj | hjm
  · rcases Nat.lt_or_ge j e with hje | hej
    · exact ⟨m, hmj.le, by omega, O.last⟩
    · exact ⟨j, le_rfl, by omega, (hg j hej (by omega)).toOnTime⟩
  · exact ⟨j, le_rfl, by omega, outage_time O hjm⟩
/-- So a voter is ready in every good slot. -/
theorem ready_voted (h : r.Follows P) (c : r.Counted P) {t v} (hs : r.Good P.toCount t) (hv : v ∈ r.up t 5)
    (hL : ∀ u, ∀ t' ≤ t, ∀ X ∈ P.holds r u t', r.Voted t X) : r.Ready P v t := by
  intro u t' ht' X hX hR
  have there : ∀ i ≤ t, ∀ x ∈ r.voters i, X ≤ r.vote i x → ∃ W ∈ r.has v (4 * t + 3), X ≤ W := by
    intro i hi x hx hXx
    refine ⟨_, ?_, hXx⟩
    rcases hi.lt_or_eq with hi | rfl
    · exact hs.earlier i hi x hx v (h.before t 3 5 (by omega) hv) ((h.climbs v _ _ (by omega)).trans (hR.trans hXx))
    · exact h.stores v _ _ (by omega) (hs.blocks x hx v (h.before i 2 5 (by omega) hv) ((h.climbs v _ _ (by omega)).trans (hR.trans hXx)))
  rcases hL u t' ht' X hX with rfl | ⟨i, hi, x, hx, hXx⟩
  · obtain ⟨x, hx⟩ := c.someone t hs.toOnTime
    exact there t le_rfl x hx bot_le
  · exact there i hi x hx hXx

theorem outage_core (h : r.Follows P) (c : r.Counted P) (q : r.Reading P) (hb : Balloting P.ballot) {k : Nat} (hk : life ≤ k) (hS : r.Steady P k)
    (ha : r.Covered P k life) {m e s : Nat} {C : B} (O : (r.outcome P).Outage k life m e) (hsm : s + k ≤ m) (early : ∀ i, s < i → i ≤ m → (r.outcome P).AllVoteFor i C) :
    (∀ s' > s, (∀ i, e ≤ i → i < s' → r.Good P.toCount i) → (r.outcome P).AllVoteFor s' C) ∧ (∀ t, (∀ i, e ≤ i → i < t → r.Good P.toCount i) → ∀ t' ≤ t, ∀ w, ∀ X ∈ r.mayBind P w t', OneChain C X) ∧
      ∀ w, (∀ i, m < i + k → i ≤ m → w ∈ r.awake i) → ∀ s', m + 2 ≤ s' → s' ≤ e → C ≤ P.root w (4 * s') ∨ (∃ X ∈ r.locks P w s', C ≤ X) ∧ ∃ X ∈ P.vetoes r w (s'-1), C ≤ X := by
  have h0 := O.short
  have fit : ∀ t, (∀ i, e ≤ i → i < t → r.Good P.toCount i) → (∀ i, s < i → i < t → (r.outcome P).AllVoteFor i C) → ∀ t' ≤ t, ∀ x, ∀ X ∈ r.mayBind P x t', OneChain C X :=
    fun t hg hw => locks_fit h c q hb hk hS O (by omega) early hg hw
  have armed : ∀ w s', (∀ i, m < i + k → i ≤ m → w ∈ r.awake i) → m + 2 ≤ s' → s' ≤ e → (∀ i, s < i → i < s' → (r.outcome P).AllVoteFor i C) → C ≤ P.root w (4 * s') ∨ (∃ X ∈ r.locks P w s', C ≤ X) ∧ ∃ X ∈ P.vetoes r w (s'-1), C ≤ X := by
    intro w s' hw h1 h2 hall
    obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
    have h9 := O.binds
    have res : ∀ i ≤ m, m < i + k → (∃ R, r.result w i = some R ∧ C ≤ R) ∨ C < P.root w (4 * i + 6) := fun i h3 h4 =>
      have hu : r.Uncontested P (i + 1) C := fun x t' ht' X hX => fit i (fun i' a b => by omega) (fun i' a b => early i' a (by omega)) t' (by omega) x X (Or.inl hX)
      in_result h c q (outage_time O h3) (early i (by omega) h3) (q.isClear _ _ hu) (root_one h q hu w) (hw i h4 h3)
    by_cases low : C ≤ P.root w (4 * (t + 1))
    · exact Or.inl low
    refine Or.inr (ha w m C ⟨by omega, fun i h3 h4 => (res i h3 h4).resolve_right fun h1 => low (h1.le.trans (h.climbs w _ _ (by omega)))⟩ t (by omega) (by omega) (fun i a b => hall i (by omega) (by omega))
      fun x t' ht' X hX => fit (t + 1) (fun i a b => by omega) hall t' (by omega) x X (Or.inl hX))
  have all : ∀ s' > s, (∀ i, e ≤ i → i < s' → r.Good P.toCount i) → (r.outcome P).AllVoteFor s' C := by
    intro s' hs' hg
    induction s' using Nat.strong_induction_on with
    | _ s' ih =>
    rcases Nat.lt_or_ge m s' with hm | hm
    swap; · exact early s' hs' hm
    obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
    have ih' : ∀ i, s < i → i < t + 1 → (r.outcome P).AllVoteFor i C := fun i h1 h2 => ih i h2 h1 fun i' a b => hg i' a (by omega)
    intro w hw
    rcases Nat.lt_or_ge e (t + 1) with he | he
    · exact in_vote h c q hb (hg t (by omega) (by omega)).toOnTime (ih' t (by omega) (by omega)) (fun x t' ht' X hX => fit (t + 1) hg ih' t' (by omega) x X (Or.inl hX)) hw
        (ready_voted h c (hg t (by omega) (by omega)) (h.joined t hw) fun u t' ht' X hX => voted_mono (locks_voted hk hS O (w := t+1) hg t' (by omega) u X (Or.inl hX)) ht')
        (fun X hX => fit (t + 1) hg ih' t (by omega) w X (Or.inr (Or.inl ⟨_, hX⟩)))
    rcases Nat.lt_or_ge m t with hmt | hmt
    swap
    · -- slot `m + 1`: the votes of slot `m` have arrived, and so it needs no lock
      obtain rfl : t = m := by omega
      have lf := lock0 h c q (Steady.resting hS) hb O.before
      exact in_vote h c q hb O.last (early t (by omega) le_rfl) (fun x t' ht' X hX => fit (t + 1) hg ih' t' (by omega) x X (Or.inl hX)) hw
        (ready_of h c O.last lf (roots_followed q lf) (h.joined t hw)) (fun X hX => fit (t + 1) hg ih' t (by omega) w X (Or.inr (Or.inl ⟨_, hX⟩)))
    · rcases armed w _ (O.stayed (t + 1) (by omega) he w hw) (by omega) he ih' with low | ⟨⟨X, hX, hCX⟩, -⟩
      · exact (low.trans (h.climbs w _ _ (by omega))).trans (vote_root h q hb hw)
      exact hCX.trans (vote_locks h q hb hw hX)
  exact ⟨all, fun t hg => fit t hg fun i a b => all i a fun i' a' b' => hg i' a' (by omega), fun w hw s' h1 h2 => armed w s' hw h1 h2 fun i a b => all i a fun i' a' b' => by omega⟩

theorem outageWorks : OutageWorks := by
  intro V B _ _ P r k life hk q c hS ha hb h m e v s C O hsm hC
  obtain ⟨all, fine, armed⟩ := outage_core h c q hb hk hS ha O hsm (confirmed_early h c q (Steady.resting hS) hb O.before hC)
  have h0 := O.short
  refine ⟨fun s' hs' hg => all _ (by omega) fun i h1 h2 => hg i h1 (by omega), fun s' hs' hg w hw => ?_, fun w hw s' h1 h2 D hD => ?_⟩
  · have fit := fine s' fun i h1 h2 => hg i h1 h2.le
    have hu : r.Uncontested P (s'+1) C := fun x t' ht' X hX => fit t' (by omega) x X (Or.inl hX)
    exact ⟨in_output h c q (hg s' hs' le_rfl).toOnTime (all s' (by omega) fun i h1 h2 => hg i h1 h2.le) (q.isClear _ _ hu) (root_one h q hu w) hw, fun X hX => fit _ le_rfl w X (Or.inr (Or.inr hX))⟩
  obtain ⟨⟨R, hR, hDR⟩, hD⟩ := hD
  rcases h1.lt_or_eq with h1 | rfl
  swap
  · -- slot `m`: the node counts its votes
    have hu : r.Uncontested P (m + 1) C := fun x t' ht' X hX => fine (m + 1) (fun i a b => by omega) t' (by omega) x X (Or.inl hX)
    have hCm := confirmed_early h c q (Steady.resting hS) hb O.before hC m (by omega) le_rfl
    exact h.tree _ _ R (output_has h c q O.last hCm hu hR) hDR
  rcases armed w hw (s'+1) (by omega) (by omega) with low | ⟨-, X, hX, hCX⟩
  · exact h.tree _ _ R ((low.trans (h.climbs w _ _ (by omega))).trans (output_root q hR)) hDR
  · exact (hD X hX).elim (fun h1 => h.tree _ _ X hCX h1) fun h1 => Or.inl (hCX.trans h1)

theorem locksStay : LocksStay := by
  intro V B _ _ P r k life hk q c hS ha hb h m e v s C O hsm hC s' hg u t ht
  exact (outage_core h c q hb hk hS ha O hsm (confirmed_early h c q (Steady.resting hS) hb O.before hC)).2.1 (s'+1) (fun i h1 h2 => hg i h1 (by omega)) t ht u

theorem majorityReads : MajorityReads := by
  intro V B _ _ P r hP c h
  have hf : ∀ {v s E S C}, C ∈ P.finds v s E S ↔ Majority P.size s E S C := fun {v s E S C} => by
    have := congrArg (fun c : Count V B => C ∈ c.finds v s E S) hP
    exact this.to_iff
  have hh : ∀ {v s L S H}, H ∈ P.heads v s L S ↔ IsHead P.size L s S H := fun {v s L S H} => by
    have := congrArg (fun c : Count V B => H ∈ c.heads v s L S) hP
    exact this.to_iff
  have hrt : ∀ v t, P.root v t = ⊥ := fun v t => congrArg (fun c : Count V B => c.root v t) hP
  let q : r.Reading P := {
    clear := fun _ _ => True
    able := fun _ _ _ => True
    isAble := fun _ _ _ _ _ _ => trivial
    fromLock := fun v s => Or.inl (hrt v _)
    aboveRoot := fun v s R _ => (hrt v _).le.trans bot_le
    falls := fun v s => Or.inr ⟨congrArg (fun c : Count V B => c.fallback v s) hP, hrt v _⟩
    isClear := fun _ _ _ => trivial
    sound := fun v s R C hR hC => hf.1 ((h.results s v (awake_of h hR) C).2 ⟨R, hR, hC⟩)
    complete := fun s v hv C hC _ _ => (h.results s v hv C).1 (hf.2 hC)
    aboveLocks := fun v s L S H hH => ⟨(hrt v _).le.trans bot_le, (hh.1 hH).aboveLocks⟩
    reaches := fun s v C _ _ L H hH hC hX _ => (hh.1 hH).aboveMajorities C hC hX }
  refine ⟨q, ⟨hrt, fun _ _ => trivial, fun _ _ _ => trivial⟩, fun s p _ w _ => ?_⟩
  intro S _ _ al _ Has _ _ _ L L' hL hL' H hH Q _ _
  refine ⟨by rw [show P.enters = (byMajority (B := B) P.size).enters from congrArg Count.enters hP]; trivial, fun H' hH' => ?_⟩
  have le : ∀ {L L' H H'}, (∀ X ∈ L, Has X) → (∀ X ∈ L', Has X) → IsHead P.size L s S H → IsHead P.size L' s S H' → H ≤ H' := by
    intro L L' H H' h1 h2 h3 h4
    have : H = ⊥ ∨ Has H := h3.isOne.imp_right fun h => h.elim (h1 H) id
    rcases this with rfl | hm
    · exact bot_le
    · exact h4.aboveMajorities H hm fun X hX => c.one s _ _ _ look_sub hm (h2 X hX)
  have hH' : IsHead P.size L' s S H' := by
    have := hh.1 hH'
    exact ⟨this.1, fun C hC => this.2 C ((al.majority fun X _ => ⟨(hrt _ _).le.trans bot_le, (hrt _ _).le.trans bot_le⟩).1 hC), this.3.imp id (·.imp id (al.majority fun X _ => ⟨(hrt _ _).le.trans bot_le, (hrt _ _).le.trans bot_le⟩).2)⟩
  exact (le hL hL' (hh.1 hH) hH').antisymm (le hL' hL hH' (hh.1 hH))

/-! ### Holding locks -/

section Holding
variable {Λ : Locks V B} {v : V} {D : Diary V B} {k : Nat}

omit [OrderBot B] in
/-- A lock comes from one above it, by the same moves as all others. -/
theorem next_from (hm : Λ.Lowers) {s} {H : Set (Lock B)} : ∀ L ∈ Λ.next v D s H, ∃ M ∈ H, L.block ≤ M.block ∧ L.last = M.last := by
  intro L hL
  unfold Locks.next at hL
  split at hL
  · obtain ⟨M, hM, rfl⟩ := hL
    exact ⟨M, hM, hm.1 _ _ _ _⟩
  · exact ⟨L, hL, le_rfl, rfl⟩
omit [OrderBot B] in
theorem stored_from (hm : Λ.Lowers) {s} {H : Set (Lock B)} : ∀ L ∈ Λ.stored v D s H, ∃ M ∈ H, L.block ≤ M.block ∧ L.last = M.last := by
  intro L hL
  unfold Locks.stored at hL
  split at hL
  · exact ⟨L, hL, le_rfl, rfl⟩
  · obtain ⟨M, hM, rfl⟩ := hL
    exact ⟨M, hM, hm.2 _ _ _⟩

omit [OrderBot B] in
/-- Every lock that is held was written by the rule, and has moved down. -/
theorem held_from (hm : Λ.Lowers) : ∀ s, ∀ L ∈ Λ.held v D s, s < L.last ∧ ∃ j < s, ∃ H, ∃ M ∈ Λ.writes j (fun i _ => D.notes i) H,
    L.block ≤ M.block ∧ L.last = M.last := by
  intro s
  induction s with
  | zero => exact fun L hL => hL.elim
  | succ s ih =>
    rintro L ⟨hL, hs⟩
    obtain ⟨L', hL', a, b⟩ := stored_from hm L hL
    rcases hL' with hL' | hL'
    · obtain ⟨M, hM, h5, h6⟩ := next_from hm L' hL'
      obtain ⟨-, j, h1, H, M', h2, h3, h4⟩ := ih M hM
      exact ⟨hs, j, by omega, H, M', h2, a.trans (h5.trans h3), b.trans (h6.trans h4)⟩
    · exact ⟨hs, s, Nat.lt_succ_self s, _, L', hL', a, b⟩

omit [OrderBot B] in
theorem moved_from (hm : Λ.Lowers) {s S} : ∀ L ∈ Λ.moved v s S (Λ.held v D s), s < L.last ∧ ∃ j < s, ∃ H, ∃ M ∈ Λ.writes j (fun i _ => D.notes i) H,
    L.block ≤ M.block ∧ L.last = M.last := by
  rintro _ ⟨M, hM, rfl⟩
  obtain ⟨h0, j, h1, H, M', h2, h3, h4⟩ := held_from hm s M hM
  exact ⟨by rw [(hm.1 _ _ _ _).2]; exact h0, j, h1, H, M', h2, (hm.1 _ _ _ _).1.trans h3, (hm.1 _ _ _ _).2.trans h4⟩

omit [OrderBot B] in
theorem left_from (hm : Λ.Lowers) {s S} : ∀ L ∈ Λ.left v s S (Λ.held v D s), s < L.last ∧ ∃ j < s, ∃ H, ∃ M ∈ Λ.writes j (fun i _ => D.notes i) H,
    L.block ≤ M.block ∧ L.last = M.last := by
  rintro _ ⟨M, hM, rfl⟩
  obtain ⟨h0, j, h1, H, M', h2, h3, h4⟩ := moved_from hm M hM
  exact ⟨by rw [(hm.2 _ _ _).2]; exact h0, j, h1, H, M', h2, (hm.2 _ _ _).1.trans h3, (hm.2 _ _ _).2.trans h4⟩

theorem held_chain (ht : Tree B) (hm : Λ.Lowers) (hS : Λ.writes.Sound k) : ∀ s, ∀ L ∈ Λ.held v D s, ∀ M ∈ Λ.held v D s, OneChain L.block M.block := by
  intro s
  induction s with
  | zero => exact fun L hL => hL.elim
  | succ s ih =>
    -- a rule writes a lock that binds only if there is a result, and then all locks are trimmed
    have new : ∀ L ∈ Λ.writes s (fun i _ => D.notes i) (Λ.trims v s '' Λ.next v D s (Λ.held v D s)), s + 2 ≤ L.last → ∀ M ∈ Λ.next v D s (Λ.held v D s), s + 2 ≤ M.last →
        OneChain (Λ.trims v s L).block (Λ.trims v s M).block ∧ (D.notes s).result ≠ none := by
      intro L hL h1 M hM h2
      obtain ⟨R, hR, -⟩ := hS.rests _ _ _ L hL h1
      refine ⟨one_down ht (hS.fits ht s _ _ (fun M' hM' => ?_) L hL _ ⟨M, hM, rfl⟩ (by rw [(hm.2 _ _ _).2]; exact h2)) (hm.2 _ _ _).1 le_rfl, fun h0 => ?_⟩
      · obtain ⟨M₁, hM₁, rfl⟩ := hM'
        obtain ⟨M₀, hM₀, h5, h6⟩ := next_from hm M₁ hM₁
        obtain ⟨h0, j, h1, H, M'', h2, h3, h4⟩ := held_from hm s M₀ hM₀
        obtain ⟨R, hR, hX⟩ := hS.rests _ _ _ M'' h2 (by omega)
        exact ⟨j, h1, by rw [(hm.2 _ _ _).2, h6, h4]; exact hS.last _ _ _ M'' h2, R, hR, ((hm.2 _ _ _).1.trans (h5.trans h3)).trans hX⟩
      · have hR : (D.notes s).result = some R := hR
        rw [h0] at hR; cases hR
    have old : ∀ L ∈ Λ.next v D s (Λ.held v D s), ∀ M ∈ Λ.next v D s (Λ.held v D s), OneChain L.block M.block := by
      intro L hL M hM
      obtain ⟨L', hL', h1, -⟩ := next_from hm L hL
      obtain ⟨M', hM', h2, -⟩ := next_from hm M hM
      exact one_down ht (ih L' hL' M' hM') h1 h2
    have wrote : ∀ L ∈ Λ.writes s (fun i _ => D.notes i) (Λ.trims v s '' Λ.next v D s (Λ.held v D s)), s + 2 ≤ L.last → ∀ M ∈ Λ.writes s (fun i _ => D.notes i) (Λ.trims v s '' Λ.next v D s (Λ.held v D s)),
        s + 2 ≤ M.last → OneChain L.block M.block := by
      intro L hL h1 M hM h2
      obtain ⟨R, hR, hX⟩ := hS.rests _ _ _ L hL h1
      obtain ⟨R', hR', hX'⟩ := hS.rests _ _ _ M hM h2
      obtain rfl := Option.some.inj (hR.symm.trans hR')
      exact ht _ _ _ hX hX'
    rintro L ⟨hL, hs⟩ M ⟨hM, hs'⟩
    unfold Locks.stored at hL hM
    split at hL
    · rename_i h0
      rw [ite_eq_left h0] at hM
      rcases hL with hL | hL <;> rcases hM with hM | hM
      · exact old L hL M hM
      · exact absurd h0 (new M hM hs' L hL hs).2
      · exact absurd h0 (new L hL hs M hM hs').2
      · exact wrote L hL hs M hM hs'
    · rename_i h0
      rw [ite_eq_right h0] at hM
      obtain ⟨L, hL, rfl⟩ := hL
      obtain ⟨M, hM, rfl⟩ := hM
      rw [(hm.2 _ _ _).2] at hs hs'
      rcases hL with hL | hL <;> rcases hM with hM | hM
      · exact one_down ht (old L hL M hM) (hm.2 _ _ _).1 (hm.2 _ _ _).1
      · exact (new M hM hs' L hL hs).1.symm
      · exact (new L hL hs M hM hs').1
      · exact one_down ht (wrote L hL hs M hM hs') (hm.2 _ _ _).1 (hm.2 _ _ _).1
end Holding

/-- **The level in which node `v` holds its locks as `Λ v` says.** -/
@[expose] noncomputable def _root_.Consensus.Layers.Chain.Count.each (c : Count V B) (Λ : V → Locks V B) (b : Ballot V B) : Parts V B where
  toCount := c
  ballot := b
  binds r v := (c.with (Λ v) b).binds r v
  vetoes r v := (c.with (Λ v) b).vetoes r v
  holds r v := (c.with (Λ v) b).holds r v

/-- The laws of all locks, if each node has rules of its own. Locks have to stay only where `A` holds, that is at least at every vote. -/
theorem holds_each (c : Count V B) (Λ : V → Locks V B) (b : Ballot V B) (r : Run V B) (k : Nat) (A : V → Nat → Prop) (hA : ∀ s, ∀ v ∈ r.up s 5, A v s) (ht : Tree B)
    (hS : ∀ v, (Λ v).writes.Sound k) (hm : ∀ v, (Λ v).Lowers) : let P := c.each Λ b
      r.Together P ∧ r.Resting P ∧ ((∀ v, (Λ v).writes.Rooted k) → r.Rooted P k) ∧
      (∀ k', (∀ v j H, ∀ L ∈ (Λ v).writes j (fun i _ => r.notes v i) H, j + 2 ≤ L.last → r.Fair P k' j L.block) → r.Steady P k') ∧
      ∀ k' l, (∀ v, (Λ v).writes.Covers k' l) → (∀ v s C, r.Uncontested P (s + 1) C → ∀ L : Lock B, L.block = C →
          ((∃ i < s, ∃ R, r.result v i = some R ∧ C ≤ R) → (r.outcome P).AllVoteFor s C → A v s → ((Λ v).moves v s (r.used P.ballot v s) L).block = C) ∧
          ((∃ i ≤ s, ∃ R, r.result v i = some R ∧ C ≤ R) → ((Λ v).trims v s L).block = C)) →
        ∀ v m C, Past.Rests (j := m) (fun i _ => r.notes v i) k' C → ∀ s, m < s → s < m + l → A v s → (∀ i, m < i → i ≤ s → (r.outcome P).AllVoteFor i C) →
          r.Uncontested P (s + 1) C → (∃ X ∈ r.locks P v (s + 1), C ≤ X) ∧ ∃ X ∈ P.vetoes r v s, C ≤ X := by
  intro P
  have rest : ∀ {v s X}, X ∈ r.mayBind P v s → ∃ j < s, ∃ H, ∃ M ∈ (Λ v).writes j (fun i _ => r.notes v i) H, X ≤ M.block ∧ s < M.last ∧ s < j + k ∧ r.Found j X := by
    intro v s X hX
    obtain ⟨L, rfl, h0, j, h1, H, M, h2, h3, h4⟩ : ∃ L : Lock B, L.block = X ∧ s < L.last ∧ ∃ j < s, ∃ H, ∃ M ∈ (Λ v).writes j (fun i _ => r.notes v i) H,
        L.block ≤ M.block ∧ L.last = M.last :=
      hX.elim (fun ⟨L, hL, h⟩ => ⟨L, h, held_from (hm v) s L hL⟩) fun h => h.elim (fun ⟨_, L, hL, h⟩ => ⟨L, h, moved_from (hm v) L hL⟩) fun ⟨L, hL, h⟩ => ⟨L, h, left_from (hm v) L hL⟩
    obtain ⟨R, hR, hX⟩ := (hS v).rests _ _ _ M h2 (by omega)
    have := (hS v).last _ _ _ M h2
    exact ⟨j, h1, H, M, h2, h3, by omega, by omega, v, R, hR, h3.trans hX⟩
  refine ⟨?_, fun v s X hX => ?_, fun hr v s X hX => ?_, fun k' hf v s X hX => ?_, fun k' l hc hK v m C hR s h1 h2 hAs hall hu => ?_⟩
  · rintro v s S _ ⟨_, ⟨L, hL, rfl⟩, rfl⟩ _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    exact one_down ht (held_chain ht (hm v) (hS v) s L hL M hM) ((hm v).1 _ _ _ _).1 ((hm v).1 _ _ _ _).1
  · obtain ⟨j, h1, _, _, _, _, _, _, h2⟩ := rest hX
    exact Or.inr ⟨j, h1, h2⟩
  · obtain ⟨j, h1, H, M, h2, h3, h4, h5, -⟩ := rest hX
    obtain ⟨h6, h7⟩ := hr v _ _ _ M h2 (by omega)
    exact ⟨j, h1, h5, h6, fun i a b => let ⟨R, hR, hX⟩ := h7 i a b; ⟨R, hR, h3.trans hX⟩⟩
  · obtain ⟨j, h1, H, M, h2, h3, h4, -, h5⟩ := rest hX
    have f := hf v j H M h2 (by omega)
    exact Or.inr ⟨j, h1, h5, fun a C h6 h7 h8 => one_down ht (f.one a C h6 h7 h8) le_rfl h3, fun h6 h7 =>
      (f.voted h6 h7).imp (fun h => le_bot_iff.1 (h3.trans h.le)) fun ⟨i, a, x, b, h⟩ => ⟨i, a, x, b, h3.trans h⟩⟩
  · obtain ⟨R, hR'⟩ : ∃ R, r.result v m = some R ∧ C ≤ R := by
      obtain ⟨L, hL, rfl, hl⟩ := hc v m (fun i _ => r.notes v i) ∅ C hR
      exact (hS v).rests _ _ _ L hL (by omega)
    -- a lock that trimming leaves alone is stored as it is
    have put : ∀ {s N} {L : Lock B}, L ∈ N → ((Λ v).trims v s L).block = L.block → ∃ L' ∈ (Λ v).stored v (r.diary b v) s N, L'.block = L.block ∧ L'.last = L.last := by
      intro s N L hL hb
      unfold Locks.stored
      split
      · exact ⟨L, hL, rfl, rfl⟩
      · exact ⟨_, ⟨L, hL, rfl⟩, hb, ((hm v).2 _ _ _).2⟩
    have stay : ∀ s, m < s → s < m + l → (∀ i, m < i → i < s → (r.outcome P).AllVoteFor i C) → r.Uncontested P s C →
        ∃ L ∈ (Λ v).held v (r.diary b v) s, L.block = C ∧ m + l ≤ L.last := by
      intro s
      induction s with
      | zero => omega
      | succ s ih =>
        intro h1 h2 hall hu
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
        · obtain ⟨L, hL, rfl, hl⟩ := ih h (by omega) (fun i a b => hall i a (by omega)) fun u t ht => hu u t (by omega)
          have hk := hK v s L.block hu
          obtain ⟨L', hL', hb, hl'⟩ : ∃ L' ∈ (Λ v).next v (r.diary b v) s ((Λ v).held v (r.diary b v) s), L'.block = L.block ∧ L'.last = L.last := by
            unfold Locks.next
            split
            · next hset => exact ⟨_, ⟨L, hL, rfl⟩, (hk L rfl).1 ⟨m, h, R, hR'⟩ (hall s h (Nat.lt_succ_self s)) (hA s v hset), ((hm v).1 _ _ _ _).2⟩
            · exact ⟨L, hL, rfl, rfl⟩
          obtain ⟨L'', hL'', hb', hl''⟩ := put (N := _ ∪ (Λ v).writes s _ _) (Or.inl hL') (((hk L' hb).2 ⟨m, h.le, R, hR'⟩).trans hb.symm)
          exact ⟨L'', ⟨hL'', by omega⟩, hb'.trans hb, by omega⟩
        · obtain ⟨L, hL, hb, hl⟩ := hc v m (fun i _ => r.notes v i) ((Λ v).trims v m '' (Λ v).next v (r.diary b v) m ((Λ v).held v (r.diary b v) m)) C hR
          obtain ⟨L'', hL'', hb', hl''⟩ := put (N := (Λ v).next v (r.diary b v) m ((Λ v).held v (r.diary b v) m) ∪ _) (Or.inr hL) (((hK v m C hu L hb).2 ⟨m, le_rfl, R, hR'⟩).trans hb.symm)
          exact ⟨L'', ⟨hL'', by omega⟩, hb'.trans hb, by omega⟩
    obtain ⟨L, hL, rfl, hl⟩ := stay s h1 h2 (fun i a b => hall i a (by omega)) fun u t ht => hu u t (by omega)
    have hk := hK v s L.block hu
    have h3 := (hk L rfl).1 ⟨m, h1, R, hR'⟩ (hall s h1 le_rfl) hAs
    exact ⟨⟨_, ⟨_, ⟨L, hL, rfl⟩, rfl⟩, h3.ge⟩, _, ⟨_, ⟨_, ⟨L, hL, rfl⟩, rfl⟩, rfl⟩, ((hk _ h3).2 ⟨m, h1.le, R, hR'⟩).ge⟩

theorem holdingWorks : HoldingWorks := by
  intro V B _ _ c Λ b r k ht hS hm
  obtain ⟨h1, h2, h3, h4, h5⟩ := holds_each c (fun _ => Λ) b r k (fun _ _ => True) (fun _ _ _ => trivial) ht (fun _ => hS) fun _ => hm
  exact ⟨h1, h2, fun h => h3 fun _ => h, h4, fun k' l hc hK v m C hR s a a' => h5 k' l (fun _ => hc)
    (fun v s C hu L hL => ⟨fun x y _ => (hK v s C hu L hL).1 x y, (hK v s C hu L hL).2⟩) v m C hR s a a' trivial⟩

theorem bothSound : BothSound := fun _ _ _ _ _ _ h h' =>
  ⟨fun j n H L hL => hL.elim (h.last j n H L) (h'.last j n H L), fun j n H L hL => hL.elim (h.rests j n H L) (h'.rests j n H L),
    fun ht j n H hH L hL => hL.elim (h.fits ht j n H hH L) (h'.fits ht j n H hH L)⟩

theorem headsExist : HeadsExist := by
  classical
  intro V B _ _ _ P r hP hc c ht hl fin v s S hsub
  suffices ∃ H, IsHead P.size (P.binds r v s S) s S H by
    obtain ⟨H, hH⟩ := this
    exact ⟨H, (congrArg (fun c : Count V B => H ∈ c.heads v s (P.binds r v s S) S) hP).to_iff.2 hH⟩
  have fmaj : {C | Majority P.size s S.resolved S.all C}.Finite := by
    refine (Set.finite_iUnion (f := fun v : V => {C | v ∈ support S.resolved S.all C}) fun v => ?_).subset fun C hC => ?_
    · by_cases hv : ∃ X, (v, X) ∈ S.all
      · obtain ⟨X, hX⟩ := hv
        exact (fin X).subset fun C ⟨⟨Y, hY, hCY⟩, hone⟩ => hone Y X (hsub hY) hX ▸ hCY
      · exact Set.finite_empty.subset fun C ⟨⟨X, hX, _⟩, _⟩ => hv ⟨X, hsub hX⟩
    · obtain ⟨v, hv⟩ : (support S.resolved S.all C).Nonempty := by
        by_contra hn
        have hC : Majority P.size s S.resolved S.all C := hC
        rw [Majority, Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at hC; omega
      exact Set.mem_iUnion.2 ⟨v, hv⟩
  have flock : (P.binds r v s S).Finite := by
    refine ((Set.finite_singleton (⊥ : B)).union ((Set.finite_Iio s).biUnion (t := fun j => ⋃ u, {X | ∃ R, r.result u j = some R ∧ X ≤ R}) fun j _ => Set.finite_iUnion fun u => ?_)).subset fun X hX => ?_
    · rcases r.result u j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    · exact (hl v s X (Or.inr (Or.inl ⟨_, hX⟩))).imp_right fun ⟨j, h1, u, hw⟩ => Set.mem_biUnion (Set.mem_Iio.2 h1) (Set.mem_iUnion.2 ⟨u, hw⟩)
  let T : Set B := {⊥} ∪ P.binds r v s S ∪ {C | Majority P.size s S.resolved S.all C ∧ ∀ X ∈ P.binds r v s S, OneChain C X}
  have hT : T.Finite := ((Set.finite_singleton _).union flock).union (fmaj.subset fun C hC => hC.1)
  obtain ⟨H, hH⟩ := hT.exists_maximal ⟨⊥, Or.inl (Or.inl rfl)⟩
  have top : ∀ X ∈ T, OneChain X H → X ≤ H := fun X hX h => h.elim id fun h => hH.2 hX h
  refine ⟨H, fun X hX => top X (Or.inl (Or.inr hX)) ?_, fun C hC hl' => top C (Or.inr ⟨hC, hl'⟩) ?_, ?_⟩
  · rcases hH.1 with (rfl | h') | h'
    · exact Or.inr bot_le
    · exact ht _ _ _ X hX H h'
    · exact (h'.2 X hX).symm
  · rcases hH.1 with (rfl | h') | h'
    · exact Or.inr bot_le
    · exact hl' H h'
    · exact c.one s S C H hsub hC h'.1
  · exact hH.1.elim (fun h => h.elim Or.inl fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h.1)
theorem chainWorks : ChainWorks := ⟨countingWorks, majorityReads, headsExist, startWorks, recoveryWorks, outageWorks, locksStay, holdingWorks, bothSound⟩
end Consensus.Layers.Chain

namespace Consensus.Layers.Paper
open Chain
theorem numbersCount : NumbersCount := fun V _ => ⟨fun _ => Set.ncard_empty V, fun _ _ _ h => Set.ncard_le_ncard h (Set.toFinite _),
  fun _ A A' => Set.ncard_union_add_ncard_inter A A'⟩
theorem slowLocks_ok : SlowLocks := by
  intro V B _ k
  refine ⟨⟨fun j n H L hL => hL.2.2.le, fun j n H L ⟨_, hX, hl⟩ hj => hX.2 j le_rfl (by omega), ?_⟩, fun j n H L hL _ => hL.2.1,
    fun j n H X hX => ⟨⟨"slow", X, j + k⟩, ⟨rfl, hX, rfl⟩, rfl, le_rfl⟩⟩
  intro ht j n H hH L ⟨_, hX, _⟩ M hM hl
  obtain ⟨i, hi, h1, R, hR, hM⟩ := hH M hM
  obtain ⟨R', hR', hX⟩ := hX.2 i hi.le (by omega)
  obtain rfl := Option.some.inj (hR.symm.trans hR')
  exact ht _ _ _ hX hM
theorem slowFair : SlowFair := by
  intro V B _ _ P r k q c h v j H L ⟨_, hX, _⟩ _
  refine ⟨fun a C hall ⟨i, h1, h2, h3, hg⟩ hu => ?_, fun ⟨i, h1, h2, hg⟩ hY => ?_⟩
  swap
  · obtain ⟨R, hR, hXR⟩ := hX.2 i h1 h2
    obtain ⟨x, hx, h3⟩ := c.voter i _ hg v (awake_of h hR) (q.sound v i R _ hR hXR)
    exact Or.inr ⟨i, h1, x, hx, h3⟩
  obtain ⟨R, hR, hXR⟩ := hX.2 i h2 h3
  have hui : r.Uncontested P (i + 1) C := fun u t ht => hu u t (by omega)
  have hC := result_has h c q hg (hall i h1 h2) hui hR
  exact h.tree _ _ _ hC hXR
theorem oneProposalOk : OneProposal := by
  intro V B _ _
  refine ⟨⟨fun _ _ _ _ h => h.ge, fun s v S H X hS h => ?_, fun _ _ S _ hQ => hQ.superset rfl, fun s v Q => ?_⟩, fun s p v H Q X h1 h2 => ?_⟩
  · rcases h with ⟨Q, rfl, rfl, rfl⟩ | ⟨_, rfl⟩
    · exact (hS Q rfl).le
    · exact le_rfl
  · ext x; simp [oneProposal]
  · rcases h2 with ⟨Q', h, _, rfl⟩ | ⟨h, _⟩
    · rw [Set.singleton_eq_singleton_iff.1 h]
    · exact absurd h1 (h Q rfl)
/-- **The claims of the paper level hold**, by the glue and the obligations proved above. -/
theorem claimed (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k : Nat) : CoreClaims V B k :=
  coreClaims chainWorks numbersCount slowLocks_ok slowFair oneProposalOk V B k
end Consensus.Layers.Paper
end
