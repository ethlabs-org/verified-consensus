module
public import ConsensusLeanTest.Layers.Check.EpbsWalk
public import ConsensusLeanTest.Layers.Check.Framed

public section

/-! # Heads of today's ePBS, whatever the locks

Not part of the design and not measured. A level with other locks counts and votes in the same way.
What is here is about any such level `On`: nodes with enough votes for a place pass it, and the
voters of a slot vote for the block of a sole honest proposer. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.TodayEpbs
open Chain Epbs Finality Framed Run Relation

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {slot rank : B → Nat}
  {r : Run V (Place onPayload)} {W : Mail V B} {f : Record V (Place onPayload)} {justified : Place onPayload → Option (Nat × Place onPayload)}
  {K : V → Nat → Known (Place onPayload)} {honest : Set V} {locked : V → (time : Nat) → Place onPayload → Prop}

/-- The limits of the nodes. -/
abbrev lim (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload)) (v : V) (t : Nat) : Limits (Place onPayload) := (K v t).limits f
/-- The guide of a node that uses votes `S` of slot `s`. -/
noncomputable abbrev Go (slot rank : B → Nat) (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload)) (r : Run V (Place onPayload))
    (W : Mail V B) (v : V) (s : Nat) (S : Look V (Place onPayload)) : Guide (Place onPayload) :=
  let L := forHead (lim f K) (domain r) v s S.time
  guide slot rank (ready r W) v L.cross L.stop s S

noncomputable abbrev ncards (V : Type) (_ : Nat) (A : Set V) : Nat := A.ncard
theorem cards (V : Type) [Finite V] : Counts (ncards V)   := Paper.numbersCount V

/-- What a node does with proposals. -/
noncomputable abbrev Bt (slot rank : B → Nat) (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload)) (r : Run V (Place onPayload)) (W : Mail V B) : Ballot V (Place onPayload) :=
  ballot slot rank (ready r W) (lim f K) W.lone (r.view (taking W.lone))
/-- How a node counts. -/
noncomputable abbrev Ct (slot rank : B → Nat) (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload)) (r : Run V (Place onPayload)) (W : Mail V B) : Count V (Place onPayload) :=
  count slot rank (ready r W) (lim f K) (domain r)
/-- The level with any locks. -/
noncomputable abbrev On (slot rank : B → Nat) (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload)) (r : Run V (Place onPayload)) (W : Mail V B)
    (binds : Run V (Place onPayload) → V → Nat → Look V (Place onPayload) → Set (Place onPayload)) (vetoes holds : Run V (Place onPayload) → V → Nat → Set (Place onPayload)) : Parts V (Place onPayload) :=
  ⟨Ct slot rank f K r W, Bt slot rank f K r W, binds, vetoes, holds⟩

omit [Finite V] [OrderBot B] in
/-- Blocks form a tree if places do. -/
theorem tree_of (h : Chain.Tree (Place onPayload)) : Chain.Tree B := fun a b c h1 h2 =>
  (h ⟨a, .open⟩ ⟨b, .open⟩ ⟨c, .open⟩ (open_le.2 h1) (open_le.2 h2)).imp block_le block_le

/-- What a node takes at a block where it may stop is what it settles, if it has the payload whenever it settles for it. -/
theorem side_iff {v s} {S : Look V (Place onPayload)} {Y D : Place onPayload} (hD : (Go slot rank f K r W v s S).Step Y D) (hp : D.payload ≠ .open)
    (hm : (⟨D.block, .missed⟩ : Place onPayload) ∈ (forHead (lim f K) (domain r) v s S.time).cross) (hs : Settles slot rank (ready r W) v s S D.block → (⟨D.block, .paid⟩ : Place onPayload) ∈ (forHead (lim f K) (domain r) v s S.time).cross)
    (hY : Y ∈ (forHead (lim f K) (domain r) v s S.time).stop) : D.payload = .paid ↔ Settles slot rank (ready r W) v s S D.block := by
  have hle : slot D.block ≤ s := Nat.le_of_lt_succ ((side_counts hp).1 (hD.1.2.2 hY))
  have e := from_open hD.1.1 hp
  by_contra hn
  obtain ⟨q, hq, hq', hc⟩ : ∃ q : Payload, q ≠ .open ∧ q ≠ D.payload ∧ (⟨D.block, q⟩ : Place onPayload) ∈ (forHead (lim f K) (domain r) v s S.time).cross ∧
      (q = .paid ↔ Settles slot rank (ready r W) v s S D.block) := by
    by_cases h : Settles slot rank (ready r W) v s S D.block
    · exact ⟨.paid, by decide, fun h1 => hn ⟨fun _ => h, fun _ => h1.symm⟩, hs h, ⟨fun _ => h, fun _ => rfl⟩⟩
    · exact ⟨.missed, by decide, fun h1 => hn ⟨fun h2 => (by rw [h2] at h1; cases h1), fun h2 => absurd h2 h⟩, hm, ⟨fun h2 => (by cases h2), fun h2 => absurd h2 h⟩⟩
  have hne : (⟨D.block, q⟩ : Place onPayload) ≠ D := fun h => hq' (congrArg Place.payload h)
  have h1 := hD.2 ⟨D.block, q⟩ ⟨by rw [e]; exact open_cover hq, hc.1, fun _ => (side_counts hq).2 (Nat.lt_succ_of_le hle)⟩ hne
  have h2 := other_side (slot := slot) (rank := rank) (n := s + 1) (T := Settles slot rank (ready r W) v s S) (s := s) (S := S) (cross := (forHead (lim f K) (domain r) v s S.time).cross) (stop := (forHead (lim f K) (domain r) v s S.time).stop)
    (D := ⟨D.block, q⟩) (D' := D) hq hp rfl hne.symm hc.2
  exact h1.elim (fun h => absurd h h2.asymm) fun h => absurd h.1 h2.ne'

omit [Finite V] in
/-- A vote does not go below the head. -/
theorem picks_up {s v S H X} (hQ : ∀ Q ∈ S, Q.parent < Q.block) : (Bt slot rank f K r W).picks s v S H X → H ≤ X := by
  rintro (⟨Q, hS, rfl, rfl⟩ | ⟨-, Y, hY, hw, -⟩)
  · exact (hQ Q hS).le
  · obtain rfl : Y = H := hY.1
    exact walk_le hw
omit [Finite V] in
/-- Votes are taken from received proposals. -/
theorem takes_among {s v S Q} (h : Q ∈ (Bt slot rank f K r W).takes s v S) : Q ∈ S := by
  rw [h.1]; rfl

section
variable {G : Parts V (Place onPayload)} (R : RunsOf G locked slot rank r W f justified K honest)
include R

omit [Finite V] in
theorem dom_ok : Domain r (domain r) := by
  have h := (domains V _ _ r R.chain R.tied.knows).1
  refine ⟨fun v s C hC => Or.inl (h.frozen v s hC), fun v s Q hQ C hC => Or.inl (h.proposed v s Q hQ C hC), fun v s b hb a ha => ?_⟩
  rcases hb with hb | ⟨h1, h2⟩
  · exact Or.inl (h.below v s b hb a ha)
  · rcases (block_le ha).eq_or_lt with e | e
    · rcases same_block ha e with h3 | rfl
      · exact Or.inl (by rwa [show a = ⟨b.block, .open⟩ from Place.ext e h3])
      · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (h.below v s _ h2 a (le_open ha e))
omit [Finite V] in
theorem cross_has {v t} : (lim f K v t).cross ⊆ r.has v t := fun C ⟨_, X, hX, hC⟩ => R.tied.knows.below v t X (R.tied.same v t ▸ hX.1) C hC
omit [Finite V] in
theorem cross_finite (v t) : (lim f K v t).cross.Finite := (R.tied.knows.finite v t).subset (cross_has R)
omit [Finite V] in
theorem below_finite {v s t} : ∀ D ∈ (forHead (lim f K) (domain r) v s t).cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite := fun D hD =>
  (R.tied.knows.finite v t).subset fun Y hY => R.tied.knows.below v t D (cross_has R (forHead_sub hD)) Y hY
omit [Finite V] in
/-- The places of a block are alike for finality. -/
theorem same_stop {v t} {X Y : Place onPayload} (hX : X ∈ (lim f K v t).stop) (hXY : X ≤ Y) (hb : Y.block = X.block) (hY : Y ∈ r.has v t) : Y ∈ (lim f K v t).stop := by
  obtain ⟨-, h2, h3⟩ := hX
  have e : f.height Y = f.height X := by rw [R.placed.height Y, R.placed.height X, hb]
  refine ⟨R.tied.same v t ▸ hY, h2.trans hXY, h3.imp (by rw [e]; exact id) fun ⟨h4, h5⟩ => ⟨by rw [e]; exact h4, fun J hJ => (h5 J (e ▸ hJ)).trans hXY⟩⟩

omit [Finite V] in
theorem look_fits {v s d t} : ∀ x X, (x, X) ∈ (r.look v s d t).resolved → X.Fits slot s := fun x X h => R.placed.fits v s d x X h.1 ⟨v, _, h.2.1⟩
omit [Finite V] in
theorem view_fits {v s} : ∀ x X, (x, X) ∈ (r.view (Bt slot rank f K r W) v s).resolved → X.Fits slot s := by
  rintro x X (h | ⟨⟨Q, y⟩, ⟨⟨h1, h2, -⟩, -, h3, -⟩, rfl⟩)
  · exact look_fits R x X h
  · exact R.placed.listed s v Q (takes_among h1) x X h2 ⟨v, _, h3⟩

/-- **A head extends each place with enough votes**, if no lock is against the place and it fits the limits. -/
theorem strong_takes {v s} {S : Look V (Place onPayload)} {M : Place onPayload → Prop} (hM : Strong s S M) (hsub : S.resolved ⊆ S.all) (hfit : ∀ x X, (x, X) ∈ S.resolved → X.Fits slot s) {L : Set (Place onPayload)} {C H : Place onPayload}
    (hH : H ∈ (Ct slot rank f K r W).heads v s L S) (hL : ∀ X ∈ L, OneChain C X) (hr : OneChain C (lim f K v S.time).root) (hm : M C)
    (hin : (forHead (lim f K) (domain r) v s S.time).Fits C) : C ≤ H := by
  obtain ⟨X, hX, hwalk, hend⟩ := hH
  have hRX : (forHead (lim f K) (domain r) v s S.time).root ≤ X := hX.2 (Or.inl rfl)
  rcases hin with hin | hin
  swap; · exact (hin.trans hRX).trans (walk_le hwalk)
  have one : OneChain C X := hX.1.elim (fun e => by rw [e, forHead_root]; exact hr) (hL X)
  refine one.elim (·.trans (walk_le hwalk)) fun hXC => ?_
  exact walk_le (strong_all hM hsub R.placed.later hfit (below_finite R) hXC hm (fun D h1 h2 => cross_between hin (hRX.trans h1.le) h2) hwalk hend).2

end

/-- **There is a head, and it is a block where it may stop, or a lock.** -/
theorem heads_on {G : Parts V (Place onPayload)} (R : RunsOf G locked slot rank r W f justified K honest) (few : 3 * {v | f.Offends v}.ncard < Nat.card V) {v s} {S : Look V (Place onPayload)} {L : Set (Place onPayload)} (fit : ∀ X ∈ L, (lim f K v S.time).Fits X) :
    (L.Finite → (∀ X ∈ L, ∀ Y ∈ L, OneChain X Y) → ((Ct slot rank f K r W).heads v s L S).Nonempty) ∧ ∀ H ∈ (Ct slot rank f K r W).heads v s L S, H ∈ (lim f K v S.time).stop ∨ H ∈ L := by
  have same : forHead (lim f K) (domain r) v s S.time = (lim f K v S.time).inside (if S.time = 4 * s + 5 then domain r v s else Set.univ) := by
    unfold forHead; split
    · rfl
    · exact inside_univ.symm
  obtain ⟨h1, h2⟩ := heads_of (L := lim f K v S.time) (D := if S.time = 4 * s + 5 then domain r v s else Set.univ) (locks := L)
    (g := Go slot rank f K r W v s S) (congrArg Limits.cross same) (congrArg Limits.stop same)
    (tells R.ranks (below_finite R)) (cross_finite R v _) (rootInReach V _ f justified K _ r honest R.finality R.tied few v _) (fun X hX => hX.2.1) fit
  have hH : ∀ {H}, H ∈ (Ct slot rank f K r W).heads v s L S ↔ (Go slot rank f K r W v s S).IsEnd (insert (lim f K v S.time).root L) H := by
    intro H; rw [← forHead_root (Φ := lim f K) (dom := domain r) (v := v) (s := s) (t := S.time)]; exact Iff.rfl
  exact ⟨fun hf one => have ⟨H, h⟩ := h1 hf one; ⟨H, hH.2 h⟩, fun H h => (h2 H (hH.1 h)).imp_right And.right⟩

/-! ## The slot of a sole proposer -/

section
variable {binds : Run V (Place onPayload) → V → Nat → Look V (Place onPayload) → Set (Place onPayload)} {vetoes holds : Run V (Place onPayload) → V → Nat → Set (Place onPayload)}
  (R : RunsOf (On slot rank f K r W binds vetoes holds) locked slot rank r W f justified K honest)
  {s : Nat} {p w : V} {Q : Proposal V (Place onPayload)} (hs : r.Good (Ct slot rank f K r W) s) (hl : r.OnlyLeader s p Q) (hW : Passed r W s) (hlone : W.lone w (4 * s + 5)) (hws : w ∈ r.up s 5) (he : w ∉ r.early (s + 1))
  {M M' : Place onPayload → Prop} (hM : Strong s (r.look p s 4 (4 * s + 4)) M) (hM' : Strong s (r.view (Bt slot rank f K r W) w s) M')
  {Z : Place onPayload} (hZ : M Z) (hZ' : Alike {D | Z ≤ D} (r.look p s 4 (4 * s + 4)) (r.view (Bt slot rank f K r W) w s) → M' Z)
  (single : ∃ x Y, (x, Y) ∈ (r.look p s 4 (4 * s + 4)).resolved ∧ Z ≤ Y ∧ x ∉ votedTwice (r.look p s 4 (4 * s + 4)).all)
  (h0 : (lim f K p (4 * s + 4)).root ≤ Z) (h0' : (lim f K w (4 * s + 5)).root ≤ Z)
  (free : ∀ v, ∀ d ≤ 1, ∀ D ∈ r.has v (4 * (s + 1) + d), Z ≤ D → D ∈ (lim f K v (4 * (s + 1) + d)).stop)
include R hs hl hW hlone hws he hM hM' hZ hZ' single h0 h0' free

/-- **A sole proposer and a voter find the same head**, if both have enough votes for a place `Z` that extends their roots, and may stop at each place after it. No lock of the proposer is beyond `Z`, and none of the
voter is beyond the head of the proposer. -/
theorem sole_head (low : ∀ X ∈ binds r p s (r.look p s 4 (4 * s + 4)), X ≤ Z) : r.received (s + 1) w = {Q} ∧ Q.block ∈ (Ct slot rank f K r W).enters w s ∧ Z ≤ Q.parent ∧
      ∀ L, (∀ X ∈ L, X ≤ Q.parent) → ∀ H ∈ (Ct slot rank f K r W).heads w s L (r.view (Bt slot rank f K r W) w s), H = Q.parent := by
  obtain ⟨hlead, honly⟩ := hl
  obtain ⟨hp, hlt, hD, H, hH, hbd⟩ := R.chain.proposes s p Q (hlead ▸ rfl)
  rw [hD] at hH
  replace hbd : Q.parent = H := hbd
  have h := R.chain
  have hc := cards V
  have ht := h.tree
  have tB := tree_of ht
  have hk := R.tied.knows
  have hd := dom_ok R
  set S := r.look p s 4 (4 * s + 4) with hS
  obtain ⟨X, hX, h1, h2⟩ := hH
  have e1 : forHead (lim f K) (domain r) p s S.time = lim f K p (4 * s + 4) := forHead_propose
  have hR : (lim f K p (4 * s + 4)).root ≤ X := by have := hX.2 (Or.inl rfl); rwa [e1] at this
  have hXM : X ≤ Z := hX.1.elim (fun e => by rw [e, e1]; exact h0) (low X)
  obtain ⟨x, Y, hY, hMY, hx⟩ := single
  have hZp : Z ∈ (lim f K p (4 * s + 4)).stop := free p 0 (by omega) _ (Walk.sees h hk (Or.inl rfl) hY hMY) le_rfl
  obtain ⟨-, hMwalk⟩ := strong_all hM look_sub R.placed.later (look_fits R) (below_finite R) hXM hZ (fun D h3 h4 => by rw [e1]; exact ⟨hR.trans h3.le, Z, hZp, h4⟩) h1 h2
  have hMH : Z ≤ H := walk_le hMwalk
  have hHQ : H ≤ Q.block := hbd.ge.trans hlt.le
  have hrec : r.received (s + 1) w = {Q} := (honly w hws).antisymm (Set.singleton_subset_iff.2
    (hs.proposal (p, Q) (hlead ▸ rfl) w hws he (h0'.trans (hMH.trans hHQ))))
  have hQ : Q ∈ r.received (s + 1) w := hrec ▸ rfl
  have al := leader_view_of h hs hp hD hws he hrec (Set.ext fun Q' => ⟨fun h => (Set.singleton_eq_singleton_iff.1 h.1).symm, fun h => ⟨congrArg _ (show Q' = Q from h).symm, hlone⟩⟩)
  have hT : ∀ {D}, Z ≤ D → (lim f K p (4 * s + 4)).root ≤ D ∧ (lim f K w (4 * s + 5)).root ≤ D := fun h3 => ⟨h0.trans h3, h0'.trans h3⟩
  have seen : ∀ {D}, Z ≤ D → (∃ x Y, (x, Y) ∈ S.resolved ∧ D ≤ Y ∧ x ∉ votedTwice S.all) → D ∈ (lim f K p (4 * s + 4)).stop ∧ D ∈ (lim f K w (4 * s + 5)).stop := fun hD ⟨x, Y, hY, hDY, hx⟩ =>
    ⟨free p 0 (by omega) _ (Walk.sees h hk (Or.inl rfl) hY hDY) hD, free w 1 le_rfl _ (Walk.sees h hk (Or.inr rfl) (((al.2 x hx Y).2 (hT (hD.trans hDY))).1 hY) hDY) hD⟩
  have hMs := seen le_rfl ⟨x, Y, hY, hMY, hx⟩
  have near : ∀ {D}, D ≤ H → D ∈ domain r w s := fun h3 => hd.proposed w s Q hQ _ (h3.trans hHQ)
  have hasw : ∀ {D}, D ≤ H → D ∈ r.has w (4 * s + 5) := fun h3 => hk.below w _ _ (h.onParent (s + 1) w Q hQ).2 _ (h3.trans hHQ)
  have hMd : Z ∈ ((lim f K w (4 * s + 5)).inside (domain r w s)).stop := ⟨hMs.2, fun _ => near hMH⟩
  refine ⟨hrec, ?_, hMH.trans hbd.ge, fun L hL H' ⟨X', hX', h1', h2'⟩ => ?_⟩
  · have hq : Q.block ∈ (lim f K w (4 * s + 5)).stop := free w 1 le_rfl _ (h.onParent (s + 1) w Q hQ).2 (hMH.trans hHQ)
    change Q.block ∈ (forHead (lim f K) (domain r) w s (4 * s + 5)).cross
    rw [forHead_vote]
    exact ⟨(hT (hMH.trans hHQ)).2, _, ⟨hq, fun _ => hd.proposed w s Q hQ _ le_rfl⟩, le_rfl⟩
  have e2 : forHead (lim f K) (domain r) w s (r.view (Bt slot rank f K r W) w s).time = (lim f K w (4 * s + 5)).inside (domain r w s) := forHead_vote
  have hR' : (lim f K w (4 * s + 5)).root ≤ X' := by have := hX'.2 (Or.inl rfl); rwa [e2] at this
  have hXH' : X' ≤ H := hX'.1.elim (fun e => by rw [e, e2]; exact h0'.trans hMH) fun h => (hL X' h).trans hbd.le
  have alM : Alike {D | Z ≤ D} S (r.view (Bt slot rank f K r W) w s) := ⟨al.1, fun x hx X => ⟨(al.2 x hx X).1, fun h3 => (al.2 x hx X).2 (hT h3)⟩⟩
  have hup := hp
  -- from there on the voter takes the steps of the proposer
  have missed : ∀ {Y D}, Z ≤ Y → Y ∈ (lim f K p (4 * s + 4)).stop → Y = ⟨D, .open⟩ → (⟨D, .missed⟩ : Place onPayload) ∈ (lim f K p (4 * s + 4)).cross := fun {Y D} hMY hY e =>
    have h3 : (⟨D, .missed⟩ : Place onPayload) ∈ (lim f K p (4 * s + 4)).stop := same_stop R hY (by rw [e]; exact open_le.2 le_rfl) (by rw [e]) (R.placed.missed p _ D (by rw [← e]; exact R.tied.same p _ ▸ hY.1))
    ⟨h3.2.1, _, h3, le_rfl⟩
  have go := along (slot := slot) (rank := rank) (came := ready r W) (came' := ready r W) (v := p) (v' := w) (S := S) (S' := r.view (Bt slot rank f K r W) w s) (s := s) (C := Z) (H := H)
    (cross := (forHead (lim f K) (domain r) p s S.time).cross) (stop := (forHead (lim f K) (domain r) p s S.time).stop)
    (cross' := (forHead (lim f K) (domain r) w s (r.view (Bt slot rank f K r W) w s).time).cross) (stop' := (forHead (lim f K) (domain r) w s (r.view (Bt slot rank f K r W) w s).time).stop)
    (below_finite R) alM (by rw [e1]; exact hMs.1) (by rw [e2]; exact hMd) (fun D h3 hp hcD => ?_) (fun Y D hMY hYs hYs' hp hstep hDH => ?_) (fun Y hMY hYs hp hle => ?_) hMwalk h2
  · refine Eq.trans ?_ hbd.symm
    rcases ht _ _ H hXH' hMH with h3 | h3
    · obtain ⟨-, hMwalk'⟩ := strong_all hM' view_sub R.placed.later (view_fits R) (below_finite R) h3 (hZ' alM) (fun D h3 h4 => by rw [e2]; exact ⟨hR'.trans h3.le, Z, hMd, h4⟩) h1' h2'
      exact ends_unique hMwalk' go.1 h2' go.2 (fun _ _ => rfl) fun _ _ _ => Iff.rfl
    · exact ends_unique h1' (on_walk ht go.1 h3 hXH') h2' go.2 (fun _ _ => rfl) fun _ _ _ => Iff.rfl
  · rw [e1, e2]
    have hDs := seen h3.le (Walk.good_vote hc h hs.toOnTime hup ((open_counts hp).1 hcD))
    have hDd : D ∈ domain r w s → D ∈ ((lim f K w (4 * s + 5)).inside (domain r w s)).stop := fun h => ⟨hDs.2, fun _ => h⟩
    exact ⟨fun _ => ⟨(hT h3.le).1, D, hDs.1, le_rfl⟩, fun _ h4 => ⟨(hT h3.le).2, D, hDd (near h4), le_rfl⟩, fun _ => hDs.1,
      fun ⟨_, E, ⟨_, h4⟩, h5⟩ => hDd (hd.below w s E (h4 ⟨Z, hMs.2, near hMH⟩) D h5)⟩
  · -- both settle the payload in the same way
    have hle : slot D.block ≤ s := Nat.le_of_lt_succ ((side_counts hp).1 (hstep.1.2.2 hYs))
    have e := from_open hstep.1.1 hp
    rw [e1] at hYs
    have hYs2 : Y ∈ (lim f K w (4 * s + 5)).stop := by rw [e2] at hYs'; exact hYs'.1
    have hDc : D ∈ (lim f K p (4 * s + 4)).cross := e1 ▸ hstep.1.2.1
    have hDp : D ∈ (lim f K p (4 * s + 4)).stop := same_stop R hYs hstep.1.1.1.le (is_open e).1.symm (cross_has R hDc)
    have hDw : D ∈ ((lim f K w (4 * s + 5)).inside (domain r w s)).stop := ⟨same_stop R hYs2 hstep.1.1.1.le (is_open e).1.symm (hasw hDH), fun _ => near hDH⟩
    have hYpaid : Y ≤ ⟨D.block, .paid⟩ := by rw [e]; exact open_le.2 le_rfl
    have paidHas : Settles slot rank (ready r W) p s S D.block → (⟨D.block, .paid⟩ : Place onPayload) ∈ r.has p (4 * s + 4) := by
      rintro ⟨a1, a2⟩
      by_cases hsl : slot D.block = s
      · have := a1 hsl
        unfold ready at this
        rw [ite_eq_right (show S.time ≠ 4 * s + 5 from Nat.ne_of_lt (Nat.lt_succ_self _))] at this
        exact this.1
      · obtain ⟨x, Z, hZ, hZ', -⟩ := Walk.good_vote hc h hs.toOnTime hup (a2 hsl).1
        exact Walk.sees h hk (Or.inl rfl) hZ hZ'
    have hside : D.payload = .paid ↔ Settles slot rank (ready r W) p s S D.block := side_iff hstep hp (by rw [e1]; exact missed hMY hYs e)
      (fun h3 => by
        rw [e1]
        have h4 : (⟨D.block, .paid⟩ : Place onPayload) ∈ (lim f K p (4 * s + 4)).stop := same_stop R hYs hYpaid (is_open e).1.symm (paidHas h3)
        exact ⟨h4.2.1, _, h4, le_rfl⟩) (by rw [e1]; exact hYs)
    have hbound : bound r W w s D.block ↔ D.payload = .paid := by
      have h3 : bound r W w s D.block ↔ (⟨D.block, .paid⟩ : Place onPayload) ≤ Q.block :=
        ⟨fun ⟨_, Q', h4, h5⟩ => by rw [hrec] at h4; exact (Set.singleton_eq_singleton_iff.1 h4) ▸ h5, fun h4 => ⟨hlone, Q, hrec, h4⟩⟩
      rw [h3]
      refine ⟨fun h4 => ?_, fun h4 => by rw [← h4]; exact hDH.trans hHQ⟩
      by_contra h5
      have : D.payload = .missed := by revert hp h5; cases D.payload <;> simp
      exact sides tB h4 (by rw [← this]; exact hDH.trans hHQ)
    have same : Settles slot rank (ready r W) w s (r.view (Bt slot rank f K r W) w s) D.block ↔ Settles slot rank (ready r W) p s S D.block := by
      have hsc : ∀ q, q ≠ .open → score (ncards V) s S (⟨D.block, q⟩ : Place onPayload) = score (ncards V) s (r.view (Bt slot rank f K r W) w s) ⟨D.block, q⟩ := fun q _ =>
        alM.score fun Z hZ => hMY.trans ((show Y ≤ ⟨D.block, q⟩ by rw [e]; exact open_le.2 le_rfl).trans hZ)
      by_cases hsl : slot D.block = s
      · have e3 : Settles slot rank (ready r W) p s S D.block ↔ (⟨D.block, .paid⟩ : Place onPayload) ∈ r.has p (4 * s + 4) ∧ Says False (W p s 4) (W p s 4) D.block := by
          refine (show _ ↔ ready r W p s S.time D.block from ⟨fun h => h.1 hsl, fun h => ⟨fun _ => h, fun h1 => absurd hsl h1⟩⟩).trans ?_
          unfold ready
          rw [ite_eq_right (show S.time ≠ 4 * s + 5 from Nat.ne_of_lt (Nat.lt_succ_self _))]
        have e4 : Settles slot rank (ready r W) w s (r.view (Bt slot rank f K r W) w s) D.block ↔ (bound r W w s D.block ∨ (⟨D.block, .paid⟩ : Place onPayload) ∈ r.has w (4 * s + 3)) ∧ Says (bound r W w s D.block) (W w s 3) (W w s 5) D.block := by
          refine (show _ ↔ ready r W w s (4 * s + 5) D.block from ⟨fun h => h.1 hsl, fun h => ⟨fun _ => h, fun h1 => absurd hsl h1⟩⟩).trans ?_
          unfold ready
          rw [ite_eq_left rfl]
        have b1 := hW 3 le_rfl (by omega) w (h.before s 3 5 (by omega) hws) p hup (by omega)
        have b2 := hW 4 (by omega) le_rfl p hup w hws fun _ => he
        rw [e4]
        rw [hside, e3] at hbound
        rw [e3]
        by_cases hhas : (⟨D.block, .paid⟩ : Place onPayload) ∈ r.has p (4 * s + 4)
        · have h5 := says_agree b1 b2 D.block (bound r W w s D.block) (hbound.trans (and_iff_right hhas))
          rw [h5, hbound]
          exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
        · refine ⟨fun ⟨h5, _⟩ => ?_, fun h5 => absurd h5.1 hhas⟩
          refine absurd (h5.elim (fun h6 => (hbound.1 h6).1) fun h6 => ?_) hhas
          exact (hs.relay 3 (by omega) (by omega) w (h.before s 3 5 (by omega) hws) p hup (by omega)).2 _ h6 (h0.trans (hMY.trans hYpaid))
      · have e3 : ∀ {v} {S : Look V (Place onPayload)}, Settles slot rank (ready r W) v s S D.block ↔ ncards V s (heard S.all) < 2 * score (ncards V) s S (⟨D.block, .paid⟩ : Place onPayload) ∧
            score (ncards V) s S (⟨D.block, .missed⟩ : Place onPayload) ≤ score (ncards V) s S ⟨D.block, .paid⟩ := ⟨fun h => h.2 hsl, fun h => ⟨fun h1 => absurd h1 hsl, fun _ => h⟩⟩
        rw [e3, e3, hsc _ (by decide), hsc _ (by decide), alike_all alM]
    refine ⟨⟨⟨hstep.1.1, ?_, fun _ => (side_counts hp).2 (Nat.lt_succ_of_le hle)⟩, fun D' hD' hne => Or.inl ?_⟩, by rw [e1]; exact hDp, by rw [e2]; exact hDw⟩
    · rw [e2]; exact ⟨hDw.1.2.1, D, hDw, le_rfl⟩
    · obtain ⟨h3, h4⟩ := from_open' hD'.1 (is_open e).2 (below_finite R D' hD'.2.1)
      exact other_side hp h3 (h4.trans (is_open e).1) hne (hside.trans same.symm)
  · -- the walk does not stop before the payload is settled
    rw [e1] at hYs
    exact ⟨⟨Y.block, .missed⟩, by rw [show Y = ⟨Y.block, .open⟩ from Place.ext rfl hp]; exact open_cover (by decide), by rw [e1]; exact missed hMY hYs (Place.ext rfl hp), fun _ => (side_counts (by simp)).2 (Nat.lt_succ_of_le hle)⟩

/-- **The voter votes for the proposal**, also if it holds a lock on the proposal itself. -/
theorem sole_vote (low : ∀ X ∈ binds r p s (r.look p s 4 (4 * s + 4)), X ≤ Z) (cov : Q.parent ⋖ Q.block) {L : Set (Place onPayload)} (hL : ∀ X ∈ L, X ≤ Q.block) {H X : Place onPayload}
    (hH : H ∈ (Ct slot rank f K r W).heads w s L (r.view (Bt slot rank f K r W) w s)) (hX : (Bt slot rank f K r W).picks (s + 1) w (r.open (On slot rank f K r W binds vetoes holds) w s) H X) : X = Q.block := by
  obtain ⟨hrec, hent, hZQ, same⟩ := sole_head R hs hl hW hlone hws he hM hM' hZ hZ' single h0 h0' free low
  have hQ : Q ∈ r.received (s + 1) w := hrec ▸ rfl
  have only : ∀ Q' ∈ r.open (On slot rank f K r W binds vetoes holds) w s, Q' = Q := fun Q' h => hl.2 w hws h.1
  by_cases hb : ∀ Y ∈ L, Y ≤ Q.parent
  · obtain rfl := same L hb H hH
    rcases hX with ⟨Q', hQ', -, h⟩ | ⟨h, -⟩
    · rw [h, only Q' hQ']
    · exact absurd rfl (h Q ⟨hQ, hent⟩)
  push Not at hb
  obtain ⟨Y, hY, hn⟩ := hb
  obtain ⟨hslot, hopen⟩ := R.placed.proposal (s + 1) w Q hQ
  -- nothing after a block of the new slot counts yet
  have ends : ∀ {T : B → Prop} {cross stop : Set (Place onPayload)} {S : Look V (Place onPayload)} {E}, (∀ D ∈ cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite) → Q.block ∈ stop →
      ReflTransGen (settling slot rank (s + 1) T cross stop s S).Step Q.block E → E = Q.block := by
    intro T cross stop S E fin hst hw
    rcases hw.cases_head with h | ⟨D, hD, -⟩
    · exact h.symm
    · obtain ⟨h1, h2⟩ := from_open' hD.1.1 hopen (fin D hD.1.2.1)
      have := (side_counts h1).1 (hD.1.2.2 hst)
      rw [h2, hslot] at this
      exact absurd this (lt_irrefl _)
  obtain ⟨X', hX', hwalk, hend⟩ := hH
  have e2 : forHead (lim f K) (domain r) w s (r.view (Bt slot rank f K r W) w s).time = (lim f K w (4 * s + 5)).inside (domain r w s) := forHead_vote
  have hXQ : X' ≤ Q.block := hX'.1.elim (fun e => by rw [e, e2]; exact (h0'.trans hZQ).trans cov.1.le) (hL X')
  have hn' : ¬ X' ≤ Q.parent := fun h => hn ((hX'.2 (Or.inr hY)).trans h)
  obtain rfl : X' = Q.block := by
    have h3 := (R.chain.tree _ _ _ hXQ cov.1.le).resolve_left hn'
    exact hXQ.lt_or_eq.resolve_left fun h4 => cov.2 (lt_of_le_not_ge h3 hn') h4
  have hstop : Q.block ∈ (lim f K w (4 * s + 5)).stop := free w 1 le_rfl _ (R.chain.onParent (s + 1) w Q hQ).2 (hZQ.trans cov.1.le)
  obtain rfl : H = Q.block := ends (below_finite R) (by rw [e2]; exact ⟨hstop, fun _ => (dom_ok R).proposed w s Q hQ _ le_rfl⟩) hwalk
  rcases hX with ⟨Q', hQ', h, -⟩ | ⟨-, Y', hY', hw, -⟩
  · rw [only Q' hQ'] at h
    exact absurd h cov.1.ne
  · obtain rfl : Y' = Q.block := hY'.1
    exact ends (fun D hD => (R.tied.knows.finite w _).subset fun Y hY => R.tied.knows.below w _ D (cross_has R hD.1) Y hY) (Set.mem_univ _) hw
end

end Consensus.Layers.TodayEpbs
end
