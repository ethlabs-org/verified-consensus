module
public import ConsensusLeanLayers.Check.EpbsWalk
public import ConsensusLeanLayers.Check.Framed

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

/-- **A head extends each place that wins**, if no lock is against the place and it fits the limits. -/
theorem head_takes {v s} {S : Look V (Place onPayload)} (hsub : S.resolved ⊆ S.all) (hfit : ∀ x X, (x, X) ∈ S.resolved → X.Fits slot s) {L : Set (Place onPayload)} {C H : Place onPayload}
    (hH : H ∈ (Ct slot rank f K r W).heads v s L S) (hL : ∀ X ∈ L, OneChain C X) (hr : OneChain C (lim f K v S.time).root) (hm : Wins (ncards V) s S C)
    (hin : (forHead (lim f K) (domain r) v s S.time).Fits C) : C ≤ H := by
  obtain ⟨X, hX, hwalk, hend⟩ := hH
  have hRX : (forHead (lim f K) (domain r) v s S.time).root ≤ X := hX.2 (Or.inl rfl)
  rcases hin with hin | hin
  swap; · exact (hin.trans hRX).trans (walk_le hwalk)
  have one : OneChain C X := hX.1.elim (fun e => by rw [e, forHead_root]; exact hr) (hL X)
  refine one.elim (·.trans (walk_le hwalk)) fun hXC => ?_
  exact walk_le (passes_all hsub R.chain.tree R.placed.later hfit (below_finite R) hXC hm (fun D h1 h2 => cross_between hin (hRX.trans h1.le) h2) hwalk hend).2

end

/-- **There is a head, and it is a block where it may stop, or for a voter a lock.** -/
theorem heads_on {G : Parts V (Place onPayload)} (R : RunsOf G locked slot rank r W f justified K honest) (few : 3 * {v | f.Offends v}.ncard < Nat.card V) {v s} {S : Look V (Place onPayload)} {L : Set (Place onPayload)} (fit : ∀ X ∈ L, (lim f K v S.time).Fits X) :
    (L.Finite → (∀ X ∈ L, ∀ Y ∈ L, OneChain X Y) → ((Ct slot rank f K r W).heads v s L S).Nonempty) ∧ ∀ H ∈ (Ct slot rank f K r W).heads v s L S, H ∈ (lim f K v S.time).stop ∨ S.time = 4 * s + 5 ∧ H ∈ L := by
  have same : forHead (lim f K) (domain r) v s S.time = (lim f K v S.time).inside (if S.time = 4 * s + 5 then domain r v s else Set.univ) := by
    unfold forHead; split
    · rfl
    · exact inside_univ.symm
  obtain ⟨h1, h2⟩ := heads_of (L := lim f K v S.time) (D := if S.time = 4 * s + 5 then domain r v s else Set.univ) (locks := L)
    (g := Go slot rank f K r W v s S) (congrArg Limits.cross same) (congrArg Limits.stop same)
    (tells R.ranks (below_finite R)) (cross_finite R v _) (rootInReach V _ f justified K _ r honest R.finality R.tied few v _) (fun X hX => hX.2.1) fit
  have hH : ∀ {H}, H ∈ (Ct slot rank f K r W).heads v s L S ↔ (Go slot rank f K r W v s S).IsEnd (insert (lim f K v S.time).root L) H := by
    intro H; rw [← forHead_root (Φ := lim f K) (dom := domain r) (v := v) (s := s) (t := S.time)]; exact Iff.rfl
  exact ⟨fun hf one => have ⟨H, h⟩ := h1 hf one; ⟨H, hH.2 h⟩, fun H h => (h2 H (hH.1 h)).imp_right (And.imp_left fun h3 => by_contra fun h4 => h3 (ite_eq_right h4))⟩

omit [Finite V] in
/-- What a voter looks among came before the freeze or belongs to a proposal. -/
theorem domain_from {G : Parts V (Place onPayload)} (R : RunsOf G locked slot rank r W f justified K honest) {v s} (direct : ∀ Q ∈ r.received (s + 1) v, Q.parent ⋖ Q.block) : ∀ D ∈ domain r v s,
    D ∈ r.has v (4 * s + 3) ∨ ∃ Q ∈ r.received (s + 1) v, D ≤ Q.block ∨ Q.block ≤ D ∨ ∀ u t, Q.parent ∈ r.has u t → D ∈ r.has u t := by
  rintro D (⟨-, h⟩ | ⟨h1, h⟩)
  · exact h.imp_right fun ⟨Q, hQ, h⟩ => ⟨Q, hQ, Or.inl h⟩
  have e₀ : (⟨D.block, .missed⟩ : Place onPayload) = D := Place.ext rfl h1.symm
  rcases h with ⟨-, h | ⟨Q, hQ, h⟩⟩
  · exact Or.inl (e₀ ▸ R.placed.missed _ _ _ h)
  refine Or.inr ⟨Q, hQ, Or.inr ?_⟩
  have h2 := R.placed.proposal _ _ Q hQ
  have h3 : (⟨D.block, .open⟩ : Place onPayload) ≤ D := open_self
  rcases h.eq_or_lt with e | e
  · exact Or.inl (e ▸ h3)
  · refine Or.inr fun u t hu => ?_
    have h4 : (⟨D.block, .open⟩ : Place onPayload) ≤ Q.parent := (R.chain.tree _ _ _ h (direct Q hQ).1.le).elim id fun h5 => h5.lt_or_eq.elim (fun h5 => absurd e ((direct Q hQ).2 h5)) fun h5 => h5.ge
    exact e₀ ▸ R.placed.missed u t _ (R.tied.knows.below u t _ hu _ h4)

/-! ## The slot of a sole proposer -/

section
variable {binds : Run V (Place onPayload) → V → Nat → Look V (Place onPayload) → Set (Place onPayload)} {vetoes holds : Run V (Place onPayload) → V → Nat → Set (Place onPayload)}
  (R : RunsOf (On slot rank f K r W binds vetoes holds) locked slot rank r W f justified K honest)
  {s : Nat} {p w : V} {Q : Proposal V (Place onPayload)} (hs : r.Good (Ct slot rank f K r W) s) (hl : r.OnlyLeader s p Q) (hW : Passed r W s) (hlone : W.lone w (4 * s + 5)) (hws : w ∈ r.up s 5) (he : w ∉ r.early (s + 1))
  {Z : Place onPayload} (hZ : Wins (ncards V) s (r.look p s 4 (4 * s + 4)) Z)
  (h0 : (lim f K p (4 * s + 4)).root ≤ Z) (h0' : (lim f K w (4 * s + 5)).root ≤ Z)
  (A : Ahead (lim f K) (domain r) r s p w Z)
include R hs hl hW hlone hws he hZ h0 h0' A

/-- **A sole proposer and a voter find the same head**, if a place `Z` wins at the proposer that extends their roots, and they see alike where heads may stop after it. No lock of the proposer is beyond `Z`, and none of the
voter is beyond the head of the proposer. -/
theorem sole_head (low : ∀ X ∈ binds r p s (r.look p s 4 (4 * s + 4)), X ≤ Z) : r.received (s + 1) w = {Q} ∧ Q.block ∈ (lim f K w (4 * s + 5)).stop ∧ Q.block ∈ (Ct slot rank f K r W).enters w s ∧ Z ≤ Q.parent ∧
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
  have hup := hp
  set S := r.look p s 4 (4 * s + 4) with hS
  obtain ⟨X, hX, h1, h2⟩ := hH
  have e1 : forHead (lim f K) (domain r) p s S.time = lim f K p (4 * s + 4) := forHead_propose
  have hR : (lim f K p (4 * s + 4)).root ≤ X := by have := hX.2 (Or.inl rfl); rwa [e1] at this
  have hXM : X ≤ Z := hX.1.elim (fun e => by rw [e, e1]; exact h0) (low X)
  obtain ⟨U₀, hU₀, hZU⟩ := A.leads
  obtain ⟨-, hMwalk⟩ := passes_all look_sub ht R.placed.later (look_fits R) (below_finite R) hXM hZ (fun D h3 h4 => by rw [e1]; exact ⟨hR.trans h3.le, U₀, hU₀, h4.trans hZU⟩) h1 h2
  have hMH : Z ≤ H := walk_le hMwalk
  have hHQ : H ≤ Q.block := hbd.ge.trans hlt.le
  have hrec : r.received (s + 1) w = {Q} := (honly w hws).antisymm (Set.singleton_subset_iff.2
    (hs.proposal (p, Q) (hlead ▸ rfl) w hws he (h0'.trans (hMH.trans hHQ))))
  have hQ : Q ∈ r.received (s + 1) w := hrec ▸ rfl
  have al := leader_view_of h hs hp hD hws he hrec (Set.ext fun Q' => ⟨fun h => (Set.singleton_eq_singleton_iff.1 h.1).symm, fun h => ⟨congrArg _ (show Q' = Q from h).symm, hlone⟩⟩)
  have hT : ∀ {D}, Z ≤ D → (lim f K p (4 * s + 4)).root ≤ D ∧ (lim f K w (4 * s + 5)).root ≤ D := fun h3 => ⟨h0.trans h3, h0'.trans h3⟩
  have voted : ∀ {D}, (∃ x Y, (x, Y) ∈ S.resolved ∧ D ≤ Y ∧ x ∉ votedTwice S.all) → D ∈ r.has p (4 * s + 4) := fun ⟨x, Y, hY, hDY, hx⟩ => Walk.sees h hk (Or.inl rfl) hY hDY
  have hZp := voted (hZ.supporter hc)
  -- the proposer builds on a stop, and has it
  have hHc : H ∈ (lim f K p (4 * s + 4)).cross := by
    rcases hMwalk.cases_tail with e | ⟨Y, -, h3⟩
    · rw [e]; exact ⟨h0, U₀, hU₀, hZU⟩
    · have := h3.1.2.1; rwa [e1] at this
  have hHp : H ∈ r.has p (4 * s + 4) := cross_has R hHc
  have hHs : H ∈ (lim f K p (4 * s + 4)).stop := by
    by_contra hn
    obtain ⟨h3, U, hU, hHU⟩ := hHc
    obtain ⟨D, hcov, hDU⟩ := cover ((cross_finite R p (4 * s + 4)).subset fun D (h : H < D ∧ D ≤ U) => ⟨h3.trans h.1.le, U, hU, h.2⟩) (hHU.lt_of_ne fun e => hn (e ▸ hU))
    exact (h2 ▸ (show D ∈ (Go slot rank f K r W p s S).children H from ⟨hcov, by change D ∈ (forHead (lim f K) (domain r) p s S.time).cross; rw [e1]; exact ⟨h3.trans hcov.1.le, U, hU, hDU⟩, fun h => by change H ∈ (forHead (lim f K) (domain r) p s S.time).stop at h; rw [e1] at h; exact absurd h hn⟩) : D ∈ (∅ : Set _))
  have near : ∀ {D}, D ≤ Q.block → D ∈ domain r w s := fun h3 => hd.proposed w s Q hQ _ h3
  have hasw : ∀ {D}, D ≤ Q.block → D ∈ r.has w (4 * s + 5) := fun h3 => hk.below w _ _ (h.onParent (s + 1) w Q hQ).2 _ h3
  have hHw : H ∈ (lim f K w (4 * s + 5)).stop := A.alike H hMH hHs (hasw hHQ)
  have hQw : Q.block ∈ (lim f K w (4 * s + 5)).stop := A.after' H hMH hHw _ (hasw le_rfl) hHQ
  have hQs : Q.block ∈ ((lim f K w (4 * s + 5)).inside (domain r w s)).stop := ⟨hQw, fun _ => near le_rfl⟩
  refine ⟨hrec, hQw, ?_, hMH.trans hbd.ge, fun L hL H' ⟨X', hX', h1', h2'⟩ => ?_⟩
  · change Q.block ∈ (forHead (lim f K) (domain r) w s (4 * s + 5)).cross
    rw [forHead_vote]
    exact ⟨(hT (hMH.trans hHQ)).2, _, hQs, le_rfl⟩
  have e2 : forHead (lim f K) (domain r) w s (r.view (Bt slot rank f K r W) w s).time = (lim f K w (4 * s + 5)).inside (domain r w s) := forHead_vote
  have hR' : (lim f K w (4 * s + 5)).root ≤ X' := by have := hX'.2 (Or.inl rfl); rwa [e2] at this
  have hXH' : X' ≤ H := hX'.1.elim (fun e => by rw [e, e2]; exact h0'.trans hMH) fun h => (hL X' h).trans hbd.le
  have alM : Alike {D | Z ≤ D} S (r.view (Bt slot rank f K r W) w s) := ⟨al.1, fun x hx X => ⟨(al.2 x hx X).1, fun h3 => (al.2 x hx X).2 (hT h3)⟩⟩
  have back : ∀ {D}, Z ≤ D → D ∈ r.has p (4 * s + 4) → D ∈ (lim f K w (4 * s + 5)).stop → D ∈ (lim f K p (4 * s + 4)).stop := fun h3 h4 h5 => A.alike' _ h3 h5 h4
  have hasp : ∀ {D}, D ≤ H → D ∈ r.has p (4 * s + 4) := fun h3 => hk.below p _ _ hHp _ h3
  -- from there on the voter takes the steps of the proposer
  have go := along (slot := slot) (rank := rank) (came := ready r W) (came' := ready r W) (v := p) (v' := w) (S := S) (S' := r.view (Bt slot rank f K r W) w s) (s := s) (C := Z) (H := H)
    (cross := (forHead (lim f K) (domain r) p s S.time).cross) (stop := (forHead (lim f K) (domain r) p s S.time).stop)
    (cross' := (forHead (lim f K) (domain r) w s (r.view (Bt slot rank f K r W) w s).time).cross) (stop' := (forHead (lim f K) (domain r) w s (r.view (Bt slot rank f K r W) w s).time).stop)
    (below_finite R) alM (fun D h3 h4 => ?_) (fun D h3 _ h4 => ?_) (fun Y D hMY hYH hYD hD hcD => ?_) (fun Y D hMY hYD hDH hp hside => ?_) hMwalk h2
  · refine Eq.trans ?_ hbd.symm
    rcases ht _ _ H hXH' hMH with h3 | h3
    · obtain ⟨-, hMwalk'⟩ := passes_all view_sub ht R.placed.later (view_fits R) (below_finite R) h3 (hZ.alike alM fun _ h => h) (fun D h3 h4 => by rw [e2]; exact ⟨hR'.trans h3.le, _, hQs, h4.trans (hMH.trans hHQ)⟩) h1' h2'
      exact ends_unique hMwalk' go.1 h2' go.2 (fun _ _ => rfl) fun _ _ _ => Iff.rfl
    · exact ends_unique h1' (on_walk ht go.1 h3 hXH') h2' go.2 (fun _ _ => rfl) fun _ _ _ => Iff.rfl
  · rw [e1, e2]
    exact ⟨fun h5 => ⟨A.alike D h3 h5 (hasw (h4.trans hHQ)), fun _ => near (h4.trans hHQ)⟩, fun h5 => back h3 (hasp h4) h5.1⟩
  · rw [e2]; exact ⟨(hT h3.le).2, _, hQs, h4.trans hHQ⟩
  · -- what the voter may cross, and what counts if it comes with the proposal, the proposer may cross
    rw [e2] at hD; rw [e1] at hcD ⊢
    obtain ⟨-, U, hU, hDU⟩ := hD
    have hZD := hMY.trans hYD.1.le
    have hro := (hT hZD).1
    by_cases hUp : U ∈ r.has p (4 * s + 4)
    · exact ⟨hro, U, back (hZD.trans hDU) hUp hU.1, hDU⟩
    -- of a stop that the voter got too, the proposer has what is not beyond the proposal
    have way : ∀ {E}, D ≤ E → (E ∈ r.has w (4 * s + 3) ∨ ∃ Q ∈ r.received (s + 1) w, E ≤ Q.block) → D ∈ r.has p (4 * s + 4) ∨ D ≤ Q.block := fun hE h5 => h5.imp
      (fun h5 => hk.below p _ _ ((hs.relay 3 (by omega) (by omega) w (h.before s 3 5 (by omega) hws) p hp (by omega)).2 _ h5 (hro.trans hE)) _ hE) fun ⟨Q', hQ', h5⟩ => by
        obtain rfl : Q' = Q := honly w hws hQ'
        exact hE.trans h5
    have hUd : U ∈ domain r w s := hU.2 ⟨H, hHw, near hHQ⟩
    have low' : D ≤ Q.block → Y < H → D ∈ (lim f K p (4 * s + 4)).cross := fun h6 h7 => by
      refine ⟨hro, H, hHs, ?_⟩
      rcases ht _ _ _ h6 hHQ with h8 | h8
      · exact h8
      · exact h8.lt_or_eq.elim (fun h8 => absurd h8 (hYD.2 h7)) fun h8 => h8.ge
    by_cases hZs : Z ∈ (lim f K p (4 * s + 4)).stop
    · -- if a head may stop from `Z` on, the proposer needs only to have `D`
      have hYs := A.after _ le_rfl hZs _ (hasp hYH) hMY
      have next : ∀ {E}, Y ⋖ E → E ∈ r.has p (4 * s + 4) → E ∈ (lim f K p (4 * s + 4)).cross := fun hE h6 => ⟨(hT hMY).1.trans hE.1.le, _, A.after _ hMY hYs _ h6 hE.1.le, le_rfl⟩
      by_cases hpD : D.payload = .open
      · exact next hYD (voted (Walk.good_vote hc h hs.toOnTime hup ((open_counts hpD).1 (hcD hYs))))
      have e := from_open hYD hpD
      have hmis : (⟨D.block, .missed⟩ : Place onPayload) ∈ r.has p (4 * s + 4) := R.placed.missed p _ _ (e ▸ hasp hYH)
      by_cases hpm : D.payload = .missed
      · exact next hYD ((Place.ext rfl hpm.symm : (⟨D.block, .missed⟩ : Place onPayload) = D) ▸ hmis)
      have h5 : D ∈ r.has p (4 * s + 4) ∨ D ≤ Q.block := by
        rcases hUd with ⟨-, h5⟩ | ⟨h5, -, h6⟩
        · exact way hDU h5
        · refine way (le_open hDU ((block_le hDU).lt_of_ne fun h7 => ?_)) h6
          exact (same_block hDU h7).elim hpD fun h8 => hpm (h8 ▸ h5)
      rcases h5 with h5 | h5
      · exact next hYD h5
      rcases hYH.eq_or_lt with h7 | h7
      · -- the proposer does not stop before the payload is settled
        have h8 : (⟨D.block, .missed⟩ : Place onPayload) ∈ (Go slot rank f K r W p s S).children H :=
          ⟨by rw [← h7, e]; exact open_cover (by decide), by change _ ∈ (forHead (lim f K) (domain r) p s S.time).cross; rw [e1]; exact next (by rw [e]; exact open_cover (by decide)) hmis, fun _ => (side_counts (by simp)).2 ((side_counts hpD).1 (hcD hYs))⟩
        exact (h2 ▸ h8 : _ ∈ (∅ : Set (Place onPayload))).elim
      · exact low' h5 h7
    obtain ⟨-, direct, among⟩ := A.early hZs
    have cov := direct Q hQ
    have low : D ≤ Q.block → D ∈ (lim f K p (4 * s + 4)).cross := fun h6 => by
      rcases hYH.eq_or_lt with rfl | h7
      · have e : D = Q.block := h6.lt_or_eq.elim (fun h8 => absurd h8 ((hbd ▸ cov).2 hYD.1)) id
        have hDp := voted (Walk.good_vote hc h hs.toOnTime hup ((open_counts (e ▸ (R.placed.proposal _ _ Q hQ).2)).1 (hcD hHs)))
        exact ⟨hro, D, A.after _ hMY hHs _ hDp hYD.1.le, le_rfl⟩
      · exact low' h6 h7
    rcases among U hUd with h5 | ⟨Q', hQ', h5⟩
    · exact absurd ((hs.relay 3 (by omega) (by omega) w (h.before s 3 5 (by omega) hws) p hp (by omega)).2 U h5 (hro.trans hDU)) hUp
    obtain rfl : Q' = Q := honly w hws hQ'
    rcases h5 with h5 | h5 | h5
    · exact low (hDU.trans h5)
    · exact (ht _ _ _ hDU h5).elim low fun h6 => h6.lt_or_eq.elim (fun h6 => absurd h6 (hYD.2 (hYH.trans_lt (hbd ▸ cov.1)))) fun h6 => low h6.ge
    · exact absurd (h5 p _ (by rw [hbd]; exact hHp)) hUp
  · -- both settle the payload in the same way
    have e := from_open hYD hp
    have hYpaid : Y ≤ ⟨D.block, .paid⟩ := by rw [e]; exact open_le.2 le_rfl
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
    exact hside.trans same.symm

/-- **The voter votes for the proposal**, also if it holds a lock on the proposal itself. -/
theorem sole_vote (low : ∀ X ∈ binds r p s (r.look p s 4 (4 * s + 4)), X ≤ Z) (cov : Q.parent ⋖ Q.block) {L : Set (Place onPayload)} (hL : ∀ X ∈ L, X ≤ Q.block) {H X : Place onPayload}
    (hH : H ∈ (Ct slot rank f K r W).heads w s L (r.view (Bt slot rank f K r W) w s)) (hX : (Bt slot rank f K r W).picks (s + 1) w (r.open (On slot rank f K r W binds vetoes holds) w s) H X) : X = Q.block := by
  obtain ⟨hrec, hstop, hent, hZQ, same⟩ := sole_head R hs hl hW hlone hws he hZ h0 h0' A low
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
  obtain rfl : H = Q.block := ends (below_finite R) (by rw [e2]; exact ⟨hstop, fun _ => (dom_ok R).proposed w s Q hQ _ le_rfl⟩) hwalk
  rcases hX with ⟨Q', hQ', h, -⟩ | ⟨-, Y', hY', hw, -⟩
  · rw [only Q' hQ'] at h
    exact absurd h cov.1.ne
  · obtain rfl : Y' = Q.block := hY'.1
    exact ends (fun D hD => (R.tied.knows.finite w _).subset fun Y hY => R.tied.knows.below w _ D (cross_has R hD.1) Y hY) (Set.mem_univ _) hw
end

end Consensus.Layers.TodayEpbs
end
