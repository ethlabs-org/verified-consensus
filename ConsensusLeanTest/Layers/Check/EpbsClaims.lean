module
public import ConsensusLeanTest.Layers.Check.ChainFacts
public import ConsensusLeanTest.Layers.Check.EpbsWalk
public import ConsensusLeanTest.Layers.Check.Fast
public import ConsensusLeanTest.Layers.Check.Framed
public import ConsensusLeanTest.Layers.Check.GiveUp
public import ConsensusLeanTest.Layers.Check.Rest
public import ConsensusLeanTest.Layers.Combined.TodayLocksGlue

public section

/-! # The claims of today's ePBS hold

Not part of the design and not measured. The claims follow from facts about votes and results
(`Check/ChainFacts`). Only what concerns the walk is new. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbs
open Chain Epbs Finality Framed Run Relation

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {k c : Nat} {committee : Nat → Set V} {slot rank : B → Nat}
  {r : Run V (Place onPayload)} {W : Mail V B} {f : Record V (Place onPayload)} {justified : Place onPayload → Option (Nat × Place onPayload)}
  {K : V → Nat → Known (Place onPayload)} {honest : Set V}

/-- The limits of the nodes. -/
abbrev lim (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload)) (v : V) (t : Nat) : Limits (Place onPayload) := (K v t).limits f
/-- The level. -/
noncomputable abbrev lev (slot rank : B → Nat) (k c : Nat) (committee : Nat → Set V) (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload)) (r : Run V (Place onPayload))
    (W : Mail V B) : Parts V (Place onPayload) := protocol slot rank k c committee (lim f K) r W
/-- The guide of a node that uses votes `S` of slot `s`. -/
noncomputable abbrev Go (slot rank : B → Nat) (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload)) (r : Run V (Place onPayload))
    (W : Mail V B) (v : V) (s : Nat) (S : Look V (Place onPayload)) : Guide (Place onPayload) :=
  let L := forHead (lim f K) (domain r) v s S.time
  guide slot rank (ready r W) v L.cross L.stop s S

noncomputable abbrev ncards (V : Type) (_ : Nat) (A : Set V) : Nat := A.ncard
theorem cards (V : Type) [Finite V] : Counts (ncards V)   := Paper.numbersCount V

/-! ## Locks and the ballot -/

omit [Finite V] in
theorem binds_held {v s S X} (h : X ∈ (lev slot rank k c committee f K r W).binds r v s S) : ∃ Y ∈ (lev slot rank k c committee f K r W).holds r v s, X ≤ Y := by
  obtain ⟨_, ⟨L, hL, rfl⟩, rfl⟩ := h
  exact ⟨_, ⟨L, hL, rfl⟩, highestUpTo_le _ _⟩
theorem locks_ok : let Λ : Locks V (Place onPayload) := Today.locks (ncards V) committee k c
    Λ.writes.Sound k ∧ (Λ.within (lim f K)).Lowers ∧ Λ.writes.Covers k k :=
  have h := Today.locks_laws (V := V) (B := Place onPayload) chainWorks FastLocks.fastWorks FastLocks.addsUpWithin Paper.slowLocks_ok Paper.slowFair GiveUp.givingUpLowers GiveUp.givingUpKeeps (ncards V) committee k c (cards V)
  ⟨h.1, ⟨fun v s S L => ⟨highestUpTo_le _ _, (h.2.1.1 v s S L).2⟩, fun v s L => ⟨highestUpTo_le _ _, (h.2.1.2 v s L).2⟩⟩, h.2.2.1⟩

omit [Finite V] in
/-- A vote does not go below the head. -/
theorem picks_up {s v S H X} (hQ : ∀ Q ∈ S, Q.parent < Q.block) : (lev slot rank k c committee f K r W).ballot.picks s v S H X → H ≤ X := by
  rintro (⟨Q, hS, rfl, rfl⟩ | ⟨-, Y, hY, hw, -⟩)
  · exact (hQ Q hS).le
  · obtain rfl : Y = H := hY.1
    exact walk_le hw
omit [Finite V] in
/-- Votes are taken from received proposals. -/
theorem takes_among {s v S Q} (h : Q ∈ (lev slot rank k c committee f K r W).ballot.takes s v S) : Q ∈ S := by
  rw [h.1]; rfl

section
variable (R : Runs k c committee slot rank r W f justified K honest)
include R

theorem lawful : Lawful (lim f K) (lev slot rank k c committee f K r W) r :=
  fromFinality V (Place onPayload) f justified K _ r honest R.finality R.tied R.enough R.chain.stores fun _ _ ⟨_, hL, _⟩ => hL.elim
theorem counted : r.Counted (lev slot rank k c committee f K r W) := countingWorks V _ _ r (cards V) R.chain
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
theorem look_fits {v s d t} : ∀ x X, (x, X) ∈ (r.look v s d t).all → X.Fits slot s := R.placed.fits v s d
omit [Finite V] in
theorem view_fits {v s} : ∀ x X, (x, X) ∈ (r.view (lev slot rank k c committee f K r W).ballot v s).all → X.Fits slot s := by
  rintro x X (h | ⟨⟨Q, y⟩, ⟨h1, h2, -⟩, rfl⟩)
  · exact R.placed.fits v s 3 x X h
  · exact R.placed.listed s v Q (takes_among h1) x X h2

/-- A block that no lock is against is on one chain with every root until the count. -/
theorem root_chain {s C} (hu : r.Uncontested (lev slot rank k c committee f K r W) (s + 1) C) (v) {t} (ht : t ≤ 4 * s + 6) : OneChain C (lim f K v t).root := by
  refine one_down (X := C) R.chain.tree ?_ le_rfl (R.chain.climbs v _ (4 * (s + 1) + 2) (by omega))
  rcases (lawful R).root v (s + 1) with h0 | ⟨u, t, h1, X, hX, h2⟩
  · exact Or.inr (h0.le.trans bot_le)
  · exact one_down R.chain.tree (hu u t h1 X hX) le_rfl h2

/-- **A head extends each place that has a majority**, if no lock is against the place and it fits the limits. -/
theorem takes {v s} {S : Look V (Place onPayload)} {C H : Place onPayload} (tB : Chain.Tree B) (hsub : S.resolved ⊆ S.all) (hfit : ∀ x X, (x, X) ∈ S.all → X.Fits slot s) (hH : r.Head (lev slot rank k c committee f K r W) v s S H)
    (hu : r.Uncontested (lev slot rank k c committee f K r W) (s + 1) C) (hm : Majority (ncards V) s S.resolved S.all C)
    (hin : (forHead (lim f K) (domain r) v s S.time).Fits C) : C ≤ H := by
  obtain ⟨X, hX, hwalk, hend⟩ := hH
  have hRX : (forHead (lim f K) (domain r) v s S.time).root ≤ X := hX.2 (Or.inl rfl)
  rcases hin with hin | hin
  swap; · exact (hin.trans hRX).trans (walk_le hwalk)
  have one : OneChain C X := by
    rcases hX.1 with rfl | hX
    · exact Or.inr hin.1
    · obtain ⟨Y, hY, hXY⟩ := binds_held hX
      exact one_down R.chain.tree (hu v s (Nat.lt_succ_self s) Y hY) le_rfl hXY
  refine one.elim (·.trans (walk_le hwalk)) fun hXC => ?_
  exact walk_le (passes_all hsub tB R.placed.later hfit (below_finite R) hXC hm (fun D h1 h2 => cross_between hin (hRX.trans h1.le) h2) hwalk hend).2
end

omit [Finite V] [OrderBot B] in
/-- Blocks form a tree if places do. -/
theorem tree_of (h : Chain.Tree (Place onPayload)) : Chain.Tree B := fun a b c h1 h2 =>
  (h ⟨a, .open⟩ ⟨b, .open⟩ ⟨c, .open⟩ (open_le.2 h1) (open_le.2 h2)).imp block_le block_le

section
variable (R : Runs k c committee slot rank r W f justified K honest)
include R

/-- The same for a voter that had the locked blocks in time. -/
theorem voter_takes {w s} {C H : Place onPayload} (hready : r.Ready (lev slot rank k c committee f K r W) w s) (hu : r.Uncontested (lev slot rank k c committee f K r W) (s + 1) C)
    (hH : r.Head (lev slot rank k c committee f K r W) w s (r.view (lev slot rank k c committee f K r W).ballot w s) H)
    (hm : (lim f K w (4 * s + 5)).root ≤ C → Majority (ncards V) s (r.view (lev slot rank k c committee f K r W).ballot w s).resolved (r.view (lev slot rank k c committee f K r W).ballot w s).all C ∧ ∃ X ∈ r.has w (4 * s + 3), C ≤ X) : C ≤ H := by
  have hr : (lim f K w (4 * s + 5)).root ≤ H := by
    obtain ⟨X, hX, hwalk, -⟩ := hH
    exact (forHead_root (Φ := lim f K) (dom := domain r) (v := w) (s := s) (t := 4 * s + 5)).symm.le.trans ((hX.2 (Or.inl rfl)).trans (walk_le hwalk))
  rcases root_chain R hu w (t := 4 * s + 5) (by omega) with hle | hle
  · exact hle.trans hr
  obtain ⟨own, X, hX, hCX⟩ := hm hle
  have hk := R.tied.knows
  have hd := dom_ok R
  refine takes R (S := r.view (lev slot rank k c committee f K r W).ballot w s) (tree_of R.chain.tree) view_sub (view_fits R) hH hu own ?_
  change (forHead (lim f K) (domain r) w s (4 * s + 5)).Fits C
  rw [forHead_vote]
  exact (lawful R).stays w (s + 1) (4 * s + 5) (by omega) _ le_rfl C (Or.inl (hk.below w _ X (R.chain.stores w _ _ (by omega) hX) C hCX)) hu _ (hd.below w s)
    (hd.below w s X (hd.frozen w s hX) C hCX) fun u t ht' Y hY hYR => let ⟨Z, hZ, hYZ⟩ := hready u t (by omega) Y hY hYR; hd.below w s Z (hd.frozen w s hZ) Y hYZ

omit [Finite V] in
/-- A voter's vote extends its head. -/
theorem vote_up {s w} (hw : w ∈ r.voters (s + 1)) : ∃ H, r.Head (lev slot rank k c committee f K r W) w s (r.view (lev slot rank k c committee f K r W).ballot w s) H ∧ H ≤ r.vote (s + 1) w :=
  have ⟨H, hH, hp, _⟩ := R.chain.votes s w hw
  ⟨H, hH, picks_up (fun Q hQ => (R.chain.onParent _ _ Q hQ.1).1) hp⟩

theorem found_maj {v s C} (h : ∃ X, r.result v s = some X ∧ C ≤ X) : v ∈ r.awake s ∧ Majority (ncards V) s (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C := by
  obtain ⟨R', hR, hC⟩ := h
  have hv := awake_of R.chain hR
  obtain ⟨D, hCD, -, hm⟩ := (R.chain.results s v hv C).2 ⟨R', hR, hC⟩
  exact ⟨hv, majority_mono (cards V) hCD hm⟩

/-- What one node finds in a good slot, and what another does, have a voter in common. -/
theorem met {s C D} (g : r.Good (lev slot rank k c committee f K r W).toCount s) (hC : r.Found s C) (hD : r.Found s D) : OneChain C D := by
  obtain ⟨v, hC⟩ := hC
  obtain ⟨w, hD⟩ := hD
  obtain ⟨hv, hC⟩ := found_maj R hC
  obtain ⟨hw, hD⟩ := found_maj R hD
  have h := R.chain
  have hc := cards V
  have pass : ∀ {v w}, v ∈ r.awake s → w ∈ r.awake s → ∀ {x X}, (x, X) ∈ r.seen v s 2 → (x, X) ∈ r.seen w s 6 ∨ x ∈ votedTwice (r.seen w s 6) := fun {v w} hv hw {x X} hx =>
    have up := h.keeps s 6 le_rfl w hw 3 (by omega)
    ((g.relay 2 le_rfl (by omega) v (h.before s 2 6 (by omega) hv) w (h.before s 3 6 (by omega) hw) (by omega)).1 x X hx).imp (@up _) (@twice_mono V _ _ _ up x)
  have sub : ∀ {v w C}, v ∈ r.awake s → w ∈ r.awake s → support (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C ⊆ heard (r.seen w s 6) := fun hv hw x ⟨⟨X, hX, _⟩, _⟩ =>
    (pass hv hw hX.1).elim (fun h => ⟨X, h⟩) fun ⟨Y, _, hY, _⟩ => ⟨Y, hY⟩
  obtain ⟨x, ⟨⟨X, hX, hCX⟩, -⟩, ⟨Y, hY, hDY⟩, one⟩ : (support (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C ∩ support (r.look w s 2 (4 * s + 6)).resolved (r.seen w s 6) D).Nonempty := by
    by_contra hn
    have a1 := hc.union s (support (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C) (support (r.look w s 2 (4 * s + 6)).resolved (r.seen w s 6) D)
    have a2 := hc.mono s _ _ (Set.union_subset (sub (C := C) hv hv) (sub (C := D) hw hv))
    have a3 := hc.mono s _ _ (Set.union_subset (sub (C := C) hv hw) (sub (C := D) hw hw))
    rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at a1
    unfold Majority at hC hD
    omega
  have hYw := h.keeps s 6 le_rfl w hw 2 (by omega) hY.1
  have e : X = Y := (pass hv hw hX.1).elim (fun h => one X Y h hYw) fun h => absurd one (fun one => once_iff.2 one h)
  exact h.tree _ _ Y (e ▸ hCX) hDY

/-! ## The head of a proposer and of a voter -/

omit R in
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

/-- **A sole proposer and a voter find the same head**, for any locks that everybody follows. -/
theorem leader_walk {s p Q} (hs : r.Good (lev slot rank k c committee f K r W).toCount s) (hL : r.LocksFollowed (lev slot rank k c committee f K r W) s) (hl : r.OnlyLeader s p Q) (hW : Passed r W s)
    {w} (hlone : W.lone w (4 * s + 5)) (hws : w ∈ r.up s 5) (he : w ∉ r.early (s + 1)) : r.received (s + 1) w = {Q} ∧ Q.block ∈ (lev slot rank k c committee f K r W).enters w s ∧
      ∀ H, r.Head (lev slot rank k c committee f K r W) w s (r.view (lev slot rank k c committee f K r W).ballot w s) H → H = Q.parent := by
  obtain ⟨hlead, honly⟩ := hl
  obtain ⟨hp, hlt, hD, H, hH, hbd⟩ := R.chain.proposes s p Q (hlead ▸ rfl)
  rw [hD] at hH
  replace hbd : Q.parent = H := hbd
  have h := R.chain
  have hc := cards V
  have ht := h.tree
  have tB := tree_of ht
  have cn := counted R
  have law := lawful R
  have hk := R.tied.knows
  have hd := dom_ok R
  have fol : ∀ v t, t ≤ 4 * s + 6 → (r.outcome (lev slot rank k c committee f K r W)).AllVoteFor s (lim f K v t).root := fun v t ht x hx => by
    refine (h.climbs v t (4 * (s + 1) + 2) (by omega)).trans ?_
    rcases law.root v (s + 1) with h0 | ⟨u, t', h1, X, hX, h2⟩
    · exact h0.le.trans bot_le
    · exact h2.trans (hL u t' (by omega) X hX x hx)
  set S := r.look p s 4 (4 * s + 4) with hS
  have maj : ∀ {X}, (r.outcome (lev slot rank k c committee f K r W)).AllVoteFor s X → Majority (ncards V) s S.resolved S.all X := fun hX =>
    cn.all s _ hs.toOnTime hX p (h.before s 2 4 (by omega) hp) (4 * s + 4) (by omega) (fol p _ (by omega)) p 4 _ _ (resolved_mono h hp (by omega) (by omega) le_rfl) (backed_of le_rfl)
  obtain ⟨x₀, hx₀⟩ := cn.someone s hs.toOnTime
  have clear : ∀ {X}, (r.outcome (lev slot rank k c committee f K r W)).AllVoteFor s X → r.Uncontested (lev slot rank k c committee f K r W) (s + 1) X := fun hX u t ht' Y hY =>
    ht _ _ _ (hX x₀ hx₀) (hL u t (by omega) Y hY x₀ hx₀)
  have low : ∀ {v S X}, X ∈ (lev slot rank k c committee f K r W).binds r v s S → (r.outcome (lev slot rank k c committee f K r W)).AllVoteFor s X := fun hX x hx =>
    have ⟨Y, hY, h1⟩ := binds_held hX
    h1.trans (hL _ s le_rfl Y hY x hx)
  -- the voter's root is not against the proposal
  have hroot : (lim f K w (4 * s + 5)).root ≤ Q.parent := by
    have hC := fol w (4 * s + 5) (by omega)
    refine (takes R tB look_sub (look_fits R) hH (clear hC) (maj hC) ?_).trans hbd.ge
    change (forHead (lim f K) (domain r) p s (4 * s + 4)).Fits _
    rw [forHead_propose]
    obtain ⟨x, Y, hY, hCY⟩ := voter hc (maj hC)
    have there : (lim f K w (4 * s + 5)).root ∈ r.has p (4 * s + 4) := Walk.sees h hk (Or.inl rfl) hY hCY
    exact inside_univ (L := lim f K p (4 * s + 4)) ▸ law.stays p (s + 1) _ (by omega) _ le_rfl _ (Or.inl there) (clear hC) _ (fun _ _ _ _ => trivial) trivial fun _ _ _ _ _ _ => trivial
  have hrec : r.received (s + 1) w = {Q} := (honly w hws).antisymm (Set.singleton_subset_iff.2
    (hs.proposal (p, Q) (hlead ▸ rfl) w hws he (hroot.trans hlt.le)))
  have hQ : Q ∈ r.received (s + 1) w := hrec ▸ rfl
  have al := leader_view_of h hs hp hD hws he hrec (Set.ext fun Q' => ⟨fun h => (Set.singleton_eq_singleton_iff.1 h.1).symm, fun h => ⟨congrArg _ (show Q' = Q from h).symm, hlone⟩⟩)
  have hHQ : H ≤ Q.block := hbd.ge.trans hlt.le
  obtain ⟨X, hX, h1, h2⟩ := hH
  have e1 : forHead (lim f K) (domain r) p s S.time = lim f K p (4 * s + 4) := forHead_propose
  -- the highest place with a majority
  have finMaj : {C | Majority (ncards V) s S.resolved S.all C}.Finite := (hk.finite p S.time).subset fun C hC =>
    have ⟨_, _, hY, hCY⟩ := voter hc hC
    Walk.sees h hk (Or.inl rfl) hY hCY
  obtain ⟨M, hM, top⟩ := greatest finMaj ⟨_, maj (fol p (4 * s + 4) (by omega))⟩ fun C hC D hD => share look_sub hc ht hC hD
  obtain ⟨x, Y, hY, hMY, hx⟩ := supporter hc hM
  have h0 : (lim f K p (4 * s + 4)).root ≤ M := top (maj (fol p _ (by omega)))
  have h0' : (lim f K w (4 * s + 5)).root ≤ M := top (maj (fol w _ (by omega)))
  have hXM : X ≤ M := hX.1.elim (fun e => by rw [e, e1]; exact h0) fun h => top (maj (low h))
  have hT : ∀ {D}, M ≤ D → (lim f K p (4 * s + 4)).root ≤ D ∧ (lim f K w (4 * s + 5)).root ≤ D := fun h3 => ⟨h0.trans h3, h0'.trans h3⟩
  have free : ∀ v, ∀ d ≤ 1, ∀ D ∈ r.has v (4 * (s + 1) + d), M ≤ D → D ∈ (lim f K v (4 * (s + 1) + d)).stop := fun v d hd D hD hMD =>
    law.free v (s + 1) _ (by omega) D hD fun u t ht X hX => (top (maj (hL u t (by omega) X hX))).trans hMD
  have seen : ∀ {D}, M ≤ D → (∃ x Y, (x, Y) ∈ S.resolved ∧ D ≤ Y ∧ x ∉ votedTwice S.all) → D ∈ (lim f K p (4 * s + 4)).stop ∧ D ∈ (lim f K w (4 * s + 5)).stop := fun hD ⟨x, Y, hY, hDY, hx⟩ =>
    ⟨free p 0 (by omega) _ (Walk.sees h hk (Or.inl rfl) hY hDY) hD, free w 1 le_rfl _ (Walk.sees h hk (Or.inr rfl) (((al.2 x hx Y).2 (hT (hD.trans hDY))).1 hY) hDY) hD⟩
  have hR : (lim f K p (4 * s + 4)).root ≤ X := by have := hX.2 (Or.inl rfl); rwa [e1] at this
  have hMs := seen le_rfl ⟨x, Y, hY, hMY, hx⟩
  obtain ⟨-, hMwalk⟩ := passes_all look_sub tB R.placed.later (look_fits R) (below_finite R) hXM hM (fun D h3 h4 => by rw [e1]; exact ⟨hR.trans h3.le, M, hMs.1, h4⟩) h1 h2
  have hMH : M ≤ H := walk_le hMwalk
  have near : ∀ {D}, D ≤ H → D ∈ domain r w s := fun h3 => hd.proposed w s Q hQ _ (h3.trans hHQ)
  have hasw : ∀ {D}, D ≤ H → D ∈ r.has w (4 * s + 5) := fun h3 => hk.below w _ _ (h.onParent (s + 1) w Q hQ).2 _ (h3.trans hHQ)
  have hMd : M ∈ ((lim f K w (4 * s + 5)).inside (domain r w s)).stop := ⟨hMs.2, fun _ => near hMH⟩
  refine ⟨hrec, ?_, fun H' ⟨X', hX', h1', h2'⟩ => ?_⟩
  · have hq : Q.block ∈ (lim f K w (4 * s + 5)).stop := free w 1 le_rfl _ (h.onParent (s + 1) w Q hQ).2 (hMH.trans hHQ)
    change Q.block ∈ (forHead (lim f K) (domain r) w s (4 * s + 5)).cross
    rw [forHead_vote]
    exact ⟨(hT (hMH.trans hHQ)).2, _, ⟨hq, fun _ => hd.proposed w s Q hQ _ le_rfl⟩, le_rfl⟩
  have e2 : forHead (lim f K) (domain r) w s (r.view (lev slot rank k c committee f K r W).ballot w s).time = (lim f K w (4 * s + 5)).inside (domain r w s) := forHead_vote
  have hXM' : X' ≤ M := hX'.1.elim (fun e => by rw [e, e2]; exact h0') fun h => top (maj (low h))
  have hR' : (lim f K w (4 * s + 5)).root ≤ X' := by have := hX'.2 (Or.inl rfl); rwa [e2] at this
  have alM : Alike {D | M ≤ D} S (r.view (lev slot rank k c committee f K r W).ballot w s) := ⟨al.1, fun x hx X => ⟨(al.2 x hx X).1, fun h3 => (al.2 x hx X).2 (hT h3)⟩⟩
  have hM' := (alM.majority fun _ h => h).1 hM
  obtain ⟨-, hMwalk'⟩ := passes_all view_sub tB R.placed.later (view_fits R) (below_finite R) hXM' hM' (fun D h3 h4 => by rw [e2]; exact ⟨hR'.trans h3.le, M, hMd, h4⟩) h1' h2'
  have hup := hp
  -- from there on the voter takes the steps of the proposer
  have missed : ∀ {Y D}, M ≤ Y → Y ∈ (lim f K p (4 * s + 4)).stop → Y = ⟨D, .open⟩ → (⟨D, .missed⟩ : Place onPayload) ∈ (lim f K p (4 * s + 4)).cross := fun {Y D} hMY hY e =>
    have h3 : (⟨D, .missed⟩ : Place onPayload) ∈ (lim f K p (4 * s + 4)).stop := same_stop R hY (by rw [e]; exact open_le.2 le_rfl) (by rw [e]) (R.placed.missed p _ D (by rw [← e]; exact R.tied.same p _ ▸ hY.1))
    ⟨h3.2.1, _, h3, le_rfl⟩
  have go := along (slot := slot) (rank := rank) (came := ready r W) (came' := ready r W) (v := p) (v' := w) (S := S) (S' := r.view (lev slot rank k c committee f K r W).ballot w s) (s := s) (C := M) (H := H)
    (cross := (forHead (lim f K) (domain r) p s S.time).cross) (stop := (forHead (lim f K) (domain r) p s S.time).stop)
    (cross' := (forHead (lim f K) (domain r) w s (r.view (lev slot rank k c committee f K r W).ballot w s).time).cross) (stop' := (forHead (lim f K) (domain r) w s (r.view (lev slot rank k c committee f K r W).ballot w s).time).stop)
    (below_finite R) alM (by rw [e1]; exact hMs.1) (by rw [e2]; exact hMd) (fun D h3 hp hcD => ?_) (fun Y D hMY hYs hYs' hp hstep hDH => ?_) (fun Y hMY hYs hp hle => ?_) hMwalk h2
  · exact (ends_unique hMwalk' go.1 h2' go.2 (fun _ _ => rfl) fun _ _ _ => Iff.rfl).trans hbd.symm
  · rw [e1, e2]
    have hDs := seen h3.le (Walk.counted_vote look_sub hc hM ((open_counts hp).1 hcD))
    have hDd : D ∈ domain r w s → D ∈ ((lim f K w (4 * s + 5)).inside (domain r w s)).stop := fun h => ⟨hDs.2, fun _ => h⟩
    exact ⟨fun _ => ⟨(hT h3.le).1, D, hDs.1, le_rfl⟩, fun _ h4 => ⟨(hT h3.le).2, D, hDd (near h4), le_rfl⟩, fun _ => hDs.1,
      fun ⟨_, Z, ⟨_, h4⟩, h5⟩ => hDd (hd.below w s Z (h4 ⟨M, hMs.2, near hMH⟩) D h5)⟩
  · -- both settle the payload in the same way
    have hle : slot D.block ≤ s := Nat.le_of_lt_succ ((side_counts hp).1 (hstep.1.2.2 hYs))
    have e := from_open hstep.1.1 hp
    rw [e1] at hYs
    have hYs2 : Y ∈ (lim f K w (4 * s + 5)).stop := by rw [e2] at hYs'; exact hYs'.1
    have hMD : M ≤ D := hMY.trans hstep.1.1.1.le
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
      · obtain ⟨x, Z, hZ, hZ', -⟩ := Walk.counted_vote look_sub hc hM (a2 hsl).1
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
    have same : Settles slot rank (ready r W) w s (r.view (lev slot rank k c committee f K r W).ballot w s) D.block ↔ Settles slot rank (ready r W) p s S D.block := by
      have hsc : ∀ q, q ≠ .open → score (ncards V) s S (⟨D.block, q⟩ : Place onPayload) = score (ncards V) s (r.view (lev slot rank k c committee f K r W).ballot w s) ⟨D.block, q⟩ := fun q _ =>
        alM.score fun Z hZ => hMY.trans ((show Y ≤ ⟨D.block, q⟩ by rw [e]; exact open_le.2 le_rfl).trans hZ)
      by_cases hsl : slot D.block = s
      · have e3 : Settles slot rank (ready r W) p s S D.block ↔ (⟨D.block, .paid⟩ : Place onPayload) ∈ r.has p (4 * s + 4) ∧ Says False (W p s 4) (W p s 4) D.block := by
          refine (show _ ↔ ready r W p s S.time D.block from ⟨fun h => h.1 hsl, fun h => ⟨fun _ => h, fun h1 => absurd hsl h1⟩⟩).trans ?_
          unfold ready
          rw [ite_eq_right (show S.time ≠ 4 * s + 5 from Nat.ne_of_lt (Nat.lt_succ_self _))]
        have e4 : Settles slot rank (ready r W) w s (r.view (lev slot rank k c committee f K r W).ballot w s) D.block ↔ (bound r W w s D.block ∨ (⟨D.block, .paid⟩ : Place onPayload) ∈ r.has w (4 * s + 3)) ∧ Says (bound r W w s D.block) (W w s 3) (W w s 5) D.block := by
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

/-- **Voters get the proposal of a sole honest proposer, and vote for it.** -/
theorem exact_got {s p Q} (hs : r.Good (lev slot rank k c committee f K r W).toCount s) (hL : r.LocksFollowed (lev slot rank k c committee f K r W) s) (hl : r.OnlyLeader s p Q ∧ Passed r W s ∧ ∀ v ∈ r.voters (s + 1), W.lone v (4 * s + 5)) :
    ∀ w ∈ r.voters (s + 1), Q ∈ r.received (s + 1) w ∧ r.vote (s + 1) w = Q.block := by
  intro w hw
  have hws := R.chain.joined s hw
  obtain ⟨H, hH, hpk, hea⟩ := R.chain.votes s w hw
  by_cases he : w ∈ r.early (s + 1)
  · obtain ⟨Q', hQ', hv⟩ := hea he
    have := hl.1.2 w hws hQ'
    exact ⟨this ▸ hQ', hv.trans (congrArg _ this)⟩
  obtain ⟨hrec, hent, hsame⟩ := leader_walk R hs hL hl.1 hl.2.1 (hl.2.2 w hw) hws he
  rcases hpk with ⟨Q', hQ', -, hv⟩ | ⟨hno, -⟩
  · exact ⟨hrec ▸ rfl, by rw [hv, hl.1.2 w hws hQ'.1]⟩
  · exact absurd (hsame H hH).symm (hno Q ⟨hrec ▸ rfl, hent⟩)

theorem exact_vote {s p Q} (hs : r.Good (lev slot rank k c committee f K r W).toCount s) (hL : r.LocksFollowed (lev slot rank k c committee f K r W) s) (hl : r.OnlyLeader s p Q ∧ Passed r W s ∧ ∀ v ∈ r.voters (s + 1), W.lone v (4 * s + 5)) :
    ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block := fun w hw => (exact_got R hs hL hl w hw).2
/-- The block of a sole honest proposer is of its slot. -/
theorem leader_slot {s p Q a w} (hs : r.Good (lev slot rank k c committee f K r W).toCount s) (hL : r.LocksFollowed (lev slot rank k c committee f K r W) s) (hl : r.OnlyLeader s p Q ∧ Passed r W s ∧ ∀ v ∈ r.voters (s + 1), W.lone v (4 * s + 5))
    (hQ : Q.block = ⟨a, .open⟩) (hw : w ∈ r.voters (s + 1)) : slot a = s + 1 := by
  have := (R.placed.proposal (s + 1) w Q (exact_got R hs hL hl w hw).1).1
  rwa [hQ] at this

theorem facts : Facts r (lev slot rank k c committee f K r W) (r.Good (lev slot rank k c committee f K r W).toCount) (fun s p Q => r.OnlyLeader s p Q ∧ Passed r W s ∧ ∀ v ∈ r.voters (s + 1), W.lone v (4 * s + 5)) r.awake where
  awake_up _ _ h := h
  onTime _ hs := hs.toOnTime
  there s g i hi x hx v hv hr := by
    have h := R.chain
    refine ⟨_, ?_, le_rfl⟩
    rcases hi.lt_or_eq with hi | rfl
    · exact g.earlier i hi x hx v (h.before s 3 5 (by omega) hv) ((h.climbs v _ _ (by omega)).trans hr)
    · exact h.stores v _ _ (by omega) (g.blocks x hx v (h.before i 2 5 (by omega) hv) ((h.climbs v _ _ (by omega)).trans hr))
  someone := (counted R).someone
  voter s C hs := fun ⟨v, hC⟩ =>
    have ⟨hv, hm⟩ := found_maj R hC
    (counted R).voter s C hs v hv hm
  met _ _ _ hs := met R hs
  fromLock := (lawful R).root
  outputs s v hv := by
    rcases e : r.result v s with _ | X
    · exact ⟨_, Or.inr ⟨e, hv, rfl⟩⟩
    · exact ⟨X, Or.inl e⟩
  output v s X hX := by
    rcases hX with hX | ⟨-, -, hX⟩
    · refine ⟨?_, fun C hC => Or.inl ⟨v, X, hX, hC⟩⟩
      have hv := awake_of R.chain hX
      obtain ⟨D, h1, h2, h3⟩ := (R.chain.results s v hv X).2 ⟨X, hX, le_rfl⟩
      obtain ⟨Y, hY, h4⟩ := (R.chain.results s v hv D).1 ⟨D, le_rfl, h2, h3⟩
      exact h2.trans (Option.some.inj (hX.symm.trans hY) ▸ h4)
    · cases hX; exact ⟨le_rfl, fun C hC => Or.inr hC⟩
  result s C hs hC hu v hv := by
    rcases root_chain R (t := 4 * s + 6) hu v le_rfl with hle | hle
    · exact Or.inr hle
    · exact Or.inl ((R.chain.results s v hv C).1 ⟨C, le_rfl, hle,
        (counted R).all s C hs hC v (R.chain.before s 2 6 (by omega) hv) _ (by omega) (fun x hx => hle.trans (hC x hx)) v 6 _ _ le_rfl (backed_of le_rfl)⟩)
  next s C hs hC hu w hw hready := by
    obtain ⟨H, hH, hle⟩ := vote_up R hw
    have hws := R.chain.joined s hw
    refine le_trans (voter_takes R hready hu hH fun hr => ?_) hle
    rcases hC with ⟨v, hC⟩ | hC
    · obtain ⟨hv, hm⟩ := found_maj R hC
      exact (counted R).passed s C hs v hv hm w hws hr
    · refine ⟨(counted R).all s C hs.toOnTime hC w (R.chain.before s 2 5 (by omega) hws) (4 * s + 5) (by omega) (fun x hx => hr.trans (hC x hx)) w 5 _ _
        ((resolved_mono R.chain (R.chain.before s 3 5 (by omega) hws) (by omega) (by omega) le_rfl).trans Set.subset_union_left) (view_le R.chain hws), ?_⟩
      obtain ⟨x, hx⟩ := (counted R).someone s hs.toOnTime
      exact ⟨_, R.chain.stores w _ _ (by omega) (hs.blocks x hx w (R.chain.before s 2 5 (by omega) hws) ((R.chain.climbs w _ _ (by omega)).trans (hr.trans (hC x hx)))), hC x hx⟩
  bound s w hw := by
    obtain ⟨H, ⟨X, hX, hwalk, -⟩, hle⟩ := vote_up R hw
    refine ⟨?_, fun Y hY => (hX.2 (Or.inr ?_)).trans ((walk_le hwalk).trans hle)⟩
    · exact (forHead_root (Φ := lim f K) (dom := domain r) (v := w) (s := s) (t := 4 * s + 5)).symm.le.trans ((hX.2 (Or.inl rfl)).trans ((walk_le hwalk).trans hle))
    · rw [Run.locks, used_view (R.chain.joined s hw)] at hY; exact hY
  exact _ _ _ hs hL hl := exact_vote R hs hL hl

/-! ## Outages -/

/-- A node has a place that its result extends. -/
theorem result_known {v i C} (h : ∃ X, r.result v i = some X ∧ C ≤ X) : C ∈ r.has v (4 * i + 2) := by
  obtain ⟨hv, hm⟩ := found_maj R h
  obtain ⟨x, Y, hY, hCY⟩ := voter (cards V) hm
  exact R.tied.knows.below _ _ Y hY.2.1 C hCY

/-- **What locks need to last**, if the others are few. -/
theorem lasting (few : Today.FewOthers committee r) : r.Steady (lev slot rank k c committee f K r W) k ∧ r.CoveredAwake (lev slot rank k c committee f K r W) k k := by
  have F := facts R
  have h := R.chain
  obtain ⟨-, -, -, st, cov⟩ := holds_each (lev slot rank k c committee f K r W).toCount (fun _ => (Today.locks (ncards V) committee k c).within (lim f K)) (lev slot rank k c committee f K r W).ballot r k (fun v s => v ∈ r.up s 5) (fun _ _ => id)
    h.tree (fun _ => (locks_ok (f := f) (K := K)).1) fun _ => (locks_ok (f := f) (K := K)).2.1
  refine ⟨st k ?_, cov k k (fun _ => (locks_ok (f := f) (K := K)).2.2) fun v s C hu L hL => ?_⟩
  · rintro v j H L (⟨-, hX, -⟩ | hg) h2
    · -- a slow lock rests on a slot that was on time
      refine ⟨fun a C hall ⟨i, h1, h2, h3, hg⟩ hu => ?_, fun ⟨i, h1, h2, hg⟩ _ => ?_⟩
      · obtain ⟨X, hR, hXR⟩ := hX.2 i h2 h3
        have hR : r.result v i = some X := hR
        obtain ⟨x, hx, h4⟩ := F.voter i _ hg ⟨v, X, hR, hXR⟩
        exact h.tree _ _ _ (hall i h1 h2 x hx) h4
      · obtain ⟨X, hR, hXR⟩ := hX.2 i h1 h2
        obtain ⟨x, hx, h3⟩ := F.voter i _ hg ⟨v, X, hR, hXR⟩
        exact Or.inr ⟨i, h1, x, hx, h3⟩
    · exact FastLocks.fastFair V _ _ r committee (addsUp k c) k (cards V) h few v j H L hg h2
  · subst hL
    have fits : ∀ t ≤ 4 * s + 6, ∀ i, 4 * i + 2 ≤ t → (∃ X, r.result v i = some X ∧ L.block ≤ X) → (lim f K v t).Fits L.block := fun t ht i hi hX =>
      inside_univ (L := lim f K v t) ▸ (lawful R).stays v (s + 1) t (by omega) (4 * i + 2) hi L.block (Or.inl (result_known R hX)) hu _ (fun _ _ _ _ => trivial) trivial fun _ _ _ _ _ _ => trivial
    refine ⟨fun ⟨i, hi, hX⟩ hall _ => ?_, fun ⟨i, hi, hX⟩ => ?_⟩
    · have hk := backTo_eq (GiveUp.tolerated_of_all (P := lev slot rank k c committee f K r W) (K := committee) (v := v) (cards V) h (few s) hall)
      exact pull_eq (fits (4 * s + 5) (by omega) i (by omega) hX) hk.ge
    · exact pull_eq (fits (4 * s + 6) le_rfl i (by omega) hX) le_rfl

/-! ## The claims -/

theorem starts : (outcome (lev slot rank k c committee f K r W) r W).Safe k 0 ∧ (outcome (lev slot rank k c committee f K r W) r W).Live k 0 :=
  (facts R).start (life := k) R.chain (holds_each (lev slot rank k c committee f K r W).toCount (fun _ => (Today.locks (ncards V) committee k c).within (lim f K)) (lev slot rank k c committee f K r W).ballot r k (fun _ _ => True) (fun _ _ _ => trivial)
    R.chain.tree (fun _ => (locks_ok (f := f) (K := K)).1) fun _ => (locks_ok (f := f) (K := K)).2.1).2.1

theorem guarantees : Guarantees f K (lev slot rank k c committee f K r W) r k (outages := Today.FewOthers committee r) (frozen := True) (o := outcome (lev slot rank k c committee f K r W) r W) := by
  have h := R.chain
  have F := facts R
  obtain ⟨tog, rest, -⟩ := holds_each (lev slot rank k c committee f K r W).toCount (fun _ => (Today.locks (ncards V) committee k c).within (lim f K)) (lev slot rank k c committee f K r W).ballot r k (fun _ _ => True) (fun _ _ _ => trivial)
    h.tree (fun _ => (locks_ok (f := f) (K := K)).1) fun _ => (locks_ok (f := f) (K := K)).2.1
  obtain ⟨safe, live⟩ := starts R
  have out := fun few => have ⟨h1, h2⟩ := lasting R few; F.outage h le_rfl h1 h2
  have final : Today.FewOthers committee r → FinalStays f (lev slot rank k c committee f K r W) r k (outcome (lev slot rank k c committee f K r W) r W) := fun few m e v s C O hsm hC n hn u t ht b hb p hp =>
    final_on (n := n + 2) R.finality R.tied (honest_votes R.enough) h.climbs (lawful R)
      (fun u t ht X hX => (out few).2 m e v s C O hsm hC n (fun i a b => hn i a (by omega)) u t (by omega) X (Or.inl hX)) (by omega) hb hp
  -- there is a head, and it is a block where it may stop
  have same : ∀ v s (S : Look V (Place onPayload)), forHead (lim f K) (domain r) v s S.time = (lim f K v S.time).inside (if S.time = 4 * s + 5 then domain r v s else Set.univ) := fun v s S => by
    unfold forHead; split
    · rfl
    · exact inside_univ.symm
  have key := fun off v s (S : Look V (Place onPayload)) => heads_of (L := lim f K v S.time) (D := if S.time = 4 * s + 5 then domain r v s else Set.univ) (locks := (lev slot rank k c committee f K r W).binds r v s S)
    (g := Go slot rank f K r W v s S) (congrArg Limits.cross (same v s S)) (congrArg Limits.stop (same v s S))
    (tells R.ranks (below_finite R)) (cross_finite R v _) (rootInReach V _ f justified K _ r honest R.finality R.tied off v _) (fun X hX => hX.2.1) (by rintro _ ⟨_, ⟨L, _, rfl⟩, rfl⟩; exact pull_fits)
  have root : ∀ v s (S : Look V (Place onPayload)), (forHead (lim f K) (domain r) v s S.time).root = (lim f K v S.time).root := fun _ _ _ => forHead_root
  have hH : ∀ {v s} {S : Look V (Place onPayload)} {H}, r.Head (lev slot rank k c committee f K r W) v s S H ↔ (Go slot rank f K r W v s S).IsEnd (insert (lim f K v S.time).root ((lev slot rank k c committee f K r W).binds r v s S)) H := by
    intro v s S H; rw [← root v s S]; exact Iff.rfl
  exact ⟨safe, live, fun few => (out few).1, final,
    fun off fin v s S _ => have ⟨H, h2⟩ := (key off v s S).1 (locks_finite fin rest v s S) (tog v s S); ⟨H, hH.2 h2⟩,
    fun off v s S H h2 => ((key off v s S).2 H (hH.1 h2)).imp_right fun h3 => ⟨trivial, h3.2⟩⟩

theorem payloadIn : PayloadIn (lev slot rank k c committee f K r W) r W := by
  intro s p Q p' Q' a hg hl hl' hQ hready
  have h := R.chain
  have F := facts R
  obtain ⟨-, rest, -⟩ := holds_each (lev slot rank k c committee f K r W).toCount (fun _ => (Today.locks (ncards V) committee k c).within (lim f K)) (lev slot rank k c committee f K r W).ballot r k (fun _ _ => True) (fun _ _ _ => trivial)
    h.tree (fun _ => (locks_ok (f := f) (K := K)).1) fun _ => (locks_ok (f := f) (K := K)).2.1
  have good : ∀ i ≤ s + 2, r.Good (lev slot rank k c committee f K r W).toCount i := fun i hi => hg i (Nat.zero_le _) hi
  have foll : ∀ t ≤ s + 1, r.LocksFollowed (lev slot rank k c committee f K r W) t := fun t ht u t' ht' X hX =>
    F.bind h rest (fun i hi => good i (by omega)) ht' X (Or.inl hX)
  have all : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = ⟨a, .open⟩ := fun w hw => (exact_vote R (good s (by omega)) (foll s (by omega)) hl w hw).trans hQ
  have hall : (r.outcome (lev slot rank k c committee f K r W)).AllVoteFor (s + 1) ⟨a, .open⟩ := fun w hw => (all w hw).ge
  obtain ⟨hp, hlt, hD, H, hH, hbd⟩ := h.proposes (s + 1) p' Q' (hl'.1.1 ▸ rfl)
  replace hbd : Q'.parent = H := hbd
  rw [hD] at hH
  have hs := good (s + 1) (by omega)
  have hk := R.tied.knows
  have tB := tree_of h.tree
  have cn := counted R
  have fol : (r.outcome (lev slot rank k c committee f K r W)).AllVoteFor (s + 1) (lim f K p' (4 * (s + 1) + 4)).root := fun x hx => (h.climbs p' _ (4 * (s + 1 + 1) + 2) (by omega)).trans (F.roots (foll (s + 1) le_rfl) p' x hx)
  set S := r.look p' (s + 1) 4 (4 * (s + 1) + 4) with hS
  have hm : Majority (ncards V) (s + 1) S.resolved S.all ⟨a, .open⟩ :=
    cn.all (s + 1) _ hs.toOnTime hall p' (h.before (s + 1) 2 4 (by omega) hp) (4 * (s + 1) + 4) (by omega) fol p' 4 _ _ (resolved_mono h hp (by omega) (by omega) le_rfl) (backed_of le_rfl)
  obtain ⟨x, hx⟩ := cn.someone _ hs.toOnTime
  have hslot : slot a = s + 1 := leader_slot R (good s (by omega)) (foll s (by omega)) hl hQ hx
  -- the second proposer may stop at the first block, since every lock is part of it
  have below : ∀ u, ∀ t ≤ s + 1, ∀ X ∈ (lev slot rank k c committee f K r W).holds r u t, X ≤ ⟨a, .open⟩ := fun u t ht X hX => (foll (s + 1) le_rfl u t ht X hX x hx).trans (all x hx).le
  obtain ⟨y, Y, hY, hYa⟩ := voter (cards V) hm
  have hstop : (⟨a, .open⟩ : Place onPayload) ∈ (lim f K p' (4 * (s + 1) + 4)).stop :=
    (lawful R).free p' (s + 1 + 1) _ (by omega) _ (Walk.sees (v := p') (s := s + 1) h hk (Or.inl rfl) hY hYa) fun u t ht X hX => below u t (by omega) X hX
  have hside : ∀ {q}, (⟨a, q⟩ : Place onPayload) ∈ r.has p' (4 * (s + 1) + 4) → (⟨a, q⟩ : Place onPayload) ∈ (lim f K p' (4 * (s + 1) + 4)).stop := fun hq => same_stop R hstop (open_le.2 le_rfl) rfl hq
  have cross : ∀ {X}, X ∈ (lim f K p' (4 * (s + 1) + 4)).stop → X ∈ (lim f K p' (4 * (s + 1) + 4)).cross := fun hX => ⟨hX.2.1, _, hX, le_rfl⟩
  have hready' : (⟨a, .paid⟩ : Place onPayload) ∈ r.has p' (4 * (s + 1) + 4) := by
    unfold ready at hready; rw [ite_eq_right (by omega)] at hready; exact hready.1
  have hmissed := hside (R.placed.missed p' _ a (R.tied.same p' _ ▸ hstop.1))
  obtain ⟨X, hX, h1, h2⟩ := hH
  have e1 : forHead (lim f K) (domain r) p' (s + 1) S.time = lim f K p' (4 * (s + 1) + 4) := forHead_propose
  have hXa : X ≤ ⟨a, .open⟩ := hX.1.elim (fun e => by rw [e, e1]; exact hstop.2.1) fun h => have ⟨Z, hZ, h3⟩ := binds_held h; h3.trans (below p' (s + 1) le_rfl Z hZ)
  have hR : (lim f K p' (4 * (s + 1) + 4)).root ≤ X := by have := hX.2 (Or.inl rfl); rwa [e1] at this
  obtain ⟨-, walk⟩ := passes_all look_sub tB R.placed.later (look_fits R) (below_finite R) hXa hm (fun D h3 h4 => by rw [e1]; exact ⟨hR.trans h3.le, _, hstop, h4⟩) h1 h2
  have hle : slot a ≤ s + 1 := hslot.le
  have hpaid : H = ⟨a, .paid⟩ := by
    rcases walk.cases_head with e | ⟨D, hD, walk⟩
    · have : (⟨a, .missed⟩ : Place onPayload) ∈ (Go slot rank f K r W p' (s + 1) S).children H := ⟨by rw [← e]; exact open_cover (by decide), (congrArg Limits.cross e1).ge (cross hmissed), fun _ => (side_counts (by simp)).2 (Nat.lt_succ_of_le hle)⟩
      exact absurd (h2 ▸ this : _ ∈ (∅ : Set _)) (Set.notMem_empty _)
    obtain ⟨hp1, hb1⟩ := from_open' hD.1.1 rfl (below_finite R D hD.1.2.1)
    replace hb1 : D.block = a := hb1
    have hset : Settles slot rank (ready r W) p' (s + 1) S D.block := by rw [hb1]; exact ⟨fun _ => hready, fun h => absurd hslot h⟩
    have hDp : D.payload = .paid := (side_iff hD hp1 (by rw [e1, hb1]; exact cross hmissed) (fun _ => by rw [e1, hb1]; exact cross (hside hready')) (by rw [e1]; exact hstop)).2 hset
    have eD : D = ⟨a, .paid⟩ := Place.ext hb1 hDp
    rcases walk.cases_head with e | ⟨E, hE, -⟩
    · exact e.symm.trans eD
    · have hlt : D.block < E.block := (block_le hE.1.1.1.le).lt_of_ne fun e => (same_block hE.1.1.1.le e).elim hp1 hE.1.1.1.ne
      have hEc := hE.1.2.1
      rw [e1] at hEc
      rcases R.placed.start p' _ E (cross_has R hEc) with h3 | h3
      · exact absurd (h3 ▸ hlt) not_lt_bot
      · have := R.placed.later hlt
        rw [hb1, hslot] at this
        omega
  refine ⟨hbd.trans hpaid, fun v hv => ?_⟩
  obtain ⟨⟨Z, hZ, h3⟩, h4⟩ := (starts R).2 (s + 1) p' Q' ⟨fun i _ hi => good i (by omega), Nat.zero_le _, Or.inl rfl⟩ hl' trivial (s + 2) (by omega) (fun i _ hi => good i hi) v hv
  have hle : (⟨a, .paid⟩ : Place onPayload) ≤ Q'.block := (hbd.trans hpaid).ge.trans hlt.le
  exact ⟨⟨Z, hZ, hle.trans h3⟩, fun X hX => one_down h.tree (h4 X hX) hle le_rfl⟩

end

theorem claimed (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : Claims V B onPayload k c :=
  fun _ _ _ _ _ _ _ _ _ R => ⟨guarantees R, payloadIn R⟩

end Consensus.Layers.TodayEpbs
end
