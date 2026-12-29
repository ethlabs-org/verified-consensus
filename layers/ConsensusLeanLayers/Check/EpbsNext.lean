module
public import ConsensusLeanLayers.Check.EpbsOutput

public section

/-! # After a slot in which the payload came, the voters of the next slot take it

Not part of the design and not measured. `Vouched` says what a voter got from the payload
committee: those who say that the payload came are more than all others that it heard. If so, and if
the payload was there in time, all vote for the block with its payload in the next slot
(`takes_up`), whoever proposes there, and also if nobody does. `Taken` says what users see then. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.TodayEpbs
open Chain Epbs Finality Framed Run Relation

variable {V B : Type}

/-- **The committee of slot `s` vouches for the payload of `b`** at node `v`: the members in `A` say
that it came, and `v` heard this before the cut. Until it votes it hears nothing else of them, and
of nobody but these and `O`, who are fewer. -/
structure Vouched (W : Mail V B) (v : V) (s : Nat) (b : B) (A O : Set V) : Prop where
  more : O.ncard < A.ncard
  told : ∀ x ∈ A, (x, b, true) ∈ W v s 3
  only : ∀ x ∈ A, ∀ y, (x, y) ∈ W v s 5 → y = (b, true)
  heard : ∀ x y, (x, y) ∈ W v s 5 → x ∈ A ∨ x ∈ O

/-- **Then the committee says that it came**, whatever the only proposal is on. -/
theorem Vouched.says [Finite V] {W : Mail V B} {v : V} {s : Nat} {b : B} {A O : Set V} (h : Vouched W v s b A O) (keeps : W v s 3 ⊆ W v s 5) (bound : Prop) : Says bound (W v s 3) (W v s 5) b := by
  have rest : ∀ {x y}, (x, y) ∈ W v s 5 → x ∉ A → x ∈ O := fun hx hn => (h.heard _ _ hx).resolve_left hn
  have twice : ∀ x ∈ votedTwice (W v s 5), x ∈ O := fun x ⟨y, z, h1, h2, h3⟩ => rest h1 fun hx => h3 ((h.only x hx y h1).trans (h.only x hx z h2).symm)
  constructor
  · intro hb
    have hA : A ⊆ favoured (W v s 5) {y | y = (b, true) ↔ bound} := fun x hx => .inl ⟨_, ⟨fun _ => hb, fun _ => rfl⟩, keeps (h.told x hx)⟩
    refine (Set.ncard_le_ncard ?_ (Set.toFinite O)).trans_lt (h.more.trans_le (Set.ncard_le_ncard hA (Set.toFinite _)))
    exact fun x ⟨⟨y, hy⟩, hn⟩ => rest (keeps hy) fun hx => hn (hA hx)
  · intro hb
    have hF : favoured (W v s 5) {y | y = (b, true) ↔ bound} ⊆ O := by
      rintro x (⟨y, h1, h2⟩ | h1)
      · exact rest h2 fun hx => hb (h1.1 (h.only x hx y h2))
      · exact twice x h1
    refine (Set.ncard_le_ncard hF (Set.toFinite O)).trans_lt (h.more.trans_le (Set.ncard_le_ncard (fun x hx => ⟨⟨_, h.told x hx⟩, ?_⟩) (Set.toFinite _)))
    rintro (⟨y, h1, h2⟩ | ⟨y, z, h1, h2, h3⟩)
    · exact hb (h1.1 (h.only x hx y h2))
    · exact h3 ((h.only x hx y h1).trans (h.only x hx z h2).symm)

end Consensus.Layers.TodayEpbs

namespace Consensus.Layers.TodayEpbsQuick
open Chain Epbs Finality Framed Run Relation TodayEpbs Optimistic

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {k c : Nat} {committee : Nat → Set V} {slot rank : B → Nat}
  {r : Run V (Place onPayload)} {W : Mail V B} {f : Record V (Place onPayload)} {justified : Place onPayload → Option (Nat × Place onPayload)}
  {K : V → Nat → Known (Place onPayload)} {honest : Set V} {q : Quick V (Place onPayload)}

/-- **All vote for the block with its payload in the slot after it**, if all voters of its slot voted for the block, and every next voter has the payload in time and a committee that vouches for it. -/
theorem takes_up (R : Runs k c committee slot rank r W f justified K honest q) {s lo : Nat} {a : B}
    (T : Round k c committee (way slot rank f K r W) (TodayEpbs.lim f K) (TodayEpbs.domain r) q r s lo)
    (A : Agreed slot rank f K r W (lev slot rank k c committee f K r W q).binds s a)
    (came : ∀ w ∈ r.voters (s + 1), (⟨a, .paid⟩ : Place onPayload) ∈ r.has w (4 * s + 3) ∧ ∃ Y O, Vouched W w s a Y O) :
    ∀ w ∈ r.voters (s + 1), (⟨a, .paid⟩ : Place onPayload) ≤ r.vote (s + 1) w := by
  have := works R
  have h := T.chain
  have hcar : Carried (wid slot rank k c committee f K r W q) q r s (⟨a, .open⟩ : Place onPayload) := Or.inl fun x hx => (A.votes x hx).ge
  have low : ∀ {X}, Carried (wid slot rank k c committee f K r W q) q r s X → X ≤ ⟨a, .open⟩ := fun hX => have ⟨x, hx, h1⟩ := T.behind hX; h1.trans (A.votes x hx).le
  have cov : ∀ {p}, p ≠ .open → (⟨a, .open⟩ : Place onPayload) ⋖ ⟨a, p⟩ := fun hp => open_cover hp
  obtain ⟨place, hplace⟩ := T.rule.order (s + 1)
  suffices key : ∀ n, ∀ w ∈ r.voters (s + 1), place w = n → (⟨a, .paid⟩ : Place onPayload) ≤ r.vote (s + 1) w from fun w hw => key _ w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro w hw rfl
  have hws := h.joined s hw
  obtain ⟨hpaid, Y, O, hY⟩ := came w hw
  obtain ⟨H, hH, hpk, -⟩ := h.votes s w hw
  have hv : H ≤ r.vote (s + 1) w := picks_up (fun Q hQ => (h.onParent _ _ Q hQ.1).1) hpk
  obtain ⟨X, hX, h1, h2⟩ := hH
  -- a lock is below the block, or it already takes the payload
  have hlock : ∀ Z ∈ (wid slot rank k c committee f K r W q).binds r w s (r.view (wid slot rank k c committee f K r W q).ballot w s), Z ≤ (⟨a, .open⟩ : Place onPayload) ∨ (⟨a, .paid⟩ : Place onPayload) ≤ Z := by
    intro Z hZ
    rcases T.locks w hws Z (by rw [Run.locks, used_view hws]; exact hZ) with h3 | ⟨E, hE, h3⟩
    · exact .inl (low h3)
    · obtain ⟨x, hx, h4, h5⟩ := T.early_voter hE (Nat.le_succ_of_le T.from')
      have h6 := ih _ (hplace w hw E hE x hx h5) x hx rfl
      rcases h.tree _ _ _ (h3.trans h4) h6 with h7 | h7
      · rcases h7.eq_or_lt with h7 | h7
        · exact .inr h7.ge
        · exact .inl ((h.tree Z ⟨a, .open⟩ ⟨a, .paid⟩ h7.le (cov (by decide)).1.le).elim id fun h8 =>
            (h8.lt_or_eq.resolve_left fun h8 => (cov (by decide)).2 h8 h7).ge)
      · exact .inr h7
  by_cases hhigh : ∃ Z ∈ (wid slot rank k c committee f K r W q).binds r w s (r.view (wid slot rank k c committee f K r W q).ballot w s), (⟨a, .paid⟩ : Place onPayload) ≤ Z
  · obtain ⟨Z, hZ, h3⟩ := hhigh
    exact (h3.trans (hX.2 (Or.inr hZ))).trans ((walk_le h1).trans hv)
  push Not at hhigh
  -- what the voter knows of the block and its payload
  have core := core R
  have hroot : (TodayEpbs.lim f K w (4 * s + 5)).root ≤ (⟨a, .open⟩ : Place onPayload) := A.roots w _ (by omega)
  have hopen3 : (⟨a, .open⟩ : Place onPayload) ∈ r.has w (4 * s + 3) := R.chain.tied.knows.below w _ _ hpaid _ (cov (by decide)).1.le
  have up : ∀ {D}, D ∈ r.has w (4 * s + 3) → D ∈ r.has w (4 * s + 5) := fun hD => h.stores w _ _ (by omega) hD
  have hstop : (⟨a, .open⟩ : Place onPayload) ∈ (TodayEpbs.lim f K w (4 * s + 5)).stop := T.free w _ (Or.inr ⟨by omega, hw⟩) _ (up hopen3) fun _ => low
  have e2 : forHead (TodayEpbs.lim f K) (TodayEpbs.domain r) w s (r.view (Bt slot rank f K r W) w s).time = (TodayEpbs.lim f K w (4 * s + 5)).inside (TodayEpbs.domain r w s) := forHead_vote
  have hd := dom_ok core
  have near : ∀ {D}, D ∈ (TodayEpbs.lim f K w (4 * s + 5)).stop → D ∈ TodayEpbs.domain r w s → D ∈ ((TodayEpbs.lim f K w (4 * s + 5)).inside (TodayEpbs.domain r w s)).stop := fun h3 h4 => ⟨h3, fun _ => h4⟩
  have cross : ∀ {D}, D ∈ ((TodayEpbs.lim f K w (4 * s + 5)).inside (TodayEpbs.domain r w s)).stop → D ∈ ((TodayEpbs.lim f K w (4 * s + 5)).inside (TodayEpbs.domain r w s)).cross := fun hD => ⟨hD.1.2.1, _, hD, le_rfl⟩
  have hopenS := near hstop (hd.frozen w s hopen3)
  have hpaidS := near (same_stop core hstop (cov (p := .paid) (by decide)).1.le rfl (up hpaid)) (hd.frozen w s hpaid)
  have hmissS := near (same_stop core hstop (cov (p := .missed) (by decide)).1.le rfl (core.placed.missed w _ a (up hopen3))) (hd.frozen w s (core.placed.missed w _ a hopen3))
  have hwin : Wins (ncards V) s (r.view (Bt slot rank f K r W) w s) (⟨a, .open⟩ : Place onPayload) :=
    T.carried_wins hcar (h.before s 3 5 (by omega) hws) (sees_of h Set.subset_union_left Set.subset_union_left (view_le h hws) (by omega) hroot)
  have hXa : X ≤ (⟨a, .open⟩ : Place onPayload) := hX.1.elim (fun e => e.le.trans ((congrArg Limits.root e2).le.trans hroot)) fun hX => (hlock X hX).resolve_right (hhigh X hX)
  have hR : (TodayEpbs.lim f K w (4 * s + 5)).root ≤ X := (congrArg Limits.root e2).ge.trans (hX.2 (Or.inl rfl))
  obtain ⟨-, walk⟩ := passes_all view_sub h.tree core.placed.later (view_fits core) (below_finite core) hXa hwin (fun D h3 h4 => (congrArg Limits.cross e2).ge ⟨hR.trans h3.le, _, hopenS, h4⟩) h1 h2
  have hle : slot a ≤ s := A.new.le
  have hready : ready r W w s (4 * s + 5) a := by
    unfold ready
    rw [ite_eq_left rfl]
    exact ⟨.inr hpaid, hY.says (core.keeps s 5 le_rfl w hws 3 (by omega)) _⟩
  refine le_trans ?_ hv
  rcases walk.cases_head with e | ⟨D, hD, walk⟩
  · have : (⟨a, .missed⟩ : Place onPayload) ∈ (Go slot rank f K r W w s (r.view (Bt slot rank f K r W) w s)).children H :=
      ⟨by rw [← e]; exact open_cover (by decide), (congrArg Limits.cross e2).ge (cross hmissS), fun _ => (side_counts (by simp)).2 (Nat.lt_succ_of_le hle)⟩
    exact absurd (h2 ▸ this : _ ∈ (∅ : Set _)) (Set.notMem_empty _)
  · obtain ⟨hp1, hb1⟩ := from_open' hD.1.1 rfl (below_finite core D hD.1.2.1)
    replace hb1 : D.block = a := hb1
    have hset : Settles slot rank (ready r W) w s (r.view (Bt slot rank f K r W) w s) D.block := by rw [hb1]; exact ⟨fun _ => hready, fun h => absurd A.new h⟩
    have hDp : D.payload = .paid := (side_iff hD hp1 (hb1 ▸ (congrArg Limits.cross e2).ge (cross hmissS)) (fun _ => hb1 ▸ (congrArg Limits.cross e2).ge (cross hpaidS)) ((congrArg Limits.stop e2).ge hopenS)).2 hset
    exact (Place.ext hb1 hDp : D = ⟨a, .paid⟩) ▸ walk_le walk

/-! ## What is asked of the payload committee -/

/-- **The payload of `b` is out in slot `s + 1`**: enough members of its payload committee have it
when they vote, and all next voters get it and these votes in time. The members in `A` vote by the
rules, as `tells` says. Voters hear only from them and from `O`, who are fewer. -/
structure Fed (slot rank : B → Nat) (Φ : V → Nat → Limits (Place onPayload)) (r : Run V (Place onPayload)) (W : Mail V B) (locks : V → Nat → Look V (Place onPayload) → Set (Place onPayload))
    (s : Nat) (b : B) (tells : V → B × Bool) (A O : Set V) : Prop where
  more : O.ncard < A.ncard
  awake : A ⊆ r.awake s ∩ r.up (s + 1) 2
  votes : ∀ x ∈ A, ∃ H, Finds slot rank Φ r W locks x (s + 1) H ∧ (tells x).1 = H.block ∧ ((tells x).2 = true ↔ ⟨H.block, .paid⟩ ∈ r.has x (4 * (s + 1) + 2))
  /-- As with every block, unless finality at the node is against it. -/
  saw : ∀ x ∈ A, (Φ x (4 * (s + 1) + 2)).root ≤ ⟨b, .open⟩ → (⟨b, .paid⟩ : Place onPayload) ∈ r.has x (4 * (s + 1) + 2)
  told : ∀ w ∈ r.voters (s + 2), ∀ x ∈ A, (x, tells x) ∈ W w (s + 1) 3
  only : ∀ w ∈ r.voters (s + 2), ∀ x ∈ A, ∀ y, (x, y) ∈ W w (s + 1) 5 → y = tells x
  heard : ∀ w ∈ r.voters (s + 2), ∀ x y, (x, y) ∈ W w (s + 1) 5 → x ∈ A ∨ x ∈ O
  came : ∀ w ∈ r.voters (s + 2), (Φ w (4 * (s + 1) + 3)).root ≤ ⟨b, .open⟩ → (⟨b, .paid⟩ : Place onPayload) ∈ r.has w (4 * (s + 1) + 3)

section
variable {T : Type} [Preorder T] {M : Moments V (Place onPayload) T} {head : V → T → Place onPayload} {life g h lo : Nat}

/-- What binds a member rests on what is carried. -/
theorem member_carried (D : Rounds k c committee (way slot rank f K r W) (TodayEpbs.lim f K) (TodayEpbs.domain r) q r life g h lo) {v s S X} (h1 : h ≤ s + 1)
    (hs : (q.outcome (wid slot rank k c committee f K r W q) r).Settled life g (s + 1)) (hv : v ∈ r.awake s) (hX : X ∈ memberLocks k c committee (TodayEpbs.lim f K) (lev slot rank k c committee f K r W q).ballot r q v (s + 1) S) :
    Carried (wid slot rank k c committee f K r W q) q r (s + 1) X := by
  classical
  obtain ⟨L, ⟨hL, hl⟩, rfl⟩ := hX
  obtain ⟨c1, c2, c3⟩ := D.counted v s h1 hs hv
  have dn := fun {X Y} (h : X ≤ Y) => (D.round _ hs).down (X := X) (Y := Y) h
  obtain ⟨k1, k2, k3⟩ := kept_from (b := (lev slot rank k c committee f K r W q).ballot) (k := k) (c := c) (committee := committee) (Φ := TodayEpbs.lim f K) (q := q) (r := r) (v := v) (s := s)
  have low := (Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := TodayEpbs.lim f K)).1 v (s + 1) S
  rcases hL with (hL | hL) | hL
  · obtain ⟨M, hM, rfl⟩ := hL
    have h0 := (low M).1
    have hl : s + 1 ≤ M.last := (low M).2 ▸ hl
    rcases hM with (hM | hM) | hM
    · obtain ⟨N, hN, h1, -⟩ := k1 M hM
      obtain ⟨N', hN', h2, -⟩ := writes_older N hN
      exact dn (h0.trans (h1.trans h2)) (c1 N' hN')
    · obtain ⟨N, hN, h1, -⟩ := k2 M hM
      obtain ⟨N', hN', h2, -⟩ := count_recent N hN
      exact dn (h0.trans (h1.trans h2)) (c2 N' hN')
    · obtain ⟨_, ⟨⟨N, hN, rfl⟩, -⟩, h1, h2⟩ := put_from hM
      have h3 : N.block ∈ {Y | ∃ T, r.result v s = some T ∧ Y ≤ T} := by
        have h2 : M.last = N.last := h2
        rcases hN with ⟨-, hN, h4⟩ | ⟨-, -, -, hN⟩
        · exact hN.2 s le_rfl (by omega)
        · exact hN.1.1.1
      obtain ⟨T, hT, h3⟩ := h3
      exact dn (h0.trans (h1.trans ((highestUpTo_le _ _).trans h3))) (c3 T hT)
  · obtain ⟨M, hM, h0, -⟩ := store_from hL
    obtain ⟨N, hN, h1, -⟩ := k3 M hM
    obtain ⟨w, hw, h2, -⟩ := count_new N hN
    exact Or.inr ⟨v, w, hw, h0.trans (h1.trans h2)⟩
  · obtain ⟨M, hM, -⟩ := store_from hL
    exact hM.elim

/-- **A payload that is out gets into the next slot**: all vote for it there, whoever proposes. -/
theorem fed_votes (R : Runs k c committee slot rank r W f justified K honest q) (D : Rounds k c committee (way slot rank f K r W) (TodayEpbs.lim f K) (TodayEpbs.domain r) q r life g h lo)
    {tells : V → B × Bool} {s p Q b A O} (h1 : h ≤ s + 1)
    (hs : (q.outcome (wid slot rank k c committee f K r W q) r).Settled life g s) (hs' : (q.outcome (wid slot rank k c committee f K r W q) r).Settled life g (s + 1))
    (hl : (way slot rank f K r W).leads r s p Q) (hQ : Q.block = ⟨b, .open⟩)
    (F : Fed slot rank (TodayEpbs.lim f K) r W (memberLocks k c committee (TodayEpbs.lim f K) (lev slot rank k c committee f K r W q).ballot r q) s b tells A O) :
    ∀ w ∈ r.voters (s + 2), (⟨b, .paid⟩ : Place onPayload) ≤ r.vote (s + 2) w := by
  have := works R
  have T := D.round _ hs'
  have G := agreed_of R (D.round s hs) T hl hQ
  have below : ∀ {X}, Carried (wid slot rank k c committee f K r W q) q r (s + 1) X → X ≤ ⟨b, .open⟩ := fun hX => have ⟨x, hx, h1⟩ := T.behind hX; h1.trans (G.votes x hx).le
  have tell : ∀ x ∈ A, tells x = (b, true) := fun x hx => by
    have ⟨a1, a2⟩ := F.awake hx
    obtain ⟨H, hH, h2, h3⟩ := F.votes x hx
    obtain rfl := G.member (core R) (fun S X hX => below (member_carried D h1 hs' a1 hX)) a2 hH
    exact Prod.ext h2 (h3.2 (F.saw x hx (G.roots x _ (by omega))))
  exact takes_up R T G fun w hw => ⟨F.came w hw (G.roots w _ (by omega)), A, O, F.more, fun x hx => tell x hx ▸ F.told w hw x hx, fun x hx y hy => (F.only w hw x hx y hy).trans (tell x hx), F.heard w hw⟩

/-- **What gets a payload in**, from a slot on. -/
structure Taken (Φ : V → Nat → Limits (Place onPayload)) (fed : Nat → B → Prop) (finds : V → Nat → Place onPayload → Prop) (r : Run V (Place onPayload)) (o : Outcome V (Place onPayload)) (M : Moments V (Place onPayload) T) (d : Display V (Place onPayload) T) (life g : Nat) : Prop where
  /-- All vote for a payload that is out. -/
  next : ∀ s p Q b, o.Settled life g s → o.Settled life g (s + 1) → o.onlyLeader s p Q → Q.block = ⟨b, .open⟩ → fed s b → ∀ w ∈ r.voters (s + 2), (⟨b, .paid⟩ : Place onPayload) ≤ r.vote (s + 2) w
  /-- What all vote for, every reader shows once the slot is counted. -/
  voted : ∀ n C, o.Settled life g n → o.AllVoteFor n C → ∀ v m, n < slotAt (M.time m) → d.reads v m → o.Settled life g (slotAt (M.time m)) → d.Shows v m C
  /-- All vote for the block of a sole honest proposer, and until the slot is counted no root is against it. -/
  agreed : ∀ s p Q b, o.Settled life g s → o.Settled life g (s + 1) → o.onlyLeader s p Q → Q.block = ⟨b, .open⟩ → (∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = ⟨b, .open⟩) ∧ ∀ v, ∀ t ≤ 4 * (s + 1) + 6, (Φ v t).root ≤ ⟨b, .open⟩
  /-- Every member of the payload committee that votes by the rules reports this block. -/
  reported : ∀ s p Q b, o.Settled life g s → o.Settled life g (s + 1) → o.onlyLeader s p Q → Q.block = ⟨b, .open⟩ → ∀ x ∈ r.awake s ∩ r.up (s + 1) 2, ∀ H, finds x (s + 1) H → H = ⟨b, .open⟩
  /-- And the block of a sole honest proposer from this slot on is on it. -/
  ahead : ∀ n C s p Q, o.Settled life g n → o.AllVoteFor n C → n ≤ s + 1 → o.Settled life g s → o.Settled life g (s + 1) → o.onlyLeader s p Q → C ≤ Q.block

theorem taken_of {step : T → Nat} {early : V → T → Nat → Write V (Place onPayload) → Prop} {free : V → T → Place onPayload → Prop} {d : Display V (Place onPayload) T} (R : Runs k c committee slot rank r W f justified K honest q)
    (D : Viewed k c committee (way slot rank f K r W) (TodayEpbs.lim f K) (TodayEpbs.domain r) q r d step early free life g h lo) (hh : h ≤ g + 1) (e : step = M.time) :
    Taken (TodayEpbs.lim f K) (fun s b => ∃ tells A O, Fed slot rank (TodayEpbs.lim f K) r W (memberLocks k c committee (TodayEpbs.lim f K) (lev slot rank k c committee f K r W q).ballot r q) s b tells A O) (Finds slot rank (TodayEpbs.lim f K) r W (memberLocks k c committee (TodayEpbs.lim f K) (lev slot rank k c committee f K r W q).ballot r q)) r
      (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W) M d life g := by
  have := works R
  subst e
  refine ⟨fun s p Q b h1 h2 hl hQ ⟨_, _, _, F⟩ => fed_votes R D.toRounds (by have := h1.2.1; omega) h1 h2 hl hQ F, fun n C hn hC v m h1 hv hj => D.shows_voted hn hC h1 hv hj, fun s p Q b h1 h2 hl hQ => have G := agreed_of R (D.round s h1) (D.round _ h2) hl hQ; ⟨G.votes, G.roots⟩,
    fun s p Q b h1 h2 hl hQ x hx H hH => (agreed_of R (D.round s h1) (D.round _ h2) hl hQ).member (core R) (fun S X hX => ?_) hx.2 hH, fun n C s p Q hn hC hle hs hs' hl => ?_⟩
  · have ⟨y, hy, h3⟩ := (D.round _ h2).behind (member_carried D.toRounds (by have := h1.2.1; omega) h2 hx.1 hX)
    exact h3.trans ((agreed_of R (D.round s h1) (D.round _ h2) hl hQ).votes y hy).le
  have T' := D.round _ hs'
  obtain ⟨x, hx⟩ := T'.counted.someone _ T'.good.toOnTime
  have h1 := (works R).leader s (D.round s hs).common p Q hl x hx
  rw [← h1]
  rcases hle.lt_or_eq with h2 | rfl
  · exact D.solid_all hn hs' h2 (Or.inl (Or.inl hC)) x hx
  · exact hC x hx

/-- **From a good start.** -/
theorem taken_start (R : Runs k c committee slot rank r W f justified K honest q) (few : Today.FewOthers committee r) (A : Asks k c committee slot rank r W f justified K q M head) :
    let G := lev slot rank k c committee f K r W q
    Taken (TodayEpbs.lim f K) (fun s b => ∃ tells A O, Fed slot rank (TodayEpbs.lim f K) r W (memberLocks k c committee (TodayEpbs.lim f K) G.ballot r q) s b tells A O) (Finds slot rank (TodayEpbs.lim f K) r W (memberLocks k c committee (TodayEpbs.lim f K) G.ballot r q)) r (heeding (q.outcome G r) r W) M (M.display q r G head) k 0 := by
  have := works R
  have G := (start R few).1
  exact taken_of R (moments_viewed_start A.toFit (ruled R) G (led R A G)) (Nat.zero_le _) rfl

/-- **After a renewal.** -/
theorem taken_renewed {g H a : Nat} (R : Runs k c committee slot rank r W f justified K honest q) (some : ∀ s, (committee s).Nonempty) (few : Today.FewOthers committee r g) (off : 3 * {v | f.Offends v}.ncard < Nat.card V)
    (hren : Optimistic.Renewed f (lev slot rank k c committee f K r W q) q r g H a (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W)) (A : Asks k c committee slot rank r W f justified K q M head) :
    let G := lev slot rank k c committee f K r W q
    Taken (TodayEpbs.lim f K) (fun s b => ∃ tells A O, Fed slot rank (TodayEpbs.lim f K) r W (memberLocks k c committee (TodayEpbs.lim f K) G.ballot r q) s b tells A O) (Finds slot rank (TodayEpbs.lim f K) r W (memberLocks k c committee (TodayEpbs.lim f K) G.ballot r q)) r (heeding (q.outcome G r) r W) M (M.display q r G head) 1 a := by
  have := works R
  obtain ⟨j, N, hN⟩ := renewal hren
  have S := setting_renewed R some few off hren
  exact taken_of R (moments_viewed A.toFit S hN hren.good (led R A S.given)) le_rfl rfl
end

end Consensus.Layers.TodayEpbsQuick

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.TodayEpbsQuick.takes_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.TodayEpbsQuick.takes_up

/-- info: 'Consensus.Layers.TodayEpbsQuick.taken_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.TodayEpbsQuick.taken_start

/-- info: 'Consensus.Layers.TodayEpbsQuick.taken_renewed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.TodayEpbsQuick.taken_renewed
end
