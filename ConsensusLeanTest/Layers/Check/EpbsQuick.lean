module
public import ConsensusLeanTest.Layers.Check.EpbsPayload
public import ConsensusLeanTest.Layers.Check.QuickClaims
public import ConsensusLeanTest.Layers.Combined.TodayEpbsQuick

public section

/-! # The claims of today's ePBS with optimistic confirmation hold

Not part of the design and not measured. The proofs are those of optimistic confirmation
(`Check/QuickClaims`), for the walk and the ballot of ePBS. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.TodayEpbsQuick
open Chain Epbs Finality Framed Run Relation TodayEpbs Optimistic

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {committee : Nat → Set V} {s : Nat} {S : Look V B}

/-- Three quarters of the committee are enough for a walk. -/
theorem strong_heavy (hsub : S.resolved ⊆ S.all) (ht : Chain.Tree B) (hh : heard S.all ⊆ committee s) (htw : FewTwice (ncards V) committee s S.all) : Strong s S (Heavy (ncards V) committee s S) where
  mono h hD := hD.mono (cards V) h
  voter h := have ⟨x, X, h1, h2, _⟩ := h.supporter (cards V) htw; ⟨x, X, h1, h2⟩
  enough h := (h.enough (cards V) hsub hh htw).2
  most h h' hne hD := hD.most (cards V) hsub ht hh htw h h' hne
theorem strong_or {M M' : B → Prop} (h : Strong s S M) (h' : Strong s S M') : Strong s S fun C => M C ∨ M' C where
  mono hC := Or.imp (h.mono hC) (h'.mono hC)
  voter := Or.rec h.voter h'.voter
  enough := Or.rec h.enough h'.enough
  most h1 h2 hne := Or.rec (h.most h1 h2 hne) (h'.most h1 h2 hne)
end

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {k c : Nat} {committee : Nat → Set V} {slot rank : B → Nat}
  {r : Run V (Place onPayload)} {W : Mail V B} {f : Record V (Place onPayload)} {justified : Place onPayload → Option (Nat × Place onPayload)}
  {K : V → Nat → Known (Place onPayload)} {honest : Set V} {q : Quick V (Place onPayload)}

/-- The way of ePBS. -/
noncomputable abbrev way (slot rank : B → Nat) (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload)) (r : Run V (Place onPayload)) (W : Mail V B) : Way V (Place onPayload) :=
  ⟨fun Φ dom => (TodayEpbs.count slot rank (ready r W) Φ dom).heads, Bt slot rank f K r W, fun r s p Q => r.OnlyLeader s p Q ∧ Passed r W s ∧ ∀ v ∈ r.voters (s + 1), W.lone v (4 * s + 5), false⟩
/-- The level. -/
noncomputable abbrev lev (slot rank : B → Nat) (k c : Nat) (committee : Nat → Set V) (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload)) (r : Run V (Place onPayload)) (W : Mail V B) (q : Quick V (Place onPayload)) :
    Parts V (Place onPayload) := protocol slot rank k c committee (TodayEpbs.lim f K) r W q
/-- The same, with the blocks confirmed early among those on which a node holds locks. -/
noncomputable abbrev wid (slot rank : B → Nat) (k c : Nat) (committee : Nat → Set V) (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload)) (r : Run V (Place onPayload)) (W : Mail V B) (q : Quick V (Place onPayload)) :
    Parts V (Place onPayload) := wider k c committee (way slot rank f K r W) (TodayEpbs.lim f K) (TodayEpbs.domain r) q

section
variable (R : Runs k c committee slot rank r W f justified K honest q)
include R

/-- A run of this level, in the words of `Check/EpbsCore`. -/
theorem core : RunsOf (On slot rank f K r W (lev slot rank k c committee f K r W q).binds (lev slot rank k c committee f K r W q).vetoes (lev slot rank k c committee f K r W q).holds) (q.locked (lev slot rank k c committee f K r W q) r) slot rank r W f justified K honest := R.chain

/-- **The walk and the ballot of ePBS fit the proofs of optimistic confirmation.** -/
theorem works : (way slot rank f K r W).Works k c committee (TodayEpbs.lim f K) (TodayEpbs.domain r) q r where
  reads G := clearReads_of (size := ncards V) (hds := (Ct slot rank f K r W).heads) G.counts G.domain G.knows G.chain G.law
    (fun v s L S H ⟨X, hX, hw, _⟩ => ⟨forHead_root.symm.le.trans ((hX.2 (Or.inl rfl)).trans (walk_le hw)), fun Y hY => (hX.2 (Or.inr hY)).trans (walk_le hw)⟩)
    fun v s L S hS H hH C hC hL hr hin => by
      have hsub : S.resolved ⊆ S.all := by rcases hS with rfl | rfl; exacts [look_sub, view_sub]
      have hfit : ∀ x X, (x, X) ∈ S.resolved → X.Fits slot s := by rcases hS with rfl | rfl; exacts [look_fits (core R), view_fits (core R)]
      exact strong_takes (core R) (Strong.majority hsub G.chain.tree) hsub hfit hH hL hr hC hin
  votes G s w hw :=
    have ⟨H, hH, hp⟩ := voter_head G.chain hw
    ⟨H, hH, picks_up (fun Q hQ => (G.chain.onParent _ _ Q hQ.1).1) hp⟩
  passes G s C hlo w hw hC hr hin L hL H hH := by
    have hl := G.looked (show Backed _ (r.seen w s 5) from view_le G.chain hw) hlo
    refine strong_takes (core R) (strong_heavy view_sub G.chain.tree hl.1 hl.2) view_sub (view_fits (core R)) hH hL (Or.inr hr) hC ?_
    change (forHead (TodayEpbs.lim f K) (TodayEpbs.domain r) w s (4 * s + 5)).Fits C
    rwa [forHead_vote]
  leader s lo T p Q ho := by
    have h := T.chain
    have ht := h.tree
    obtain ⟨hl, hW, hlone⟩ := ho
    obtain ⟨hp, -⟩ := h.proposes s p Q (hl.1 ▸ rfl)
    obtain ⟨Z, hZ, hrZ, low, single, free⟩ := T.top hp
    have hlp := T.looked (show Backed (r.look p s 4 (4 * s + 4)).all (r.seen p s 4) from backed_of le_rfl) T.from'
    obtain ⟨place, hplace⟩ := T.rule.order (s + 1)
    suffices key : ∀ n, ∀ w ∈ r.voters (s + 1), place w = n → r.vote (s + 1) w = Q.block from fun w hw => key _ w hw rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rintro w hw rfl
    have hws := h.joined s hw
    obtain ⟨H, hH, hpk, hea⟩ := h.votes s w hw
    by_cases he : w ∈ r.early (s + 1)
    · obtain ⟨Q', hQ', hv⟩ := hea he
      rw [hv, hl.2 w hws hQ']
    have hlw := T.view_looked hws
    have st : ∀ X ∈ (wid slot rank k c committee f K r W q).binds r p s (r.look p s 4 (4 * s + 4)), X ≤ Z := fun X hX => low X (T.binds p hp X hX)
    have hsm := strong_or (Strong.majority look_sub ht) (strong_heavy look_sub ht hlp.1 hlp.2)
    have hsm' := strong_or (Strong.majority (view_sub (r := r) (b := Bt slot rank f K r W) (v := w) (s := s)) ht) (strong_heavy view_sub ht hlw.1 hlw.2)
    have r2 := low _ (T.root w (4 * s + 5) (by omega))
    have fr : ∀ v, ∀ d ≤ 1, ∀ D ∈ r.has v (4 * (s + 1) + d), Z ≤ D → D ∈ (TodayEpbs.lim f K v (4 * (s + 1) + d)).stop := fun v d hd D => free v _ (by omega) D
    have alike : Alike {D | Z ≤ D} (r.look p s 4 (4 * s + 4)) (r.view (Bt slot rank f K r W) w s) → Majority (ncards V) s (r.view (Bt slot rank f K r W) w s).resolved (r.view (Bt slot rank f K r W) w s).all Z ∨ Heavy (ncards V) committee s (r.view (Bt slot rank f K r W) w s) Z :=
      fun al => hZ.imp (al.majority fun _ h => h).1 fun h => h.alike al fun _ h => h
    obtain ⟨hrec, -, hZQ, -⟩ := sole_head (core R) T.good hl hW (hlone w hw) hws he hsm hsm' hZ alike single hrZ r2 fr st
    have cov : Q.parent ⋖ Q.block := T.rule.direct (s + 1) w Q (hrec ▸ rfl)
    refine sole_vote (core R) T.good hl hW (hlone w hw) hws he hsm hsm' hZ alike single hrZ r2 fr st cov (fun X hX => ?_) hH hpk
    rcases T.locks w hws X (by rw [Run.locks, used_view hws]; exact hX) with h3 | ⟨E, hE, h3⟩
    · exact (low X h3).trans (hZQ.trans cov.1.le)
    · obtain ⟨x, hx, h4, h5⟩ := T.early_voter hE (Nat.le_succ_of_le T.from')
      exact (h3.trans h4).trans (ih _ (hplace w hw E hE x hx h5) x hx rfl).le

/-- What the proofs start from, and that a finalized block rests on an earlier lock. The others are few from slot `lo` on. -/
theorem start_from {lo : Nat} (peopled : ∀ s, 0 < (committee s).ncard) (few : ∀ s ≥ lo, 2 * (r.others s).ncard < (committee s).ncard) : Given k c committee (way slot rank f K r W) (TodayEpbs.lim f K) (TodayEpbs.domain r) q r lo ∧
      ∀ v s t, t ≤ 4 * s + 2 → ∀ b ∈ r.has v t, ∀ h T, f.final b = some (h, T) → T = ⊥ ∨ ∃ u, ∃ i < s, ∃ X ∈ (wid slot rank k c committee f K r W q).holds r u i, T ≤ X :=
  given_of (way := way slot rank f K r W) (committee := committee) (dom := TodayEpbs.domain r) (k := k) (c := c) (q := q) (K := K) (f := f) R.chain.chain R.quick R.timed R.chain.finality R.chain.tied R.chain.enough (dom_ok (core R)) (lo := lo) peopled few
theorem start (few : Today.FewOthers committee r) : Given k c committee (way slot rank f K r W) (TodayEpbs.lim f K) (TodayEpbs.domain r) q r ∧
      ∀ v s t, t ≤ 4 * s + 2 → ∀ b ∈ r.has v t, ∀ h T, f.final b = some (h, T) → T = ⊥ ∨ ∃ u, ∃ i < s, ∃ X ∈ (wid slot rank k c committee f K r W q).holds r u i, T ≤ X :=
  start_from R (fun s => (Nat.zero_le _).trans_lt (few s)) fun s _ => few s

omit R in
/-- What binds a member of slot `s + 1` rests on a lock that it held before the vote of this slot, on its result of slot `s`, or on a block that it confirmed early in slot `s + 1`. -/
theorem member_from {v s S X} (hX : X ∈ memberLocks k c committee (TodayEpbs.lim f K) (lev slot rank k c committee f K r W q).ballot r q v (s + 1) S) :
    (∃ Y ∈ (wid slot rank k c committee f K r W q).holds r v s, X ≤ Y) ∨ r.Found s X ∨ Quickly q (s + 1) X := by
  classical
  obtain ⟨L, ⟨hL, hl⟩, rfl⟩ := hX
  obtain ⟨k1, k2, k3⟩ := kept_from (b := (lev slot rank k c committee f K r W q).ballot) (k := k) (c := c) (committee := committee) (Φ := TodayEpbs.lim f K) (q := q) (r := r) (v := v) (s := s)
  have low := (Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := TodayEpbs.lim f K)).1 v (s + 1) S
  rcases hL with (hL | hL) | hL
  · obtain ⟨M, hM, rfl⟩ := hL
    have h0 := (low M).1
    have hl : s + 1 ≤ M.last := (low M).2 ▸ hl
    rcases hM with (hM | hM) | hM
    · obtain ⟨N, hN, h1, -⟩ := k1 M hM
      obtain ⟨N', hN', h2, -⟩ := count_older N hN
      exact Or.inl ⟨_, way_stock_holds (Or.inl hN'), h0.trans (h1.trans h2)⟩
    · obtain ⟨N, hN, h1, -⟩ := k2 M hM
      obtain ⟨N', hN', h2, -⟩ := count_recent N hN
      exact Or.inl ⟨_, way_stock_holds (Or.inr hN'), h0.trans (h1.trans h2)⟩
    · obtain ⟨_, ⟨⟨N, hN, rfl⟩, -⟩, h1, h2⟩ := put_from hM
      have h3 : N.block ∈ {Y | ∃ T, r.result v s = some T ∧ Y ≤ T} := by
        have h2 : M.last = N.last := h2
        rcases hN with ⟨-, hN, h4⟩ | ⟨-, -, -, hN⟩
        · exact hN.2 s le_rfl (by omega)
        · exact hN.1.1.1
      obtain ⟨T, hT, h3⟩ := h3
      exact Or.inr (Or.inl ⟨v, T, hT, h0.trans (h1.trans ((highestUpTo_le _ _).trans h3))⟩)
  · obtain ⟨M, hM, h0, -⟩ := store_from hL
    obtain ⟨N, hN, h1, -⟩ := k3 M hM
    obtain ⟨w, hw, h2, -⟩ := count_new N hN
    exact Or.inr (Or.inr ⟨v, w, hw, h0.trans (h1.trans h2)⟩)
  · obtain ⟨M, hM, -⟩ := store_from hL
    exact hM.elim

/-- **In a good slot nothing binds a member beyond the block of a sole honest proposer.** -/
theorem member_low (few : Today.FewOthers committee r) {s p Q a} (hg : (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W).GoodFrom 0 (s + 1)) (hl : (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W).onlyLeader s p Q) (hQ : Q.block = ⟨a, .open⟩) :
    ∀ v S, ∀ X ∈ memberLocks k c committee (TodayEpbs.lim f K) (lev slot rank k c committee f K r W q).ballot r q v (s + 1) S, X ≤ ⟨a, .open⟩ := by
  intro v S X hX
  have := works R
  have G := (start R few).1
  have good : ∀ i ≤ s + 1, (q.outcome (wid slot rank k c committee f K r W q) r).good i := fun i hi => hg i (Nat.zero_le i) hi
  have T₀ := G.slot (s := s) fun i hi => good i (by omega)
  have T := G.slot good
  have all : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = ⟨a, .open⟩ := fun w hw => ((works R).leader s T₀.asRound p Q hl w hw).trans hQ
  have below : ∀ {X}, Carried (wid slot rank k c committee f K r W q) q r (s + 1) X → X ≤ ⟨a, .open⟩ := fun hX => have ⟨x, hx, h1⟩ := T.behind hX; h1.trans (all x hx).le
  rcases member_from hX with ⟨Y, hY, h1⟩ | h1 | h1
  · exact h1.trans (below (T.holds_carried (Nat.le_succ s) hY))
  · exact below (Or.inl (T.before s (Nat.lt_succ_self s) X (Or.inl h1)))
  · exact below (Or.inr h1)

/-- What all vote for in the slot of a sole honest proposer, if everybody follows the locks in this slot and in the one before. -/
theorem agreed_of {s lo p Q a} (T₀ : Round k c committee (way slot rank f K r W) (TodayEpbs.lim f K) (TodayEpbs.domain r) q r s lo) (T : Round k c committee (way slot rank f K r W) (TodayEpbs.lim f K) (TodayEpbs.domain r) q r (s + 1) lo)
    (hl : (way slot rank f K r W).leads r s p Q) (hQ : Q.block = ⟨a, .open⟩) : Agreed slot rank f K r W (lev slot rank k c committee f K r W q).binds (s + 1) a := by
  have := works R
  have h := T.chain
  have all : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = ⟨a, .open⟩ := fun w hw => ((works R).leader s T₀ p Q hl w hw).trans hQ
  have below : ∀ {X}, Carried (wid slot rank k c committee f K r W q) q r (s + 1) X → X ≤ ⟨a, .open⟩ := fun hX => have ⟨x, hx, h1⟩ := T.behind hX; h1.trans (all x hx).le
  obtain ⟨x, hx⟩ := T.counted.someone _ T.good.toOnTime
  refine ⟨T.good, ?_, all, fun v t ht => below (T.root v t (by omega)), fun v t ht hv => T.free v t ht _ hv fun X => below, fun v hv X hX => below (T.binds v hv X hX)⟩
  -- a voter got the proposal
  have hws := h.joined s hx
  have hr : Q ∈ r.received (s + 1) x := by
    by_cases he : x ∈ r.early (s + 1)
    · obtain ⟨-, -, -, hea⟩ := h.votes s x hx
      obtain ⟨Q', hQ', -⟩ := hea he
      exact hl.1.2 x hws hQ' ▸ hQ'
    · exact T₀.good.proposal (p, Q) (hl.1.1 ▸ rfl) x hws he ((T.toGiven.vote_root hx).trans ((all x hx).trans hQ.symm).le)
  have := (R.chain.placed.proposal (s + 1) x Q hr).1
  rwa [hQ] at this
theorem agreed (few : Today.FewOthers committee r) {s p Q a} (hg : (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W).GoodFrom 0 (s + 1)) (hl : (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W).onlyLeader s p Q) (hQ : Q.block = ⟨a, .open⟩) :
    Agreed slot rank f K r W (lev slot rank k c committee f K r W q).binds (s + 1) a := by
  have := works R
  have G := (start R few).1
  have good : ∀ i ≤ s + 1, (q.outcome (wid slot rank k c committee f K r W q) r).good i := fun i hi => hg i (Nat.zero_le i) hi
  exact agreed_of R (G.slot (s := s) fun i hi => good i (by omega)).asRound (G.slot good).asRound hl hQ

theorem payloadIn (few : Today.FewOthers committee r) : PayloadIn (lev slot rank k c committee f K r W q) r W (heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W) := by
  have := works R
  intro s p Q p' Q' a _ hg hl hl' hQ hready
  have h := R.chain.chain
  have hpaid := (agreed R few (fun i a b => hg i a (by omega)) hl hQ).payload (core R) hl'.1 hready
  obtain ⟨-, hlt, -⟩ := h.proposes (s + 1) p' Q' (hl'.1.1 ▸ rfl)
  refine ⟨hpaid, fun v hv => ?_⟩
  obtain ⟨⟨Z, hZ, h3⟩, h4⟩ := (start R few).1.live (s + 1) p' Q' ⟨fun i _ hi => hg i (Nat.zero_le i) (by omega), Nat.zero_le _, Or.inl rfl⟩ hl' trivial (s + 2) (by omega) (fun i _ hi => hg i (Nat.zero_le i) hi) v hv
  have hle : (⟨a, .paid⟩ : Place onPayload) ≤ Q'.block := hpaid.ge.trans hlt.le
  exact ⟨⟨Z, hZ, hle.trans h3⟩, fun X hX => one_down h.tree (h4 X hX) hle le_rfl⟩

omit R in
/-- What is asked of a sole proposer does not matter for an outage. -/
theorem plain_outage {o : Outcome V (Place onPayload)} {m e} (O : (heeding o r W).Outage k k m e) : o.Outage k k m e := ⟨O.before, O.last, O.short, O.binds, O.stayed⟩

theorem guarantees (few : Today.FewOthers committee r) : Guarantees f K (lev slot rank k c committee f K r W q) r k (frozen := True) (o := heeding (q.outcome (lev slot rank k c committee f K r W q) r) r W) := by
  have := works R
  obtain ⟨G, rests⟩ := start R few
  have key := fun off v s (S : Look V (Place onPayload)) => heads_on (core R) off (v := v) (s := s) (S := S) (L := (lev slot rank k c committee f K r W q).binds r v s S) (G.binds_fit v s S)
  exact ⟨G.safe.1, G.live, fun _ m e v s C O => G.survives.1 m e v s C (plain_outage O), fun _ m e v s C O => G.final rests m e v s C (plain_outage O), fun off fin v s S _ => (key off v s S).1 (G.binds_finite fin v s S) (G.binds_one v s S), fun off v s S H h => ((key off v s S).2 H h).imp_right fun h => ⟨trivial, h⟩⟩
end

/-- **All claims of the level hold.** -/
theorem claimed (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : Claims V B onPayload k c :=
  fun _ _ _ _ _ _ _ _ _ _ R few =>
    have := works R
    have G := (start R few).1
    ⟨guarantees R few, payloadIn R few, G.safe.2, G.quick_live, fun m e v s C O => G.survives.2 m e v s C (plain_outage O)⟩

/-- **And those of the payload committee.** -/
theorem memberClaimed (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : MemberClaims V B onPayload k c :=
  fun _ _ _ _ _ _ _ _ _ _ _ R few hM => ⟨fun s _ _ _ hg hl hQ => (agreed R few hg hl hQ).tells (core R) (member_low R few hg hl hQ) hM (Nat.succ_pos s),
    fun s p Q p' Q' a hg hl hl' hQ hW hhas => payloadIn R few s p Q p' Q' a (Nat.zero_le s) hg hl hl' hQ
      ((agreed R few (fun i a b => hg i a (by omega)) hl hQ).ready (core R) (member_low R few (fun i a b => hg i a (by omega)) hl hQ) hM (Nat.succ_pos s) (R.chain.chain.proposes (s + 1) p' Q' (hl'.1.1 ▸ rfl)).1 hW hhas)⟩

end Consensus.Layers.TodayEpbsQuick
end
