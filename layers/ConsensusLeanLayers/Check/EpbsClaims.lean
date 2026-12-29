module
public import ConsensusLeanLayers.Check.ChainFacts
public import ConsensusLeanLayers.Check.EpbsPayload
public import ConsensusLeanLayers.Combined.TodayEpbsMembers
public import ConsensusLeanLayers.Check.Fast
public import ConsensusLeanLayers.Check.Framed
public import ConsensusLeanLayers.Check.GiveUp
public import ConsensusLeanLayers.Check.Rest
public import ConsensusLeanLayers.Combined.TodayLocksGlue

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

/-- The level. -/
noncomputable abbrev lev (slot rank : B → Nat) (k c : Nat) (committee : Nat → Set V) (f : Record V (Place onPayload)) (K : V → Nat → Known (Place onPayload)) (r : Run V (Place onPayload))
    (W : Mail V B) : Parts V (Place onPayload) := protocol slot rank k c committee (lim f K) r W
/-! ## Locks -/

omit [Finite V] in
theorem binds_held {v s S X} (h : X ∈ (lev slot rank k c committee f K r W).binds r v s S) : ∃ Y ∈ (lev slot rank k c committee f K r W).holds r v s, X ≤ Y := by
  obtain ⟨_, ⟨L, hL, rfl⟩, rfl⟩ := h
  exact ⟨_, ⟨L, hL, rfl⟩, highestUpTo_le _ _⟩
theorem locks_ok : let Λ : Locks V (Place onPayload) := Today.locks (ncards V) committee k c
    Λ.writes.Sound k ∧ (Λ.within (lim f K)).Lowers ∧ Λ.writes.Covers k k :=
  have h := Today.locks_laws (V := V) (B := Place onPayload) chainWorks FastLocks.fastWorks FastLocks.addsUpWithin Paper.slowLocks_ok Paper.slowFair GiveUp.givingUpLowers GiveUp.givingUpKeeps (ncards V) committee k c (cards V)
  ⟨h.1, ⟨fun v s S L => ⟨highestUpTo_le _ _, (h.2.1.1 v s S L).2⟩, fun v s L => ⟨highestUpTo_le _ _, (h.2.1.2 v s L).2⟩⟩, h.2.2.1⟩

section
variable (R : Runs k c committee slot rank r W f justified K honest)
include R

theorem lawful : Lawful (lim f K) (lev slot rank k c committee f K r W) r :=
  fromFinality V (Place onPayload) f justified K _ r honest R.finality R.tied R.enough R.chain.stores fun _ _ ⟨_, hL, _⟩ => hL.elim
theorem counted : r.Counted (lev slot rank k c committee f K r W) := countingWorks V _ _ r (cards V) R.chain
/-- A block that no lock is against is on one chain with every root until the count. -/
theorem root_chain {s C} (hu : r.Uncontested (lev slot rank k c committee f K r W) (s + 1) C) (v) {t} (ht : t ≤ 4 * s + 6) : OneChain C (lim f K v t).root := by
  refine one_down (X := C) R.chain.tree ?_ le_rfl (R.chain.climbs v _ (4 * (s + 1) + 2) (by omega))
  rcases (lawful R).root v (s + 1) with h0 | ⟨u, t, h1, X, hX, h2⟩
  · exact Or.inr (h0.le.trans bot_le)
  · exact one_down R.chain.tree (hu u t h1 X hX) le_rfl h2

/-- **A head extends each place that has a majority**, if no lock is against the place and it fits the limits. -/
theorem takes {v s} {S : Look V (Place onPayload)} {C H : Place onPayload} (ht : S.time ≤ 4 * s + 6) (hsub : S.resolved ⊆ S.all) (hfit : ∀ x X, (x, X) ∈ S.resolved → X.Fits slot s) (hH : r.Head (lev slot rank k c committee f K r W) v s S H)
    (hu : r.Uncontested (lev slot rank k c committee f K r W) (s + 1) C) (hm : Majority (ncards V) s S.resolved S.all C)
    (hin : (forHead (lim f K) (domain r) v s S.time).Fits C) : C ≤ H := by
  refine head_takes R hsub hfit hH (fun X hX => ?_) ?_ hm.wins hin
  · obtain ⟨Y, hY, hXY⟩ := binds_held hX
    exact one_down R.chain.tree (hu v s (Nat.lt_succ_self s) Y hY) le_rfl hXY
  · exact root_chain R hu v ht

end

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
  refine takes R (S := r.view (lev slot rank k c committee f K r W).ballot w s) (Nat.le_succ _) view_sub (view_fits R) hH hu own ?_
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

/-- **A sole proposer and a voter find the same head**, for any locks that everybody follows. -/
theorem leader_walk {s p Q} (hs : r.Good (lev slot rank k c committee f K r W).toCount s) (hL : r.LocksFollowed (lev slot rank k c committee f K r W) s) (hl : r.OnlyLeader s p Q) (hW : Passed r W s)
    {w} (hlone : W.lone w (4 * s + 5)) (hws : w ∈ r.up s 5) (he : w ∉ r.early (s + 1)) : r.received (s + 1) w = {Q} ∧ Q.block ∈ (lev slot rank k c committee f K r W).enters w s ∧
      ∀ H, r.Head (lev slot rank k c committee f K r W) w s (r.view (lev slot rank k c committee f K r W).ballot w s) H → H = Q.parent := by
  obtain ⟨hlead, honly⟩ := hl
  obtain ⟨hp, -⟩ := R.chain.proposes s p Q (hlead ▸ rfl)
  have h := R.chain
  have hc := cards V
  have ht := h.tree
  have cn := counted R
  have law := lawful R
  have hk := R.tied.knows
  have fol : ∀ v t, t ≤ 4 * s + 6 → (r.outcome (lev slot rank k c committee f K r W)).AllVoteFor s (lim f K v t).root := fun v t ht x hx => by
    refine (h.climbs v t (4 * (s + 1) + 2) (by omega)).trans ?_
    rcases law.root v (s + 1) with h0 | ⟨u, t', h1, X, hX, h2⟩
    · exact h0.le.trans bot_le
    · exact h2.trans (hL u t' (by omega) X hX x hx)
  set S := r.look p s 4 (4 * s + 4) with hS
  have maj : ∀ {X}, (r.outcome (lev slot rank k c committee f K r W)).AllVoteFor s X → Majority (ncards V) s S.resolved S.all X := fun hX =>
    cn.all s _ hs.toOnTime hX p (h.before s 2 4 (by omega) hp) (4 * s + 4) (by omega) (fol p _ (by omega)) p 4 _ _ (resolved_mono h hp (by omega) (by omega) le_rfl) (backed_of le_rfl)
  have low : ∀ {v S X}, X ∈ (lev slot rank k c committee f K r W).binds r v s S → (r.outcome (lev slot rank k c committee f K r W)).AllVoteFor s X := fun hX x hx =>
    have ⟨Y, hY, h1⟩ := binds_held hX
    h1.trans (hL _ s le_rfl Y hY x hx)
  -- the highest place with a majority
  have finMaj : {C | Majority (ncards V) s S.resolved S.all C}.Finite := (hk.finite p S.time).subset fun C hC =>
    have ⟨_, _, hY, hCY⟩ := voter hc hC
    Walk.sees h hk (Or.inl rfl) hY hCY
  obtain ⟨M, hM, top⟩ := greatest finMaj ⟨_, maj (fol p (4 * s + 4) (by omega))⟩ fun C hC D hD => hC.wins.one look_sub hc ht hD.wins
  obtain ⟨x, Y, hY, hMY, -⟩ := hM.wins.supporter hc
  obtain ⟨h1, -, h2, h3, h4⟩ := sole_head R hs ⟨hlead, honly⟩ hW hlone hws he hM.wins
    (top (maj (fol p _ (by omega)))) (top (maj (fol w _ (by omega)))) (Ahead.of_free (Walk.sees h hk (Or.inl rfl) hY hMY) fun D hMD => ⟨fun hD => law.free p (s + 1) _ (by omega) D hD fun u t ht X hX => (top (maj (hL u t (by omega) X hX))).trans hMD,
      fun hD => law.free w (s + 1) _ (by omega) D hD fun u t ht X hX => (top (maj (hL u t (by omega) X hX))).trans hMD⟩)
    fun X hX => top (maj (low hX))
  exact ⟨h1, h2, fun H hH => h4 _ (fun X hX => (top (maj (low hX))).trans h3) H hH⟩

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
    · have hk := backTo_eq (GiveUp.tolerated_of_all (P := lev slot rank k c committee f K r W) (K := committee) (v := v) (cards V) h (few s (Nat.zero_le s)) hall)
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
    final_on (n := n + 2) R.finality (R.tied.toBacked (honest_votes R.enough)) h.climbs (lawful R)
      (fun u t ht X hX => (out few).2 m e v s C O hsm hC n (fun i a b => hn i a (by omega)) u t (by omega) X (Or.inl hX)) (by omega) hb hp
  have key := fun off v s (S : Look V (Place onPayload)) => heads_on R off (v := v) (s := s) (S := S) (L := (lev slot rank k c committee f K r W).binds r v s S) (by rintro _ ⟨_, ⟨L, _, rfl⟩, rfl⟩; exact pull_fits)
  exact ⟨safe, live, fun few => (out few).1, final, fun off fin v s S _ => (key off v s S).1 (locks_finite fin rest v s S) (tog v s S), fun off v s S H h2 => ((key off v s S).2 H h2).imp_right (And.imp_left fun h3 => ⟨trivial, h3⟩)⟩

omit R in
/-- What binds a member of slot `s + 1` rests on a lock that it held before the vote of this slot, or on its result of slot `s`. -/
theorem member_from {v s S X} (hX : X ∈ memberLocks k c committee (lim f K) (lev slot rank k c committee f K r W).ballot r v (s + 1) S) :
    (∃ Y ∈ (lev slot rank k c committee f K r W).holds r v s, X ≤ Y) ∨ r.Found s X := by
  have hm := (locks_ok (k := k) (c := c) (committee := committee) (f := f) (K := K)).2.1
  obtain ⟨_, ⟨L, ⟨hL, hl⟩, rfl⟩, rfl⟩ := hX
  have h0 := (hm.1 v (s + 1) S L).1
  obtain ⟨M, hM, h1, h2⟩ := stored_from hm L hL
  rcases hM with hM | hM
  · obtain ⟨N, hN, h3, -⟩ := next_from hm M hM
    exact Or.inl ⟨_, ⟨N, hN, rfl⟩, h0.trans (h1.trans h3)⟩
  · refine Or.inr ?_
    obtain ⟨T, hT, h3⟩ : ∃ T, r.result v s = some T ∧ M.block ≤ T := by
      rcases hM with ⟨-, hM, h4⟩ | ⟨-, -, -, hM⟩
      · exact hM.2 s le_rfl (by omega)
      · exact hM.1.1.1
    exact ⟨v, T, hT, h0.trans (h1.trans h3)⟩

/-- **In a good slot nothing binds a member beyond the block of a sole honest proposer.** -/
theorem member_low {s p Q a} (hg : (outcome (lev slot rank k c committee f K r W) r W).GoodFrom 0 (s + 1)) (hl : (outcome (lev slot rank k c committee f K r W) r W).onlyLeader s p Q) (hQ : Q.block = ⟨a, .open⟩) :
    ∀ v S, ∀ X ∈ memberLocks k c committee (lim f K) (lev slot rank k c committee f K r W).ballot r v (s + 1) S, X ≤ ⟨a, .open⟩ := by
  intro v S X hX
  have h := R.chain
  obtain ⟨-, rest, -⟩ := holds_each (lev slot rank k c committee f K r W).toCount (fun _ => (Today.locks (ncards V) committee k c).within (lim f K)) (lev slot rank k c committee f K r W).ballot r k (fun _ _ => True) (fun _ _ _ => trivial)
    h.tree (fun _ => (locks_ok (f := f) (K := K)).1) fun _ => (locks_ok (f := f) (K := K)).2.1
  have good : ∀ i < s + 1, r.Good (lev slot rank k c committee f K r W).toCount i := fun i hi => hg i (Nat.zero_le _) (by omega)
  have foll : ∀ t ≤ s + 1, r.LocksFollowed (lev slot rank k c committee f K r W) t := fun t ht u t' ht' X hX =>
    (facts R).bind h rest (fun i hi => hg i (Nat.zero_le _) (by omega)) ht' X (Or.inl hX)
  obtain ⟨x, hx⟩ := (counted R).someone _ (hg (s + 1) (Nat.zero_le _) le_rfl).toOnTime
  refine le_trans (?_ : X ≤ r.vote (s + 1) x) ((exact_vote R (hg s (Nat.zero_le _) (by omega)) (foll s (by omega)) hl x hx).trans hQ).le
  rcases member_from hX with ⟨Y, hY, h1⟩ | h1
  · exact h1.trans (foll (s + 1) le_rfl v s (Nat.le_succ s) Y hY x hx)
  · exact (facts R).follow h rest (s + 1) good s (Nat.lt_succ_self s) h1 x hx

/-- What all vote for in the slot of a sole honest proposer. -/
theorem agreed {s p Q a} (hg : (outcome (lev slot rank k c committee f K r W) r W).GoodFrom 0 (s + 1)) (hl : (outcome (lev slot rank k c committee f K r W) r W).onlyLeader s p Q) (hQ : Q.block = ⟨a, .open⟩) :
    Agreed slot rank f K r W (lev slot rank k c committee f K r W).binds (s + 1) a := by
  have h := R.chain
  obtain ⟨-, rest, -⟩ := holds_each (lev slot rank k c committee f K r W).toCount (fun _ => (Today.locks (ncards V) committee k c).within (lim f K)) (lev slot rank k c committee f K r W).ballot r k (fun _ _ => True) (fun _ _ _ => trivial)
    h.tree (fun _ => (locks_ok (f := f) (K := K)).1) fun _ => (locks_ok (f := f) (K := K)).2.1
  have foll : ∀ t ≤ s + 1, r.LocksFollowed (lev slot rank k c committee f K r W) t := fun t ht u t' ht' X hX =>
    (facts R).bind h rest (fun i hi => hg i (Nat.zero_le _) (by omega)) ht' X (Or.inl hX)
  have hs : r.Good (lev slot rank k c committee f K r W).toCount (s + 1) := hg (s + 1) (Nat.zero_le _) le_rfl
  obtain ⟨x, hx⟩ := (counted R).someone _ hs.toOnTime
  have all : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = ⟨a, .open⟩ := fun w hw => (exact_vote R (hg s (Nat.zero_le _) (by omega)) (foll s (by omega)) hl w hw).trans hQ
  have below : ∀ u, ∀ t ≤ s + 1, ∀ X ∈ (lev slot rank k c committee f K r W).holds r u t, X ≤ ⟨a, .open⟩ := fun u t ht X hX => (foll (s + 1) le_rfl u t ht X hX x hx).trans (all x hx).le
  exact ⟨hs, leader_slot R (hg s (Nat.zero_le _) (by omega)) (foll s (by omega)) hl hQ hx, all,
    fun v t ht => (h.climbs v _ (4 * (s + 1 + 1) + 2) (by omega)).trans (((facts R).roots (foll (s + 1) le_rfl) v x hx).trans (all x hx).le),
    fun v t ht hv => (lawful R).free v (s + 1 + 1) _ (by omega) _ hv fun u t ht X hX => below u t (by omega) X hX,
    fun v _ X hX => have ⟨Z, hZ, h3⟩ := binds_held hX; h3.trans (below v (s + 1) le_rfl Z hZ)⟩

theorem payloadIn : PayloadIn (lev slot rank k c committee f K r W) r W := by
  intro s p Q p' Q' a _ hg hl hl' hQ hready
  have h := R.chain
  have good : ∀ i ≤ s + 2, r.Good (lev slot rank k c committee f K r W).toCount i := fun i hi => hg i (Nat.zero_le _) hi
  have hpaid := (agreed R (fun i a b => hg i a (by omega)) hl hQ).payload R hl'.1 hready
  obtain ⟨-, hlt, -⟩ := h.proposes (s + 1) p' Q' (hl'.1.1 ▸ rfl)
  refine ⟨hpaid, fun v hv => ?_⟩
  obtain ⟨⟨Z, hZ, h3⟩, h4⟩ := (starts R).2 (s + 1) p' Q' ⟨fun i _ hi => good i (by omega), Nat.zero_le _, Or.inl rfl⟩ hl' trivial (s + 2) (by omega) (fun i _ hi => good i hi) v hv
  have hle : (⟨a, .paid⟩ : Place onPayload) ≤ Q'.block := hpaid.ge.trans hlt.le
  exact ⟨⟨Z, hZ, hle.trans h3⟩, fun X hX => one_down h.tree (h4 X hX) hle le_rfl⟩

end

theorem claimed (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : Claims V B onPayload k c :=
  fun _ _ _ _ _ _ _ _ _ R => ⟨guarantees R, payloadIn R⟩

end Consensus.Layers.TodayEpbs
end
