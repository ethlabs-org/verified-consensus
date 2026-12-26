module
public import ConsensusLeanTest.Layers.Check.ChainFacts
public import ConsensusLeanTest.Layers.Check.TodaySteps
public import ConsensusLeanTest.Layers.Check.TodayWeights

public section

/-! # The claims hold when nodes weigh a slot differently

Not part of the design and not measured. The claims follow from facts about votes and results
(`Check/ChainFacts`). To show them, each majority is read by the step of the node that needs it. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodaySteps
open Chain Finality Framed ValidatorSet Run

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {σ : Steps V} {sets : B → Set (V → Nat)} {committee : Nat → Set V} {rank : B → Nat}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V}

/-! ## One size that says when a slot is on time -/

/-- The voters outweigh the others under each step that plays a part. -/
@[expose] def Ahead (σ : Steps V) (r : Run V B) (s : Nat) : Prop := (σ.used r s).Nonempty ∧ ∀ e ∈ σ.used r s, σ.size e s (r.others s) < σ.size e s (r.voters s)

open Classical in
/-- A size that puts the voters before the others in just these slots. -/
@[expose] noncomputable def judge (σ : Steps V) (r : Run V B) (s : Nat) (A : Set V) : Nat := if Ahead σ r s ∧ A = r.voters s then 1 else 0

/-- The level with this size. No rule uses it. -/
noncomputable abbrev judged (σ : Steps V) (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (f : Record V B) (K : V → Nat → Known B) (r : Run V B) : Parts V B :=
  { lev σ k c committee rank f K r 0 with size := judge σ r }

omit [Finite V] in
theorem onTime_iff {s} : r.OnTime (judged σ k c committee rank f K r).toCount s ↔ Under σ rank (lim f K) r.domain r r.OnTime s := by
  have key : judge σ r s (r.others s) < judge σ r s (r.voters s) ↔ Ahead σ r s := by
    unfold judge
    by_cases h : Ahead σ r s
    · refine ⟨fun _ => h, fun _ => ?_⟩
      obtain ⟨⟨e, he⟩, h2⟩ := id h
      have hne : r.others s ≠ r.voters s := fun h3 => by have := h2 e he; rw [h3] at this; omega
      simp [h, hne]
    · simp [h]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := key.1 h3
    exact ⟨h4, fun e he => ⟨h1, h2, h5 e he⟩⟩
  · rintro ⟨⟨e, he⟩, h⟩
    exact ⟨(h e he).arrive, (h e he).blocks, key.2 ⟨⟨e, he⟩, fun i hi => (h i hi).majority⟩⟩

/-! ## The facts -/

section
variable (R : Runs σ k c committee rank sets r f justified K honest)
include R

omit [Finite V] in
theorem judged_follows : r.Follows (judged σ k c committee rank f K r) :=
  have h := R.chain
  ⟨h.tree, h.start, h.genuine, h.before, h.keeps, h.stores, h.roots, h.climbs, h.joined, h.results, h.asleep, h.onParent, h.votes, h.proposes⟩

/-- Counting by step `e`. -/
theorem counted (e : Nat) : r.Counted (lev σ k c committee rank f K r e) := countingWorks V B _ r (counts σ e) (follows_any R.chain)

/-- What one node finds in a good slot, and what another does, have a voter in common. -/
theorem met {s C D} (hs : (outcome σ k c committee rank (lim f K) r.domain r).good s) (hC : r.Found s C) (hD : r.Found s D) : OneChain C D := by
  obtain ⟨v, hC⟩ := hC
  obtain ⟨w, hD⟩ := hD
  obtain ⟨hv, hC⟩ := found_maj R hC
  obtain ⟨hw, hD⟩ := found_maj R hD
  have h := R.chain
  have hc := counts σ (σ.step v s (4 * s + 5))
  replace hC := hC _ (R.own s v hv)
  replace hD := hD _ (hs.2 w hw v (h.before s 5 6 (by omega) hv.1))
  have g := hs.1.2 _ (Or.inr ⟨v, h.before s 5 6 (by omega) hv.1, rfl⟩)
  -- early votes of one node reach the other in time
  have pass : ∀ {v w}, v ∈ r.awake s → w ∈ r.awake s → ∀ {x X}, (x, X) ∈ r.seen v s 2 → (x, X) ∈ r.seen w s 6 ∨ x ∈ votedTwice (r.seen w s 6) := fun {v w} hv hw {x X} hx =>
    have up := h.keeps s 6 le_rfl w hw 3 (by omega)
    ((g.relay 2 le_rfl (by omega) v (h.before s 2 6 (by omega) hv) w (h.before s 3 6 (by omega) hw) (by omega)).1 x X hx).imp (@up _) (@twice_mono V B _ _ up x)
  have sub : ∀ {v w C}, v ∈ r.awake s → w ∈ r.awake s → support (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C ⊆ heard (r.seen w s 6) := fun hv hw x ⟨⟨X, hX, _⟩, _⟩ =>
    (pass hv hw hX.1).elim (fun h => ⟨X, h⟩) fun ⟨Y, _, hY, _⟩ => ⟨Y, hY⟩
  obtain ⟨x, ⟨⟨X, hX, hCX⟩, -⟩, ⟨Y, hY, hDY⟩, one⟩ : (support (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C ∩ support (r.look w s 2 (4 * s + 6)).resolved (r.seen w s 6) D).Nonempty := by
    by_contra hn
    have a1 := hc.union s (support (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C) (support (r.look w s 2 (4 * s + 6)).resolved (r.seen w s 6) D)
    have a2 := hc.mono s _ _ (Set.union_subset (sub (C := C) hv.1 hv.1) (sub (C := D) hw.1 hv.1))
    have a3 := hc.mono s _ _ (Set.union_subset (sub (C := C) hv.1 hw.1) (sub (C := D) hw.1 hw.1))
    rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at a1
    unfold Majority at hC hD
    omega
  have hYw := h.keeps s 6 le_rfl w hw.1 2 (by omega) hY.1
  have e : X = Y := (pass hv.1 hw.1 hX.1).elim (fun h => one X Y h hYw) fun h => absurd one (fun one => once_iff.2 one h)
  exact h.tree _ _ Y (e ▸ hCX) hDY

/-- The head that all voters of the next slot have, if the votes of a slot are for `C`. -/
theorem all_maj {s C} (hs : Under σ rank (lim f K) r.domain r r.OnTime s) (hC : (r.outcome (lev σ k c committee rank f K r 0)).AllVoteFor s C) {w} (hw : w ∈ r.up s 5)
    (hle : (lim f K w (4 * s + 5)).root ≤ C) : Majority (σ.size (σ.step w s (4 * s + 5))) s (r.view twoProposals w s).resolved (r.view twoProposals w s).all C ∧ ∃ W ∈ r.has w (4 * s + 3), C ≤ W := by
  have h := follows_any (e' := σ.step w s (4 * s + 5)) R.chain
  have ht := hs.2 _ (Or.inr ⟨w, hw, rfl⟩)
  refine ⟨(counted R _).all s C ht hC w (h.before s 2 5 (by omega) hw) (4 * s + 5) (by omega) (fun x hx => hle.trans (hC x hx)) w 5 _ _
    ((resolved_mono h (h.before s 3 5 (by omega) hw) (by omega) (by omega) le_rfl).trans Set.subset_union_left) (view_le h hw), ?_⟩
  obtain ⟨x, hx⟩ := (counted R _).someone s ht
  exact ⟨_, h.stores w _ _ (by omega) (ht.blocks x hx w (h.before s 2 5 (by omega) hw) ((h.climbs w _ _ (by omega)).trans (hle.trans (hC x hx)))), hC x hx⟩

omit [Finite V] in
/-- A voter's vote extends its head. -/
theorem vote_up {s w} (hw : w ∈ r.voters (s + 1)) : ∃ H, r.Head (lev σ k c committee rank f K r 0) w s (r.view twoProposals w s) H ∧ H ≤ r.vote (s + 1) w :=
  have ⟨H, hH, hp, _⟩ := R.chain.votes s w hw
  ⟨H, hH, (TwoProposers.twoProposalsOk V B).1.up _ _ _ _ _ (fun Q hQ => (R.chain.onParent _ _ Q hQ.1).1) hp⟩

/-- **A walk by the step of a sole proposer ends where its proposal sits**, for any awake node and any locks that lie below those that it holds. The voters have
to outweigh the others by this step. -/
theorem leader_walk {s p Q} (hs : (outcome σ k c committee rank (lim f K) r.domain r).good s) (hL : r.LocksFollowed (lev σ k c committee rank f K r 0) s) (hl : r.OnlyLeader s p Q)
    (ahead : σ.size (σ.step p s (4 * s + 4)) s (r.others s) < σ.size (σ.step p s (4 * s + 4)) s (r.voters s)) {w} (hws : w ∈ r.up s 5) (he : w ∉ r.early (s + 1)) :
    r.received (s + 1) w = {Q} ∧ Q.block ∈ (lev σ k c committee rank f K r 0).enters w s ∧ ∀ L : Set B, (∀ X ∈ L, ∃ Y ∈ (lev σ k c committee rank f K r 0).holds r w s, X ≤ Y) →
      ∀ H ∈ (byWalkIn (σ.size (σ.step p s (4 * s + 4))) rank (lim f K) r.domain).heads w s L (r.view twoProposals w s), H = Q.parent := by
  obtain ⟨hlead, honly⟩ := hl
  have hb := (TwoProposers.twoProposalsOk V B).1
  obtain ⟨hp, hlt, hD, H, hH, hbd⟩ := R.chain.proposes s p Q (hlead ▸ rfl)
  rw [hD] at hH
  set e := σ.step p s (4 * s + 4)
  have h := follows_any (e' := e) R.chain
  obtain ⟨i, hi⟩ := hs.1.1
  have hg : r.Good (count σ rank (lim f K) r.domain e) s :=
    have g := hs.1.2 i hi
    ⟨⟨g.arrive, g.blocks, ahead⟩, g.relay, g.earlier, g.proposal⟩
  have cn := counted R e
  have law := lawful R
  have fol : ∀ v t, t ≤ 4 * s + 6 → (r.outcome (lev σ k c committee rank f K r 0)).AllVoteFor s (lim f K v t).root := fun v t ht x hx => by
    refine (h.climbs v t (4 * (s + 1) + 2) (by omega)).trans ?_
    rcases law.root v (s + 1) with h0 | ⟨u, t', h1, X, hX, h2⟩
    · exact h0.le.trans bot_le
    · exact h2.trans (hL u t' (by omega) X hX x hx)
  have maj : ∀ {X}, (r.outcome (lev σ k c committee rank f K r 0)).AllVoteFor s X → Majority (σ.size e) s (r.look p s 4 (4 * s + 4)).resolved (r.look p s 4 (4 * s + 4)).all X := fun hX =>
    cn.all s _ hg.toOnTime hX p (h.before s 2 4 (by omega) hp) (4 * s + 4) (by omega) (fol p _ (by omega)) p 4 _ _ (resolved_mono h hp (by omega) (by omega) le_rfl) (backed_of le_rfl)
  obtain ⟨x₀, hx₀⟩ := cn.someone s hg.toOnTime
  have clear : ∀ {X}, (r.outcome (lev σ k c committee rank f K r 0)).AllVoteFor s X → r.Uncontested (lev σ k c committee rank f K r 0) (s + 1) X := fun hX u t ht Y hY =>
    h.tree _ _ _ (hX x₀ hx₀) (hL u t (by omega) Y hY x₀ hx₀)
  have low : ∀ {v S X}, X ∈ (lev σ k c committee rank f K r 0).binds r v s S → (r.outcome (lev σ k c committee rank f K r 0)).AllVoteFor s X := fun hX x hx =>
    have ⟨Y, hY, h1⟩ := binds_held hX
    h1.trans (hL _ s le_rfl Y hY x hx)
  -- the voter's root is not against the proposal
  have hroot : (lim f K w (4 * s + 5)).root ≤ Q.parent := by
    have hC := fol w (4 * s + 5) (by omega)
    refine (takes R look_sub hH (clear hC) (maj hC) ?_).trans (hb.builds _ _ _ _ hbd)
    change (forHead (lim f K) r.domain p s (4 * s + 4)).Fits _
    rw [forHead_propose]
    obtain ⟨x, Y, hY, hCY⟩ := voter (counts σ e) (maj hC)
    have there : (lim f K w (4 * s + 5)).root ∈ r.has p (4 * s + 4) := Walk.sees h R.tied.knows (Or.inl rfl) hY hCY
    exact inside_univ (L := lim f K p (4 * s + 4)) ▸ law.stays p (s + 1) _ (by omega) _ le_rfl _ (Or.inl there) (clear hC) _ (fun _ _ _ _ => trivial) trivial fun _ _ _ _ _ _ => trivial
  have hrec : r.received (s + 1) w = {Q} := (honly w hws).antisymm (Set.singleton_subset_iff.2
    (hg.proposal (p, Q) (hlead ▸ rfl) w hws he (hroot.trans hlt.le)))
  have hview := leader_view h hb hg hp hD hws he hrec
  have walkp : H ∈ (byWalkIn (σ.size e) rank (lim f K) r.domain).heads p s ((lev σ k c committee rank f K r 0).binds r p s (r.look p s 4 (4 * s + 4))) (r.look p s 4 (4 * s + 4)) := hH
  have meet := fun L' hL' => agree_walk (counts σ e) (dom_ok R) R.tied.knows (cross_finite R) h hg.majority
    (fun v d hd D hD hall => law.free v (s + 1) _ (by omega) D hD fun u t ht X hX => hall X (hL u t (by omega) X hX)) p w hview
    (fun x hx => resolved_mono (t := 4 * s + 4) h hp (by omega) (by omega) le_rfl ⟨hg.arrive x hx p (h.before s 2 4 (by omega) hp), hg.blocks x hx p (h.before s 2 4 (by omega) hp) (fol p _ (by omega) x hx),
      (h.roots p _).le.trans (fol p _ (by omega) x hx)⟩) (maj (fol p _ (by omega))) (maj (fol w _ (by omega))) _ L' (fun X hX => maj (low hX)) hL' H walkp Q (hrec ▸ rfl)
    ((hb.builds _ _ _ _ hbd).trans hlt.le)
  refine ⟨hrec, (meet ∅ fun _ h => h.elim).1, fun L' hL' H' hH' => ?_⟩
  exact ((meet L' fun X hX => have ⟨Y, hY, hXY⟩ := hL' X hX; maj fun x hx => hXY.trans (hL w s le_rfl Y hY x hx)).2 H' hH').symm.trans hbd.symm

/-- **Voters that count as the proposer did vote for its proposal.** -/
theorem exact_vote {s p Q} (hs : (outcome σ k c committee rank (lim f K) r.domain r).good s) (hL : r.LocksFollowed (lev σ k c committee rank f K r 0) s)
    (hl : r.OnlyLeader s p Q ∧ ∀ v ∈ r.up s 5, σ.step v s (4 * s + 5) = σ.step p s (4 * s + 4)) : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block := by
  intro w hw
  have hws := R.chain.joined s hw
  obtain ⟨H, hH, hpk, hea⟩ := R.chain.votes s w hw
  -- who votes early votes for a proposal, and there is only this one
  by_cases he : w ∈ r.early (s + 1)
  · obtain ⟨Q', hQ', hv⟩ := hea he
    rw [hv, hl.1.2 w hws hQ']
  have hse := hl.2 w hws
  obtain ⟨hrec, hent, hsame⟩ := leader_walk R hs hL hl.1 (hs.1.2 _ (Or.inr ⟨w, hws, hse.symm⟩)).majority hws he
  have hhead : H ∈ (byWalkIn (σ.size (σ.step w s (4 * s + 5))) rank (lim f K) r.domain).heads w s ((lev σ k c committee rank f K r 0).binds r w s (r.view twoProposals w s)) (r.view twoProposals w s) := hH
  rw [hse] at hhead
  rcases hpk with ⟨Q', hQ', -, hv⟩ | ⟨hno, -⟩
  · rw [hv, hl.1.2 w hws hQ'.1]
  · exact absurd (hsame _ (fun _ => binds_held) H hhead).symm (hno Q ⟨hrec ▸ rfl, hent⟩)

theorem facts : Facts r (judged σ k c committee rank f K r) (outcome σ k c committee rank (lim f K) r.domain r).good (outcome σ k c committee rank (lim f K) r.domain r).onlyLeader (σ.counters r) where
  awake_up _ _ h := h.1
  onTime s hs := onTime_iff.2 ⟨hs.1.1, fun e he => (hs.1.2 e he).toOnTime⟩
  there s hs i hi x hx v hv hr := by
    have g := hs.1.2 _ (Or.inr ⟨v, hv, rfl⟩)
    have h := R.chain
    refine ⟨_, ?_, le_rfl⟩
    rcases hi.lt_or_eq with hi | rfl
    · exact g.earlier i hi x hx v (h.before s 3 5 (by omega) hv) ((h.climbs v _ _ (by omega)).trans hr)
    · exact h.stores v _ _ (by omega) (g.blocks x hx v (h.before i 2 5 (by omega) hv) ((h.climbs v _ _ (by omega)).trans hr))
  someone s hs := by
    obtain ⟨⟨e, he⟩, h⟩ := onTime_iff.1 hs
    exact (counted R e).someone s (h e he)
  voter s C hs := fun ⟨v, hC⟩ => by
    obtain ⟨hv, hm⟩ := found_maj R hC
    have hi := R.own s v hv
    exact (counted R _).voter s C ((onTime_iff.1 hs).2 _ (Or.inl ⟨v, hv, hi⟩)) v hv.1 (hm _ hi)
  met _ _ _ hs := met R hs
  fromLock := (lawful R).root
  outputs s v hv := by
    rcases e : r.result v s with _ | X
    · exact ⟨_, Or.inr ⟨e, hv.1, rfl⟩⟩
    · exact ⟨X, Or.inl e⟩
  output v s X hX := by
    rcases hX with hX | ⟨-, -, hX⟩
    · refine ⟨?_, fun C hC => Or.inl ⟨v, X, hX, hC⟩⟩
      have hv := awake_of R.chain hX
      obtain ⟨set, D, h1, h2, h3⟩ := (R.chain.results s v hv X).2 ⟨X, hX, le_rfl⟩
      obtain ⟨Y, hY, h4⟩ := (R.chain.results s v hv D).1 ⟨set, D, le_rfl, h2, h3⟩
      exact h2.trans (Option.some.inj (hX.symm.trans hY) ▸ h4)
    · cases hX; exact ⟨le_rfl, fun C hC => Or.inr hC⟩
  result s C hs hC hu v hv := by
    rcases root_chain R (t := 4 * s + 6) hu v le_rfl with hle | hle
    · exact Or.inr hle
    · refine Or.inl ((R.chain.results s v hv.1 C).1 ⟨hv.2, C, le_rfl, hle, fun i hi => ?_⟩)
      exact (counted R i).all s C ((onTime_iff.1 hs).2 i (Or.inl ⟨v, hv, hi⟩)) hC v (R.chain.before s 2 6 (by omega) hv.1) _ (by omega) (fun x hx => hle.trans (hC x hx)) v 6 _ _ le_rfl (backed_of le_rfl)
  next s C hs hC hu w hw hready := by
    obtain ⟨H, hH, hle⟩ := vote_up R hw
    have hws := R.chain.joined s hw
    refine le_trans ?_ hle
    rcases hC with ⟨v, hC⟩ | hC
    · exact stillHead σ sets committee rank r f justified K honest R s hs v C hC hu w hws hready H hH
    · exact voter_takes R hready hu hH fun hle => all_maj R ⟨hs.1.1, fun e he => (hs.1.2 e he).toOnTime⟩ hC hws hle
  bound s w hw := by
    obtain ⟨H, ⟨X, hX, hwalk, -⟩, hle⟩ := vote_up R hw
    refine ⟨?_, fun Y hY => (hX.2 (Or.inr ?_)).trans ((walk_le hwalk).trans hle)⟩
    · exact (forHead_root (Φ := lim f K) (dom := r.domain) (v := w) (s := s) (t := 4 * s + 5)).symm.le.trans ((hX.2 (Or.inl rfl)).trans ((walk_le hwalk).trans hle))
    · rw [Run.locks, used_view (R.chain.joined s hw)] at hY; exact hY
  exact _ _ _ hs hL hl := exact_vote R hs hL hl

/-! ## Outages -/

/-- A node has a block that its result extends. -/
theorem result_known {v i C} (h : ∃ X, r.result v i = some X ∧ C ≤ X) : C ∈ r.has v (4 * i + 2) := by
  obtain ⟨hv, hm⟩ := found_maj R h
  obtain ⟨x, Y, hY, hCY⟩ := voter (counts σ _) (hm _ (R.own i v hv))
  exact R.tied.knows.below _ _ Y hY.2.1 C hCY

/-- **What locks need to last**, if the others are few. -/
theorem lasting (few : FewOthers σ committee r) : r.Steady (judged σ k c committee rank f K r) k ∧ r.CoveredAwake (judged σ k c committee rank f K r) k k := by
  have F := facts R
  have h := judged_follows R
  obtain ⟨-, -, -, st, cov⟩ := holds_each (judged σ k c committee rank f K r).toCount (fun v => (locks σ k c committee v).within (lim f K)) twoProposals r k (fun v s => v ∈ r.up s 5) (fun _ _ => id)
    h.tree locks_sound locks_lower
  refine ⟨st k ?_, cov k k (fun v j n H X hX => ?_) fun v s C hu L hL => ?_⟩
  · rintro v j H L (⟨-, hX, -⟩ | ⟨-, -, -, hg⟩) -
    · -- a slow lock rests on a slot that was on time
      refine ⟨fun a C hall ⟨i, h1, h2, h3, hg⟩ hu => ?_, fun ⟨i, h1, h2, hg⟩ _ => ?_⟩
      · obtain ⟨X, hR, hXR⟩ := hX.2 i h2 h3
        have hR : r.result v i = some X := hR
        obtain ⟨x, hx, h4⟩ := F.voter i _ hg ⟨v, X, hR, hXR⟩
        exact h.tree _ _ _ (hall i h1 h2 x hx) h4
      · obtain ⟨X, hR, hXR⟩ := hX.2 i h1 h2
        obtain ⟨x, hx, h3⟩ := F.voter i _ hg ⟨v, X, hR, hXR⟩
        exact Or.inr ⟨i, h1, x, hx, h3⟩
    · -- one of the voters supports a fast lock
      obtain ⟨X, hR, hXR⟩ := (hg.1.1 _ ⟨Nat.le_succ _, Nat.le_succ _⟩).1
      obtain ⟨hv, -⟩ := found_maj R ⟨X, hR, hXR⟩
      have hi := R.own j v hv
      have hs := (hg.1.1 _ hi).2
      obtain ⟨x, hx, hLx⟩ : ∃ x ∈ r.voters j, L.block ≤ r.vote j x := by
        by_contra hn
        have h1 := (counts σ (σ.step v j (4 * j + 5))).mono j (support (r.look v j 2 (4 * j + 6)).resolved (r.seen v j 6) L.block) (r.others j) fun x ⟨⟨Y, hY, hXY⟩, _⟩ =>
          have ⟨h3, h4⟩ := h.genuine v j 2 x Y hY.1
          h3.resolve_left fun hv => hn ⟨x, hv, hXY.trans (h4 hv).le⟩
        have h2 := few j _ (Or.inl ⟨v, hv, hi⟩)
        replace hs : σ.size (σ.step v j (4 * j + 5)) j (committee j) ≤ 2 * σ.size (σ.step v j (4 * j + 5)) j (support (r.look v j 2 (4 * j + 6)).resolved (r.seen v j 6) L.block) := hs
        omega
      exact ⟨fun a C hall ⟨i, h1, h2, _⟩ _ => h.tree _ _ _ (hall j (by omega) le_rfl x hx) hLx, fun _ _ => Or.inr ⟨j, le_rfl, x, hx, hLx⟩⟩
  · exact ⟨⟨"slow", X, j + k⟩, Or.inl ⟨rfl, hX, rfl⟩, rfl, le_rfl⟩
  · subst hL
    have fits : ∀ t ≤ 4 * s + 6, ∀ i, 4 * i + 2 ≤ t → (∃ X, r.result v i = some X ∧ L.block ≤ X) → (lim f K v t).Fits L.block := fun t ht i hi hX =>
      inside_univ (L := lim f K v t) ▸ (lawful R).stays v (s + 1) t (by omega) (4 * i + 2) hi L.block (Or.inl (result_known R hX)) hu _ (fun _ _ _ _ => trivial) trivial fun _ _ _ _ _ _ => trivial
    refine ⟨fun ⟨i, hi, hX⟩ hall hv => ?_, fun ⟨i, hi, hX⟩ => ?_⟩
    · have hk := locksStand (k := k) (c := c) σ committee rank r (lim f K) r.domain R.chain s v (few s _ (Or.inr ⟨v, hv, rfl⟩)) L hall
      exact pull_eq (fits (4 * s + 5) (by omega) i (by omega) hX) hk.ge
    · exact pull_eq (fits (4 * s + 6) le_rfl i (by omega) hX) le_rfl
end

/-- **The claims from the facts**, whatever makes a slot `good`, and whatever `leads` asks of a proposer. -/
theorem claims_of (R : Runs σ k c committee rank sets r f justified K honest) {good : Nat → Prop} {leads : Nat → V → Proposal V B → Prop}
    (F : Facts r (judged σ k c committee rank f K r) good leads (σ.counters r)) :
    Guarantees f K (lev σ k c committee rank f K r 0) r k (outages := FewOthers σ committee r) (frozen := True) (few := TodayWeights.Overlap f sets ∧ TodayWeights.FewOffend f sets)
      (o := { outcome σ k c committee rank (lim f K) r.domain r with good := good, onlyLeader := leads }) := by
  have h := judged_follows R
  have rest : r.Resting (judged σ k c committee rank f K r) := resting (σ := σ) (k := k) (c := c) (committee := committee) (rank := rank) (Φ := lim f K) (dom := r.domain) 0 h.tree
  have eo : ({ outcome σ k c committee rank (lim f K) r.domain r with good := good, onlyLeader := leads } : Outcome V B) =
      Facts.out r (judged σ k c committee rank f K r) good leads (σ.counters r) := by
    have : (outcome σ k c committee rank (lim f K) r.domain r).onTime = r.OnTime (judged σ k c committee rank f K r).toCount := funext fun s => propext onTime_iff.symm
    unfold Facts.out Run.outcome
    rw [← this]; rfl
  obtain ⟨safe, live⟩ := F.start (life := k) h rest
  have out := fun few => have ⟨h1, h2⟩ := lasting R few; F.outage h le_rfl h1 h2
  have tog := (holds_each (judged σ k c committee rank f K r).toCount (fun v => (locks σ k c committee v).within (lim f K)) twoProposals r k (fun _ _ => True) (fun _ _ _ => trivial) h.tree locks_sound locks_lower).1
  have hq := TodayWeights.needs_honest Weights.weightsCount R.enough
  refine limitsWork.finish (size := fun v s t => σ.size (σ.step v s t)) R.ranks (fun _ _ _ _ => rfl) (fun _ => trivial) (cross_finite R)
    (fun few => rootStays V B f justified K _ r honest _ R.finality R.tied fun b b' i T T' =>
      TodayWeights.no_dispute Weights.weightsCount TodayWeights.firstDispute R.finality few.1 few.2 (i + 1) i (Nat.lt_succ_self i) b b' T T') ?_ (fun _ => tog)
    (fun fin => locks_finite fin rest) (fun _ _ => id) (eo ▸ safe) (eo ▸ live) (fun few => eo ▸ (out few).1) fun few m e v s C O hsm hC n hn u t ht b hb p hp => ?_
  · rintro v s S _ ⟨_, ⟨L, _, rfl⟩, rfl⟩
    exact pull_fits
  · rw [eo] at O hC hn
    exact final_on (n := n + 2) R.finality R.tied hq R.chain.climbs (lawful R) (fun u t ht X hX => (out few).2 m e v s C O hsm hC n (fun i a b => hn i a (by omega)) u t (by omega) X (Or.inl hX)) (by omega) hb hp

theorem claimed : Claims V B k c := fun _ _ _ _ _ _ _ _ _ R => claims_of R (facts R)

end Consensus.Layers.TodaySteps
end
