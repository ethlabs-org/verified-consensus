module
public import ConsensusLeanLayers.Check.TodayCallsRun
public import ConsensusLeanLayers.Check.Nodes

@[expose] public section

/-! # A check of the step from nodes: the rules, the outcome, and what nodes know

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.TodayCalls

open Chain Finality Framed Node

variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {x : Text V B} {r : Run (goldilocks k c committee x)}

/-- The parts of the chain. -/
noncomputable abbrev Pp (k c : Nat) (committee : Nat → Set V) (x : Text V B) (r : Run (goldilocks k c committee x)) : Chain.Parts V B :=
  Today.goldilocks k c committee x.rank (lim r) r.paper.domain

theorem awake_eq {P : Parts V B} {r : Run P} (s : Nat) : r.paper.awake s = r.upTo s 6 := Set.ext fun _ => up_upTo (by omega)

/-! ### Heads -/

/-- What binds a vote. -/
theorem vote_binds (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.paper.up s 5) :
    (goldilocks k c committee x).keeper.binds (r.voting v s).locks s = (Pp k c committee x r).binds r.paper v s (r.paper.view twoProposals v s) := by
  have K := kept h v s
  have e := (settled_lk h hu).1
  change Lock.block '' LockState.before (r.voting v s).locks s = Lock.block '' (_ '' (Lk k c committee r).held v (did r v) s)
  rw [← K.held]
  congr 1
  ext L
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    rw [e] at h2
    obtain ⟨L', h4, h5, rfl⟩ := h2
    exact ⟨L', ⟨i, h1, h4, h5⟩, rfl⟩
  · rintro ⟨L', ⟨i, h1, h4, h5⟩, rfl⟩
    exact ⟨i, h1, by rw [e]; exact ⟨L', h4, h5, rfl⟩, h5⟩

theorem vote_limits {P : Parts V B} {r : Run P} (h : r.Follows) (v : V) (s : Nat) : (r.voting v s).limits.inside ((r.voting v s).domain s) = forHead (lim r) r.paper.domain v s (4 * s + 5) := by
  rw [forHead_vote, domain_eq h, lim_vote]

/-- **A voter's head** is that of the chain. -/
theorem vote_head (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.paper.up s 5) {H : B} :
    (r.voting v s).IsVoteHead s H ↔ r.paper.Head (Pp k c committee x r) v s (r.paper.view twoProposals v s) H := by
  unfold State.IsVoteHead State.IsHead
  rw [vote_limits h, vote_binds h hu, view_eq h hu]
  exact Iff.rfl

/-- **A proposer's head** is that of the chain. -/
theorem propose_head (h : r.Follows) {p : V} {s : Nat} (hu : p ∈ r.upTo s 4) {Q : Proposal V B} (hQ : (r.state p (4 * s + 4)).MayPropose s Q) :
    Q.votes = r.paper.look p s 4 (4 * s + 4) ∧ Q.parent < Q.block ∧ r.paper.Head (Pp k c committee x r) p s Q.votes Q.parent := by
  obtain ⟨-, -, h2, h1, h3⟩ := hQ
  have hv : Q.votes = r.paper.look p s 4 (4 * s + 4) := h1.trans (had_look p (by omega) (by omega) (.refl _ _) (.refl _ _) (at_id (by omega)))
  refine ⟨hv, h2, ?_⟩
  have e : (r.state p (4 * s + 4)).locks = lk r p (4 * s + 2) := (still_wait p s).2 hu
  have el : (r.state p (4 * s + 4)).limits = lim r p (4 * s + 4) := (lim_id (by omega)).symm
  have ht : Q.votes.time = 4 * s + 4 := by rw [hv]; rfl
  dsimp only at h3
  rw [e, el] at h3
  have eb : (goldilocks k c committee x).keeper.binds ((goldilocks k c committee x).keeper.move (lk r p (4 * s + 2)) (lim r p (4 * s + 4)) s Q.votes) s =
      (Pp k c committee x r).binds r.paper p s Q.votes := by
    change Lock.block '' LockState.before _ s = Lock.block '' (_ '' (Lk k c committee r).held p (did r p) s)
    rw [← (kept h p s).held]
    congr 1
    ext L
    constructor
    · rintro ⟨i, h4, ⟨L', h5, h6, h7⟩, -⟩
      refine ⟨L', ⟨i, h4, h5, h6⟩, ?_⟩
      change (lim r p Q.votes.time).pull L' _ = _
      rw [ht]; exact h7.symm
    · rintro ⟨L', ⟨i, h4, h5, h6⟩, rfl⟩
      refine ⟨i, h4, ⟨L', h5, h6, ?_⟩, h6⟩
      change (lim r p Q.votes.time).pull L' _ = _
      rw [ht]
      rfl
  rw [eb] at h3
  have ef : lim r p (4 * s + 4) = forHead (lim r) r.paper.domain p s Q.votes.time := by rw [ht, forHead_propose]
  rw [ef] at h3
  exact h3

/-- A node has one head at most. -/
theorem head_unique {v : V} {s : Nat} {S : Look V B} {H H' : B} (h : r.paper.Head (Pp k c committee x r) v s S H) (h' : r.paper.Head (Pp k c committee x r) v s S H') : H = H' := by
  obtain ⟨X, h1, h2, h3⟩ := h
  obtain ⟨X', h1', h2', h3'⟩ := h'
  obtain rfl := h1.unique h1'
  exact ends_unique h2 h2' h3 h3' (fun _ _ => rfl) fun _ _ _ => Iff.rfl

/-! ### Results and the output -/

open Classical in
theorem result_eq (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s 6) : r.paper.result v s = (r.state v (4 * s + 6)).result ∧
    let found := {D | (lim r v (4 * s + 6)).root ≤ D ∧ Majority (fun _ A => A.ncard) s (r.paper.look v s 2 (4 * s + 6)).resolved (r.paper.seen v s 6) D}
    r.paper.result v s = if h : ∃ R, IsGreatest found R then some h.choose else none := by
  have e0 : r.paper.result v s = (r.state v (4 * s + 6)).result := ite_eq_left hu
  refine ⟨e0, ?_⟩
  obtain ⟨m, h1, h2, h3⟩ := count_step h hu
  obtain ⟨-, -, -, r4, -⟩ := h1.reads
  obtain ⟨b1, b2⟩ := count_reads hu
  have a1 : m.had s 2 (4 * s + 6) = r.paper.look v s 2 (4 * s + 6) := (r4 _ _ _).symm.trans b1
  have a2 : by' (m.votes s) (4 * s + 6) = r.paper.seen v s 6 := by rw [← b2, h1.1]
  have a3 : m.known.root = (lim r v (4 * s + 6)).root := by
    rw [lim_id (r := r) (t := 4 * s + 6) (by omega)]
    exact (congrArg Known.root h1.2.1).symm
  dsimp only
  rw [e0, h3, ← a1, ← a2, ← a3]
  rfl

/-- With a result a node trims its locks, those that it had and new ones. -/
theorem count_locks (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s 6) (hr : r.paper.result v s ≠ none) :
    ∃ W : Set (Nat × Lock B), (∀ y ∈ W, y.1 = s) ∧ (lk r v (4 * s + 6)).locks =
      (fun y : Nat × Lock B => (y.1, (lim r v (4 * s + 6)).pull y.2 y.2)) '' ({y ∈ (lk r v (4 * s + 5)).locks | s < y.2.last} ∪ W) := by
  refine ⟨{y | y.1 = s ∧ y.2 ∈ (Today.locks (fun _ A => A.ncard) committee k c).writes s ((lk r v (4 * s + 5)).past s (r.paper.notes v s))
    {L | ∃ i < s, (i, L) ∈ (fun y : Nat × Lock B => (y.1, (lim r v (4 * s + 6)).pull y.2 y.2)) '' {y ∈ (lk r v (4 * s + 5)).locks | s < y.2.last}}}, fun y hy => hy.1, ?_⟩
  rw [count_lk h hu]
  exact ite_eq_right hr

/-- The locks that stop what a node outputs are those of the chain, if it has a result. -/
theorem count_binds (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s 6) (hr : r.paper.result v s ≠ none) :
    (goldilocks k c committee x).keeper.binds (r.state v (4 * s + 6)).locks s = (Pp k c committee x r).vetoes r.paper v s := by
  obtain ⟨o5, b5⟩ := next_lk h (kept h v s)
  have hset : v ∈ r.paper.up s 5 := Or.inl (upTo_mono (by omega) hu)
  have en : (Lk k c committee r).next v (did r v) s ((Lk k c committee r).held v (did r v) s) = (Lk k c committee r).moved v s ((did r v).used s) ((Lk k c committee r).held v (did r v) s) := by
    classical
    unfold Locks.next; exact ite_eq_left (show (did r v).settles s from hset)
  obtain ⟨W, hW, e6⟩ := count_locks h hu hr
  change Lock.block '' (lk r v (4 * s + 6)).before s = Lock.block '' ((Lk k c committee r).trims v s '' (Lk k c committee r).moved v s ((did r v).used s) ((Lk k c committee r).held v (did r v) s))
  rw [← en, ← b5]
  congr 1
  ext L
  unfold LockState.before
  rw [e6]
  constructor
  · rintro ⟨i, h1, ⟨⟨j, L'⟩, h2 | h2, h3⟩, h4⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact ⟨L', ⟨j, h1, h2.1, h2.2⟩, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact absurd (hW _ h2) h1.ne
  · rintro ⟨L', ⟨i, h1, h2, h3⟩, rfl⟩
    exact ⟨i, h1, ⟨(i, L'), Or.inl ⟨h2, h3⟩, rfl⟩, h3⟩

theorem confirms_iff (h : r.Follows) (ht : Tree B) {v : V} {s : Nat} {C : B} : r.outcome.confirms v s C ↔ r.paper.Confirms (Pp k c committee x r) v s C := by
  have root : ∀ {v}, (r.state v (4 * s + 6)).known.root = (lim r v (4 * s + 6)).root := fun {v} => by
    rw [lim_id (r := r) (t := 4 * s + 6) (by omega)]; rfl
  constructor
  · rintro ⟨hu, ⟨R, hR, h1, h2⟩ | ⟨h0, h1⟩⟩
    · have e := (result_eq h hu).1
      refine ⟨⟨R, Or.inl (e.trans hR), h1⟩, fun X hX => h2 X ?_⟩
      rw [count_binds h hu (by rw [e, hR]; exact Option.some_ne_none R)]
      exact hX
    · rw [root] at h1
      refine ⟨⟨_, Or.inr ⟨(result_eq h hu).1.trans h0, by rw [awake_eq]; exact hu, rfl⟩, h1⟩, ?_⟩
      rintro _ ⟨_, ⟨L, _, rfl⟩, rfl⟩
      rcases pull_fits (l := lim r v (4 * s + 6)) (L := L) (L' := L) with h2 | h2
      · exact Or.inl (h1.trans h2.1)
      · exact ht _ _ _ h1 h2
  · rintro ⟨⟨R, hR | ⟨h0, hu, hR⟩, h1⟩, h2⟩
    · have hu : v ∈ r.upTo s 6 := by
        by_contra hv
        exact Option.some_ne_none R (hR.symm.trans (ite_eq_right hv))
      have e := (result_eq h hu).1
      refine ⟨hu, Or.inl ⟨R, e.symm.trans hR, h1, fun X hX => h2 X ?_⟩⟩
      rw [← count_binds h hu (by rw [hR]; exact Option.some_ne_none R)]
      exact hX
    · have hR : some (lim r v (4 * s + 6)).root = some R := hR
      obtain rfl := Option.some.inj hR
      rw [awake_eq] at hu
      exact ⟨hu, Or.inr ⟨(result_eq h hu).1.symm.trans h0, root ▸ h1⟩⟩

/-! ### The rules -/

theorem from_blocks {P : Parts V B} {r : Run P} {v : V} {T : Nat} {n : State P} (hf : Fine T (Calls r v) n) {b : B} (hb : b ∈ n.known.chains) : b = ⊥ ∨ ∃ τ ≤ T, r.own v τ = some b ∨ .block b ∈ r.calls v τ := by
  obtain ⟨h1, h2⟩ := hf.came b hb
  refine h2.imp_right fun ⟨t, ht, hc⟩ => ?_
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨a, ha, e⟩ := List.mem_map.1 hc
    obtain rfl := Call.block.inj e
    exact ⟨t, by omega, Or.inl (Option.mem_toList.1 ha)⟩
  · exact ⟨t + 1, by omega, Or.inr hc⟩
theorem from_calls {P : Parts V B} {r : Run P} {v : V} {t s : Nat} {y : V} {X : B} (h : Calls r v t (.vote s y X)) : .vote s y X ∈ r.calls v t := by
  obtain ⟨t', rfl, hc⟩ := h
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨a, _, e⟩ := List.mem_map.1 hc; cases e
  · exact hc

theorem seen_mono {P : Parts V B} {r : Run P} (h : r.Follows) {v : V} {s d d' : Nat} (hd : d ≤ d') (h6 : d' ≤ 6) (hv : v ∈ r.paper.up s d') : r.paper.seen v s d ⊆ r.paper.seen v s d' := by
  rcases hd.eq_or_lt with rfl | hd
  · exact subset_rfl
  rw [seen_eq v (by omega), seen_eq v h6]
  suffices hs : (r.at v (4 * s + d)).votes s ⊆ (r.at v (4 * s + d')).votes s from fun y ⟨a, ha⟩ => ⟨a, hs ha⟩
  have hv' : 5 < d' → v ∈ r.upTo s d' := fun h5 => (up_upTo (by omega)).1 hv
  -- from the state at the end of a delay
  have s1 : (r.state v (4 * s + d)).votes s ⊆ (r.at v (4 * s + d')).votes s := by
    by_cases h5 : d' = 5
    · subst h5
      rw [at_vote]
      exact ((to_vote h v (by omega)).2 hv).keeps s
    · have hu := (up_upTo h5).1 hv
      by_cases h1 : d' = 1
      · subst h1
        obtain rfl : d = 0 := by omega
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · rw [show r.at v (4 * 0 + 1) = r.state v 1 from ite_eq_right (by omega)]
          exact ((later_state v (by omega)).2 fun τ a b => hu.2 τ (by omega) (by omega)).keeps 0
        · obtain ⟨q, rfl⟩ : ∃ q, s = q + 1 := ⟨s - 1, by omega⟩
          rw [show 4 * (q + 1) + 1 = 4 * q + 5 by omega, at_vote, show 4 * (q + 1) + 0 = 4 * q + 4 by omega]
          have nr : .restart ∉ r.calls v (4 * q + 5) := hu.2 _ (by omega) (by omega)
          rcases voting_cases (r := r) v q with ⟨i, -, -, -, e, -⟩ | ⟨-, e, -⟩ <;> rw [e]
          · exact ((later_within v (4 * q + 4) (Nat.zero_le (i + 1))).2 fun l _ _ => no_restart nr).keeps _
          · exact ((later_state v (by omega)).2 fun τ a b => by rwa [show τ = 4 * q + 5 by omega]).keeps _
      · rw [show r.at v (4 * s + d') = r.state v (4 * s + d') from at_id (by omega)]
        exact ((later_state v (by omega)).2 fun τ a b => hu.2 τ (by omega) (by omega)).keeps s
  by_cases h1 : (4 * s + d) % 4 = 1 ∧ 5 ≤ 4 * s + d
  swap
  · rw [show r.at v (4 * s + d) = r.state v (4 * s + d) from ite_eq_right h1]; exact s1
  obtain ⟨q, hq⟩ : ∃ q, 4 * s + d = 4 * q + 5 := ⟨(4 * s + d) / 4 - 1, by omega⟩
  refine Set.Subset.trans ?_ s1
  rw [hq, at_vote]
  refine ((voting_later h v q).2.2.2 ?_).keeps s
  rw [← hq]
  by_cases h5 : d' = 5
  · subst h5; exact (up_five h hv).2 _ (by omega) (by omega)
  · exact ((up_upTo h5).1 hv).2 _ (by omega) (by omega)

theorem open_eq (h : r.Follows) (v : V) (s : Nat) : (r.voting v s).open' s = r.paper.open (Pp k c committee x r) v s := by
  change {Q : Proposal V B | Q ∈ _ ∧ Q.block ∈ _} = {Q : Proposal V B | Q ∈ _ ∧ Q.block ∈ (forHead (lim r) r.paper.domain v s (4 * s + 5)).cross}
  rw [vote_limits h]; rfl

theorem follows [Finite V] {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) : r.paper.Follows (Pp k c committee x r) where
  tree := hx.rules.tree
  start := h.start
  genuine := fun v s d y X ⟨a, h1, h2⟩ => h.genuine v a s y X (late_at v _ s _ h2) h1 (from_calls ((at_fine v (4 * s + d)).votes s _ h2).2)
  before := fun s d d' hd v hv => up_before h hd hv
  keeps := fun s d' h6 v hv d hd => seen_mono h hd h6 hv
  stores := fun v t t' ht => (at_later h v ht).2.1
  roots := fun _ _ => rfl
  climbs := fun v t t' ht => (at_later h v ht).2.2
  joined := fun s v hv => (h.votes s v hv).1
  results := by
    classical
    intro s v hv C
    rw [awake_eq] at hv
    obtain ⟨-, e⟩ := result_eq h hv
    dsimp only at e
    rw [e]
    have hsub : (r.paper.look v s 2 (4 * s + 6)).resolved ⊆ r.paper.seen v s 6 := fun y hy => seen_mono h (by omega) le_rfl (Or.inl hv) hy.1
    constructor
    · rintro ⟨D, h1, h2, h3⟩
      obtain ⟨R, hR⟩ := Node.greatest (Paper.numbersCount V) hx.rules.tree (fun X => hx.finite X) hsub h3
      have hex : ∃ R, IsGreatest {D | (lim r v (4 * s + 6)).root ≤ D ∧ Majority (fun _ A => A.ncard) s (r.paper.look v s 2 (4 * s + 6)).resolved (r.paper.seen v s 6) D} R :=
        ⟨R, ⟨h2.trans (hR.2 h3), hR.1⟩, fun E hE => hR.2 hE.2⟩
      exact ⟨_, dite_eq_left hex, h1.trans (hex.choose_spec.2 ⟨h2, h3⟩)⟩
    · rintro ⟨R, hR, h1⟩
      split at hR
      · rename_i hex
        obtain rfl := Option.some.inj hR
        exact ⟨_, h1, hex.choose_spec.1.1, hex.choose_spec.1.2⟩
      · exact absurd hR.symm (Option.some_ne_none R)
  asleep := fun s v hv => ite_eq_right (awake_eq (r := r) s ▸ hv)
  onParent := by
    rintro (_ | s) v Q hQ
    · exact hQ.elim
    obtain ⟨b, ⟨h1, -, h2⟩, rfl⟩ := hQ
    have hb : b ≠ ⊥ := by rintro rfl; have := hx.genesis.2; have h2 : x.slot ⊥ = s + 1 := h2; omega
    obtain ⟨e1, e2⟩ := hx.proposes b hb
    refine ⟨(show (x.proposal b).parent < (x.proposal b).block from e1.symm ▸ e2), ?_⟩
    change (x.proposal b).block ∈ (r.at v (4 * s + 5)).known.chains
    rw [e1, at_vote]; exact h1
  votes := by
    intro s v hv
    obtain ⟨h1, H, h2, h3⟩ := h.votes s v hv
    have h2 := (vote_head h h1).1 h2
    refine ⟨H, h2, open_eq h v s ▸ h3, fun he => ?_⟩
    -- it went early, for a proposal
    obtain ⟨m, sv, -, e, hg⟩ := vote_step h h1
    obtain ⟨Q, hQ, H', hh, hQH⟩ := (hg he).goal
    rw [← e] at hh
    have hh := head_unique ((vote_head h h1).1 hh) h2
    rw [← sv.reads.2.2.2.2.2 s] at hQ
    rcases h3 with ⟨Q', hQ', -, h4⟩ | ⟨h4, h5⟩
    · exact ⟨Q', hQ'.1, h4⟩
    · rcases hQH with hQH | hQH
      · exact absurd (hQH.trans hh) (h4 Q hQ)
      · exact ⟨Q, hQ.1, h5.trans (hh.symm.trans hQH.symm)⟩
  proposes := by
    intro s p Q hl
    obtain ⟨h1, h2, -⟩ := h.proposes s p Q hl
    obtain ⟨h3, h4, h5⟩ := propose_head h h1 h2
    exact ⟨Or.inl h1, h4, h3, Q.parent, h5, rfl⟩

/-! ### What honest validators sign -/

/-- Today's rules write no lock that binds no vote. -/
theorem writes_bind {k c : Nat} {committee : Nat → Set V} (hk : 2 ≤ k) (hc : 2 ≤ c) {j : Nat} {n : Past V B j} {H : Set (Lock B)} (hH : ∀ L ∈ H, j < L.last ∧ L.last ≤ j + k) :
    ∀ L ∈ (Today.locks (fun _ A => A.ncard) committee k c).writes j n H, j + 2 ≤ L.last := by
  classical
  rintro L (⟨-, -, hl⟩ | ⟨-, -, hl, -⟩)
  · omega
  · rw [hl]
    unfold addsUp
    dsimp only
    refine le_min (by omega) ?_
    split
    · rename_i hE
      obtain ⟨e, he⟩ := id hE
      have h1 := le_csSup (s := {e | ∃ L ∈ H, L.kind = "fast" ∧ e = L.last}) ⟨j + k, by rintro _ ⟨L, hL, -, rfl⟩; exact (hH L hL).2⟩ he
      obtain ⟨L', hL', -, rfl⟩ := he
      have := (hH L' hL').1
      omega
    · omega

/-- Each lock comes from one that the node had, by moving down. -/
def Low (a b : (goldilocks k c committee x).keeper.State) : Prop := ∀ y ∈ LockState.locks (B := B) b, ∃ L, (y.1, L) ∈ LockState.locks (B := B) a ∧ y.2.block ≤ L.block ∧ y.2.last = L.last
theorem Low.refl (a : (goldilocks k c committee x).keeper.State) : Low a a := fun y hy => ⟨y.2, hy, le_rfl, rfl⟩
theorem Low.trans {a b d : (goldilocks k c committee x).keeper.State} (h : Low a b) (h' : Low b d) : Low a d := fun y hy => by
  obtain ⟨L, h1, h2, h3⟩ := h' y hy
  obtain ⟨L', h4, h5, h6⟩ := h _ h1
  exact ⟨L', h4, h2.trans h5, h3.trans h6⟩
theorem low_settle (n : State (goldilocks k c committee x)) (s : Nat) : Low n.locks (n.settle s).locks := by
  rintro y ⟨L, h4, -, h5⟩
  exact ⟨L, h4, by rw [h5]; exact pull_le.1, by rw [h5]; exact pull_le.2.trans (backTo_le _ L).2⟩
theorem low_within (v : V) (t : Nat) : ∀ i, Low (r.state v t).locks (r.within v t i).locks := by
  intro i
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    rcases Nat.lt_or_ge i (len r v t) with hi | hi
    · obtain ⟨d, -, -, e⟩ := within_succ hi
      rw [e]
      have g : Low (r.within v t i).locks (got (t + 1) (r.within v t i) d).locks := by
        by_cases hr : d = .restart
        · subst hr; exact Low.refl (r.within v t i).locks
        · rw [(got_locks _ _ hr)]; exact .refl _
      rcases take_cases (t + 1) (r.within v t i) d with e | ⟨-, s, -, e⟩ <;> rw [e]
      · exact ih.trans g
      · exact (ih.trans g).trans (low_settle _ s)
    · rw [within_len (hi.trans (Nat.le_succ i)), ← within_len hi]; exact ih
/-- Without a count. -/
theorem down (v : V) {t : Nat} (ht : (t + 1) % 4 ≠ 2) : Low (r.state v t).locks (r.state v (t + 1)).locks := by
  have h := low_within (r := r) v t (len r v t)
  rcases state_succ (r := r) v t with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  · rcases act_cases (r.within v t (len r v t)) (t + 1) with ⟨e, -⟩ | ⟨-, s, -, -, e⟩ | ⟨-, s, h', -⟩
    · rw [e]; exact h
    · rw [e]; exact h.trans (low_settle _ s)
    · omega
  · exact h
theorem downs (v : V) (s : Nat) : ∀ d ≤ 3, ∀ y ∈ (lk r v (4 * s + 2 + d)).locks, ∃ L, (y.1, L) ∈ (lk r v (4 * s + 2)).locks ∧ y.2.block ≤ L.block ∧ y.2.last = L.last
  | 0, _ => Low.refl (r.state v (4 * s + 2)).locks
  | d + 1, hd => Low.trans (downs v s d (by omega)) (down v (t := 4 * s + 2 + d) (by omega))

/-- What a node holds after a count comes from what it held before, or binds the next vote too. -/
theorem down_count [Finite V] (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) (v : V) (s : Nat) : ∀ y ∈ (lk r v (4 * s + 6)).locks,
    s + 2 ≤ y.2.last ∨ ∃ L, (y.1, L) ∈ (lk r v (4 * s + 5)).locks ∧ y.2.block ≤ L.block ∧ y.2.last = L.last := by
  classical
  intro y hy
  by_cases hu : v ∈ r.upTo s 6
  · rw [count_lk h hu] at hy
    set st := lk r v (4 * s + 5) with hst
    set l := lim r v (4 * s + 6)
    have hnew : ∀ z : Nat × Lock B, z.2 ∈ (Today.locks (fun _ A => A.ncard) committee k c).writes s (st.past s (r.paper.notes v s))
        {L | ∃ i < s, (i, L) ∈ (fun y : Nat × Lock B => (y.1, l.pull y.2 y.2)) '' {y ∈ st.locks | s < y.2.last}} → s + 2 ≤ z.2.last := by
      intro z hz
      refine writes_bind hk hc ?_ _ hz
      rintro L ⟨i, h1, ⟨j, L'⟩, ⟨h2, h3⟩, h4⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      refine ⟨h3, ?_⟩
      -- it was written before, so it binds for `k` slots at most
      obtain ⟨L₀, h5, -, h6⟩ := downs v s 3 le_rfl _ (show (j, L') ∈ (lk r v (4 * s + 2 + 3)).locks from h2)
      have K := kept h v s
      have h7 : L₀ ∈ (lk r v (4 * s + 2)).before s := ⟨j, h1, h5, h6 ▸ h3⟩
      rw [K.held] at h7
      have low : (Lk k c committee r).Lowers := (limitsMove V B (fun _ A => A.ncard) x.rank _ (lim r) r.paper.domain twoProposals r.paper (Paper.numbersCount V)).lowers
        (GiveUp.givingUpLowers V B _ _ committee)
      obtain ⟨-, i, h8, H, M, h9, -, h10⟩ := held_from low s L₀ h7
      have := (sound_ok (B := B) (k := k) (c := c) (committee := committee)).last _ _ _ M h9
      change L'.last ≤ s + k
      have h6 : L'.last = L₀.last := h6
      omega
    change y ∈ (if (r.paper.notes v s).result = none then _ else _) at hy
    split at hy
    · rcases hy with hy | ⟨-, hy⟩
      · exact Or.inr ⟨y.2, hy.1, le_rfl, rfl⟩
      · exact Or.inl (hnew y hy)
    · obtain ⟨z, hy | ⟨-, hy⟩, rfl⟩ := hy
      · exact Or.inr ⟨z.2, hy.1, pull_le.1, rfl⟩
      · exact Or.inl (hnew z hy)
  · exact Or.inr ⟨y.2, (calm_lk (still_count h hu)).1 ▸ hy, le_rfl, rfl⟩

/-- **A lock that a node holds, in whatever way, lies below a lock of the chain**, of this time or
up to 2 delays before. -/
theorem holds_lock [Finite V] (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) {u : V} {t : Nat} {L : Lock B} (hL : L ∈ (goldilocks k c committee x).keeper.holds (r.state u t).locks (t / 4)) :
    ∃ t' ≤ t, t ≤ t' + 2 ∧ 2 ≤ t' ∧ ∃ X ∈ (Pp k c committee x r).holds r.paper u ((t' - 2) / 4), L.block ≤ X := by
  obtain ⟨i, hi, hl⟩ : ∃ i, (i, L) ∈ (lk r u t).locks ∧ t / 4 ≤ L.last := hL
  -- a lock of the node after the count of slot `s - 1` that binds a vote in slot `s + 1`
  have found : ∀ s, 4 * s + 2 ≤ t → t ≤ 4 * s + 7 → ∀ L', (i, L') ∈ (lk r u (4 * s + 2)).locks → s < L'.last → L.block ≤ L'.block →
      ∃ t' ≤ t, t ≤ t' + 2 ∧ 2 ≤ t' ∧ ∃ X ∈ (Pp k c committee x r).holds r.paper u ((t' - 2) / 4), L.block ≤ X := by
    intro s h0 h1 L' h2 h3 h4
    have K := kept h u s
    refine ⟨min t (4 * s + 5), by omega, by omega, by omega, L'.block, ?_, h4⟩
    rw [show (min t (4 * s + 5) - 2) / 4 = s by omega]
    refine ⟨L', ?_, rfl⟩
    change L' ∈ (Lk k c committee r).held u (did r u) s
    rw [← K.held]
    exact ⟨i, K.old _ h2, h2, h3⟩
  have empty : ∀ t ≤ 2, ∀ y, y ∉ (lk r u t).locks := fun t ht y hy => by rw [lk_first u t ht] at hy; exact hy
  rcases Nat.lt_or_ge (t % 4) 2 with hd | hd
  · rcases Nat.eq_zero_or_pos (t / 4) with h0 | h0
    · exact absurd hi (empty t (by omega) _)
    · obtain ⟨s, hs⟩ : ∃ s, t / 4 = s + 1 := ⟨t / 4 - 1, by omega⟩
      obtain ⟨L', h1, h2, h3⟩ := downs u s (t % 4 + 2) (by omega) (i, L) (by rwa [show 4 * s + 2 + (t % 4 + 2) = t by omega])
      exact found s (by omega) (by omega) L' h1 (by have h3 : L.last = L'.last := h3; omega) h2
  · obtain ⟨L', h1, h2, h3⟩ := downs u (t / 4) (t % 4 - 2) (by omega) (i, L) (by rwa [show 4 * (t / 4) + 2 + (t % 4 - 2) = t by omega])
    have h3 : L.last = L'.last := h3
    rcases hl.lt_or_eq with hl | hl
    · exact found (t / 4) (by omega) (by omega) L' h1 (by omega) h2
    -- the last vote that it binds is the one of this slot
    rcases Nat.eq_zero_or_pos (t / 4) with h0 | h0
    · exact absurd h1 (empty _ (by omega) _)
    obtain ⟨s, hs⟩ : ∃ s, t / 4 = s + 1 := ⟨t / 4 - 1, by omega⟩
    rw [hs, show 4 * (s + 1) + 2 = 4 * s + 6 by omega] at h1
    rcases down_count h hk hc u s _ h1 with h4 | ⟨L₁, h4, h5, h6⟩
    · have h4 : s + 2 ≤ L'.last := h4
      omega
    · obtain ⟨L₂, h7, h8, h9⟩ := downs u s 3 le_rfl (i, L₁) h4
      have h6 : L'.last = L₁.last := h6
      have h9 : L₁.last = L₂.last := h9
      exact found s (by omega) (by omega) L₂ h7 (by omega) (h2.trans (h5.trans h8))

/-- A block that a node has when it signs came before, or is its own. -/
theorem signing_blocks {P : Parts V B} {r : Run P} {u : V} {t : Nat} : ∀ {i : Nat}, r.OwnFirst u t i → ∀ {b : B}, b ∈ (r.within u t i).known.chains → b = ⊥ ∨ ∃ τ ≤ t, r.own u τ = some b ∨ .block b ∈ r.calls u τ
  | 0, _, _, hb => from_blocks (fine (r := r) u t).1 hb
  | i + 1, ho, b, hb => by
    have ho' : r.OwnFirst u t i := fun a ha => ho a (List.take_subset_take_left _ (Nat.le_succ i) ha)
    rcases Nat.lt_or_ge i (len r u t) with hi | hi
    swap
    · rw [within_len (hi.trans (Nat.le_succ i)), ← within_len hi] at hb
      exact signing_blocks ho' hb
    obtain ⟨d, -, ed, e⟩ := within_succ hi
    have hd := ho d (List.mem_of_getElem? (i := i) (by rw [List.getElem?_take_of_lt (Nat.lt_succ_self i)]; exact ed))
    have g := take_ok (Nat.lt_succ_self t) (C := fun _ a => (∃ b, a = .block b ∧ b ∈ (r.within u t i).known.chains) ∨ a = d ∨ ∃ s x X, a = .vote s x X)
      (n := r.within u t i) ⟨((fine (r := r) u t).2 i).sane, fun b hb => ⟨(((fine (r := r) u t).2 i).came b hb).1, Or.inr (Or.inl ⟨b, rfl, hb⟩)⟩,
        fun s y hy => ⟨(((fine (r := r) u t).2 i).votes s y hy).1, Or.inr (Or.inr ⟨s, _, _, rfl⟩)⟩, ((fine (r := r) u t).2 i).since⟩ (c := d) (Or.inr (Or.inl rfl))
    rw [e] at hb
    rcases (g.1.came b hb).2 with h0 | ⟨b', h1, h2⟩ | h1 | ⟨_, _, _, h1⟩
    · exact Or.inl h0
    · obtain rfl := Call.block.inj h1
      exact signing_blocks ho' h2
    · subst h1
      rcases hd with ⟨b', h2, h3⟩ | ⟨X, h3⟩
      · obtain rfl := Call.block.inj h3
        exact Or.inr ⟨t, le_rfl, Or.inl h2⟩
      · cases h3
    · cases h1

/-- What an honest validator voted for on a chain, it signed for before. -/
theorem _root_.Consensus.Layers.TodayCalls.Run.Follows.signedOn {P : Parts V B} {r : Run P} (h : r.Follows) (hx : P.text.Valid)
    {b : B} {u : V} (hu : u ∈ r.honest) {p : Nat × B} (hl : (u, p) ∈ P.text.record.leaving b) : b ≠ ⊥ ∧ r.SignedOn (fun _ => r.honest) b p := by
  refine ⟨fun e => ?_, fun w τ hw => ?_⟩
  · rw [e, hx.genesis.1] at hl; exact hl.elim
  · obtain ⟨t, h1, h2⟩ := h.unforged w τ b hw u hu _ hl
    obtain ⟨-, i, h3⟩ := h.signed u hu t _ h2
    exact ⟨t, h1, u, hu, i, h3⟩

/-- **For a fixed set, what two thirds decided, somebody honest signed for before**, if more than a third are honest. -/
theorem _root_.Consensus.Layers.TodayCalls.Run.Follows.backed [Finite V] {P : Parts V B} {r : Run P} (h : r.Follows) (hx : P.text.Valid) (hq : 3 * r.honestᶜ.ncard < 2 * Nat.card V) : r.Backed (fun _ => r.honest) (twoThirds V B) := fun _ _ hp =>
  let ⟨_, hu, hs⟩ := honest_in hp.2.1 hq
  h.signedOn hx hu hs

/-- **What a node may sign lies below a lock of the chain**, of this time or before. If it signs for its root, somebody signed for the root before, and so on. -/
theorem signed_at [Finite V] {honest : Nat → Set V} {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) (hb : r.Backed honest enough) : ∀ t u i, r.OwnFirst u t i → ∀ e T, (r.within u t i).MaySign (t / 4) e T →
    (∃ t' ≤ t, ∃ w, 2 ≤ t' ∧ ∃ X ∈ (Pp k c committee x r).holds r.paper w ((t' - 2) / 4), T ≤ X) ∨ T ≤ ⊥ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rintro u i₀ ho e T ⟨C, h1, -, h2⟩
    have hT : T ≤ C := h2.1.1
    rcases h1 with ⟨L, ⟨i, hL, hl⟩, h3⟩ | rfl
    · obtain ⟨L', h4, h5, h6⟩ := low_within (r := r) u t _ (i, L) hL
      obtain ⟨t', a, -, b, X, hX, h7⟩ := holds_lock h hk hc (u := u) (t := t) (L := L') ⟨i, h4, h6 ▸ hl⟩
      exact Or.inl ⟨t', a, u, b, X, hX, hT.trans (h3.trans (h5.trans h7))⟩
    have hsane : Sane x (r.within u t i₀).known := ((fine (r := r) u t).2 i₀).sane
    rcases hsane.root with h0 | ⟨b, hb', e', hf⟩
    · exact Or.inr (hT.trans h0.le)
    obtain ⟨hne, hs⟩ := hb b _ (hx.rules.decided hf)
    obtain ⟨τ, h3, h4⟩ := (signing_blocks ho hb').resolve_left hne
    obtain ⟨t₂, h5, u', -, i', ho', h6⟩ := hs u τ h4
    rcases ih t₂ (by omega) u' i' ho' _ _ h6 with ⟨t', a, w, b, X, hX, h7⟩ | h7
    · exact Or.inl ⟨t', by omega, w, b, X, hX, hT.trans h7⟩
    · exact Or.inr (hT.trans h7)

/-- What honest validators signed for on a chain that a node has was locked before. -/
theorem signed_low [Finite V] {honest : Nat → Set V} {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) (hb : r.Backed honest enough) {v : V} {t : Nat} {b : B} (hb' : b ∈ r.paper.has v t)
    {p : Nat × B} (hne : b ≠ ⊥) (hs : r.SignedOn honest b p) : ∃ t' < t, ∃ w, (Pp k c committee x r).locked r.paper w t' p.2 ∨ p.2 ≤ (r.knows w t').root := by
  obtain ⟨τ, h1, h2⟩ := (from_blocks (at_fine v t) hb').resolve_left hne
  obtain ⟨t₂, h3, u, -, i, ho, h4⟩ := hs v τ h2
  rcases signed_at hx h hk hc hb t₂ u i ho _ _ h4 with ⟨t', a, w, h5⟩ | h5
  · exact ⟨t', by omega, w, Or.inl h5⟩
  · exact ⟨0, by omega, u, Or.inr (h5.trans bot_le)⟩

/-- What a chain finalized was locked two steps before, if whoever voted to finalize it had a chain on which somebody honest had signed for it. -/
theorem final_first [Finite V] {honest : Nat → Set V} {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) (hb : r.Backed honest enough)
    (hj : ∀ b p, x.record.final b = some p → ∀ v t, r.own v t = some b ∨ .block b ∈ r.calls v t → ∃ t' < t, ∃ u, ∃ i, r.OwnFirst u t' i ∧ ∃ b' ∈ (r.within u t' i).known.chains, b' ≠ ⊥ ∧ r.SignedOn honest b' p)
    {v : V} {t : Nat} {b : B} (hb' : b ∈ r.paper.has v t) {p : Nat × B} (hF : x.record.final b = some p) : ∃ t' < t, ∃ t'' < t', ∃ w, (Pp k c committee x r).locked r.paper w t'' p.2 ∨ p.2 ≤ (r.knows w t'').root := by
  obtain ⟨τ, h1, h2⟩ := (from_blocks (at_fine v t) hb').resolve_left (hb b p (hx.rules.decided hF)).1
  obtain ⟨t₁, h3, u, i, ho, b', h4, hne, hs⟩ := hj b p hF v τ h2
  obtain ⟨τ', h5, h6⟩ := (signing_blocks ho h4).resolve_left hne
  obtain ⟨t₂, h7, u', -, i', ho', h8⟩ := hs u τ' h6
  rcases signed_at hx h hk hc hb t₂ u' i' ho' _ _ h8 with ⟨t', a, w, h9⟩ | h9
  · exact ⟨t₁, by omega, t', by omega, w, Or.inl h9⟩
  · exact ⟨t₁, by omega, 0, by omega, u, Or.inr (h9.trans bot_le)⟩

theorem tied [Finite V] {honest : Nat → Set V} {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) (hb : r.Backed honest enough) :
    Backed x.record x.justified r.knows ((Pp k c committee x r).locked r.paper) r.paper enough where
  grows := hx.grows
  justifies := hx.justifies
  same := fun _ _ => rfl
  knows := ⟨fun v t => (at_fine v t).sane.finite, fun v t => (at_fine v t).sane.below⟩
  genesis := fun v t => (at_fine v t).sane.genesis
  root := fun v t => (at_fine v t).sane.root
  pair := fun v t => (at_fine v t).sane.pair
  signed := fun _ _ _ _ _ _ _ hu => hu.elim
  backed := fun _ _ b hb' p hp =>
    let ⟨hne, hs⟩ := hb b p hp
    signed_low hx h hk hc hb hb' hne hs

/-! ### The outcome -/

theorem refines [Finite V] {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) : r.outcome.Refines (r.paper.outcome (Pp k c committee x r)) where
  good := fun _ hs => hs
  onTime := fun _ hs => hs
  awake := funext fun s => (awake_eq s).symm
  voters := rfl
  vote := rfl
  confirms := fun v s C => confirms_iff h hx.rules.tree
  onlyLeader := fun _ _ _ _ hl => hl
  hasHead := by
    intro v s hh hv
    obtain ⟨H, hH⟩ := hh (r.paper.view twoProposals v s) view_sub
    exact ⟨H, (vote_head h hv).2 hH⟩

/-- **The run of the chain in a run of the nodes is a run of today's Goldilocks on paper**, with the
same outcome. -/
theorem nodesRun : NodesRun := by
  intro V B _ _ _ k c committee x r honest enough hk hc hx h hb
  refine ⟨⟨hx.ranks, follows hx h, hx.rules, tied hx h hk hc hb⟩, refines hx h, fun v t => ?_⟩
  change _ ⊆ (r.at v (t + 1)).known.chains
  by_cases h1 : t % 4 = 1
  · rw [at_id (by omega)]; exact (later_state v (Nat.le_succ t)).1.grows.1
  · have := ((at_later h v (Nat.le_succ t)).1 h1).grows.1
    rwa [at_id h1] at this

/-- **For a fixed set** the votes themselves are those of the honest. -/
theorem paperRuns [Finite V] (hk : 2 ≤ k) (hc : 2 ≤ c) (hx : x.Valid) (h : r.Follows) (hq : 3 * r.honestᶜ.ncard < 2 * Nat.card V) : Today.Runs k c committee x.rank r.paper x.record x.justified r.knows r.honest :=
  have hb := h.backed hx hq
  { ranks := hx.ranks, chain := follows hx h, finality := hx.rules, enough := hq
    tied :=
      { tied hx h hk hc hb with
        signed := fun _ _ _ hv e T _ hu hl => (h.signedOn hx hu hl).elim fun hne hs => signed_low (p := (e, T)) hx h hk hc hb hv hne hs } }

end Consensus.Layers.TodayCalls
end
