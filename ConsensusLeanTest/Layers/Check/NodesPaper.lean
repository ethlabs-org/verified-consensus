module
public import ConsensusLeanTest.Layers.Check.NodesWrites

@[expose] public section

/-! # A check of the step from nodes to paper, with optimistic confirmation

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic.Link

open Chain Finality Framed Node TodayCalls

variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {x : Text V B}
  {r : TodayCalls.Run (nodes k c committee x)}

/-- The parts of the chain. -/
noncomputable abbrev Pq (r : TodayCalls.Run (nodes k c committee x)) : Chain.Parts V B :=
  goldilocks k c committee x.rank (lim r) r.paper.domain (writes r)

/-! ### Heads -/

theorem rel_blocks {s : Nat} {H : LockState B} {S : Stock B} (R : Rel k s H.locks S) : {X | ∃ i L, (i, L) ∈ H.locks ∧ s < L.last ∧ L.block = X} = Lock.block '' S.all := by
  ext X
  constructor
  · rintro ⟨i, L, h1, h2, h3⟩; exact ⟨L, (R.all L).2 ⟨⟨i, h1⟩, h2⟩, h3⟩
  · rintro ⟨L, h1, h3⟩
    obtain ⟨⟨i, h1⟩, h2⟩ := (R.all L).1 h1
    exact ⟨i, L, h1, h2, h3⟩

/-- What binds a vote. -/
theorem vote_binds (h : r.Follows) (hk : 1 ≤ k) {v : V} {s : Nat} (hu : v ∈ r.paper.up s 5) :
    (nodes k c committee x).keeper.binds (r.voting v s).locks s = (Pq r).binds r.paper v s (r.paper.view twoProposals v s) := by
  obtain ⟨-, a, -⟩ := until_vote h (fit h hk v s)
  obtain ⟨m, sv, e, -, R⟩ := a hu
  obtain ⟨r1, r2, -⟩ := sv.reads
  have hv : m.view s = r.paper.view twoProposals v s := by rw [← r2, view_eq h hu]
  have R' := R.vote (c := c) (committee := committee) (Φ := lim r) (v := v) (W := m.view s) (l := m.limits) (by
    change (r.knows v (m.view s).time).limits x.record = _
    rw [← r1, show (m.view s).time = 4 * s + 5 from rfl]
    unfold Run.knows; rw [at_vote]; rfl)
  rw [e]
  refine (rel_blocks (H := lks (m.settle s)) R').trans ?_
  rw [hv]
  have e : (Pq r).binds r.paper v s (r.paper.view twoProposals v s) = Lock.block '' ((if (r.paper.view twoProposals v s).time = 4 * s + 5 then rdy r v s else stk r v s).voted (La k c committee) (lim r) v s (r.paper.view twoProposals v s)).all := rfl
  rw [e, ite_eq_left (show (r.paper.view twoProposals v s).time = 4 * s + 5 from rfl)]

/-- **A voter's head** is that of the chain. -/
theorem vote_head (h : r.Follows) (hk : 1 ≤ k) {v : V} {s : Nat} (hu : v ∈ r.paper.up s 5) {H : B} :
    (r.voting v s).IsVoteHead s H ↔ r.paper.Head (Pq r) v s (r.paper.view twoProposals v s) H := by
  unfold TodayCalls.State.IsVoteHead TodayCalls.State.IsHead
  rw [vote_limits h, vote_binds h hk hu, view_eq h hu]
  exact Iff.rfl

/-- **A proposer's head** is that of the chain. -/
theorem propose_head (h : r.Follows) (hk : 1 ≤ k) {p : V} {s : Nat} {Q : Proposal V B} (hQ : (r.state p (4 * s + 4)).MayPropose s Q) :
    Q.votes = r.paper.look p s 4 (4 * s + 4) ∧ Q.parent < Q.block ∧ r.paper.Head (Pq r) p s Q.votes Q.parent := by
  obtain ⟨-, -, h2, h1, h3⟩ := hQ
  have hv : Q.votes = r.paper.look p s 4 (4 * s + 4) := h1.trans (had_look p (by omega) (by omega) (.refl _ _) (.refl _ _) (at_id (by omega)))
  refine ⟨hv, h2, ?_⟩
  have el : (r.state p (4 * s + 4)).limits = lim r p (4 * s + 4) := (lim_id' (by omega)).symm
  have ht : Q.votes.time = 4 * s + 4 := by rw [hv]; rfl
  dsimp only at h3
  rw [el] at h3
  have R : Rel k s (lk r p (4 * s + 4)).locks (stk r p s) := by rw [(wait_locks p s).2]; exact (fit h hk p s).rel
  have eb : (nodes k c committee x).keeper.binds ((nodes k c committee x).keeper.move (r.state p (4 * s + 4)).locks (lim r p (4 * s + 4)) s Q.votes) s = (Pq r).binds r.paper p s Q.votes := by
    refine (rel_blocks (H := (keeper cnt committee k (La k c committee).writes).move (lk r p (4 * s + 4)) (lim r p (4 * s + 4)) s Q.votes) (R.vote (c := c) (committee := committee) (Φ := lim r) (v := p) (W := Q.votes) (by rw [ht]))).trans ?_
    have e : (Pq r).binds r.paper p s Q.votes = Lock.block '' ((if Q.votes.time = 4 * s + 5 then rdy r p s else stk r p s).voted (La k c committee) (lim r) p s Q.votes).all := rfl
    rw [e, ite_eq_right (by omega)]
  rw [eb] at h3
  have ef : lim r p (4 * s + 4) = forHead (lim r) r.paper.domain p s Q.votes.time := by rw [ht, forHead_propose]
  rw [ef] at h3
  exact h3

/-- A node has one head at most. -/
theorem head_unique {v : V} {s : Nat} {S : Look V B} {H H' : B} (h : r.paper.Head (Pq r) v s S H) (h' : r.paper.Head (Pq r) v s S H') : H = H' := by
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
  have h3 := counts_then h hu
  have h1 : SameView (r.within v (4 * s + 5) (len r v (4 * s + 5))) (r.state v (4 * s + 6)) := succ_view v _
  set m := r.within v (4 * s + 5) (len r v (4 * s + 5))
  obtain ⟨-, -, -, r4, -⟩ := h1.reads
  obtain ⟨b1, b2⟩ := count_reads' hu
  have a1 : m.had s 2 (4 * s + 6) = r.paper.look v s 2 (4 * s + 6) := (r4 _ _ _).symm.trans b1
  have a2 : by' (m.votes s) (4 * s + 6) = r.paper.seen v s 6 := by rw [← b2, h1.1]
  have a3 : m.known.root = (lim r v (4 * s + 6)).root := by
    rw [lim_id' (r := r) (t := 4 * s + 6) (by omega)]
    exact (congrArg Known.root h1.2.1).symm
  dsimp only
  rw [e0, h3, ← a1, ← a2, ← a3]
  rfl

/-- New locks of a count bind the next vote too. -/
theorem count_binds {s : Nat} {st : LockState B} {S : Stock B} {l : Limits B} (R : Rel k s st.locks S) (hk : 2 ≤ k) (hc : 2 ≤ c) {n : Note V B} :
    ∀ M ∈ (La k c committee).writes s (st.past s n) {L | ∃ i < s, (i, L) ∈ live st l (s + 1)}, s + 2 ≤ M.last :=
  writes_bind hk hc (by
    rintro L ⟨i, hi, hL⟩
    have h1 := ((R.trimmed l).tags _ hL).2
    obtain ⟨M', -, h3, e'⟩ := hL
    obtain rfl : L = _ := e'
    exact ⟨h3, h1.trans (by dsimp only; omega)⟩)

/-- What a count with a result `R` leaves: the live locks, trimmed, and new ones below `R`, which bind the next vote too. -/
theorem count_from [Finite V] (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) {v : V} {s : Nat} (hu : v ∈ r.upTo s 6) {R : B} (hR : r.paper.result v s = some R) :
    let old := live (lks (r.within v (4 * s + 5) (len r v (4 * s + 5)))) (lim r v (4 * s + 6)) (s + 1)
    old ⊆ (lk r v (4 * s + 6)).locks ∧ ∀ y ∈ (lk r v (4 * s + 6)).locks, y ∈ old ∨ y.2.block ≤ R ∧ s + 2 ≤ y.2.last := by
  intro old
  have Rl := (until_count h (fit h (by omega) v s)).1
  have e6 := count_write h hu
  have e : (lk r v (4 * s + 6)).locks = _ := (congrArg LockState.locks e6).trans (ite_eq_right (by rw [show (r.paper.notes v s).result = some R from hR]; exact Option.some_ne_none R))
  rw [e]
  refine ⟨Set.subset_union_left, ?_⟩
  rintro y (hy | ⟨-, L, ⟨⟨M, hM, rfl⟩, -⟩, e⟩)
  · exact Or.inl hy
  refine Or.inr ?_
  have h2 := count_binds Rl hk hc M hM
  obtain ⟨R', h3, h4⟩ := (sound_ok (B := B) (k := k) (c := c) (committee := committee)).rests s _ _ M hM h2
  obtain rfl : R = R' := by
    have : (LockState.past (lks (r.within v (4 * s + 5) (len r v (4 * s + 5)))) s (r.paper.notes v s) s le_rfl).result = some R := by
      unfold LockState.past; rw [ite_eq_left rfl]; exact hR
    exact Option.some.inj (this.symm.trans h3)
  rw [e]
  exact ⟨pull_le.1.trans ((backTo_le _ M).1.trans h4), h2⟩

theorem confirms_iff [Finite V] (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) (ht : Tree B) {v : V} {s : Nat} {C : B} : r.outcome.confirms v s C ↔ r.paper.Confirms (Pq r) v s C := by
  have root : ∀ {v}, (r.state v (4 * s + 6)).known.root = (lim r v (4 * s + 6)).root := fun {v} => by
    rw [lim_id' (r := r) (t := 4 * s + 6) (by omega)]; rfl
  have Rl := ((until_count h (fit h (by omega) v s)).1).trimmed (lim r v (4 * s + 6))
  have ev : (Pq r).vetoes r.paper v s = Lock.block '' ((atc r v s).stored (lim r v (4 * s + 6))).all := rfl
  have key : ∀ {R}, v ∈ r.upTo s 6 → r.paper.result v s = some R → C ≤ R → ((∀ X ∈ (nodes k c committee x).keeper.binds (r.state v (4 * s + 6)).locks s, OneChain C X) ↔ ∀ X ∈ (Pq r).vetoes r.paper v s, OneChain C X) := by
    intro R hu hR hCR
    obtain ⟨h1, h2⟩ := count_from h hk hc hu hR
    rw [ev, ← rel_blocks (H := ⟨fun _ => none, live (lks (r.within v (4 * s + 5) (len r v (4 * s + 5)))) (lim r v (4 * s + 6)) (s + 1)⟩) Rl]
    constructor
    · rintro h3 X ⟨i, L, h4, h5, h6⟩
      exact h3 X ⟨i, L, h1 h4, h5, h6⟩
    · rintro h3 X ⟨i, L, h4, h5, rfl⟩
      rcases h2 _ h4 with h6 | ⟨h6, -⟩
      · exact h3 _ ⟨i, L, h6, h5, rfl⟩
      · exact ht _ _ _ hCR h6
  constructor
  · rintro ⟨hu, ⟨R, hR, h1, h2⟩ | ⟨h0, h1⟩⟩
    · have e := (result_eq h hu).1
      exact ⟨⟨R, Or.inl (e.trans hR), h1⟩, (key hu (e.trans hR) h1).1 h2⟩
    · rw [root] at h1
      refine ⟨⟨_, Or.inr ⟨(result_eq h hu).1.trans h0, by rw [awake_eq]; exact hu, rfl⟩, h1⟩, ?_⟩
      rw [ev]
      rintro _ ⟨L, hL, rfl⟩
      obtain ⟨M, rfl⟩ : ∃ M, (lim r v (4 * s + 6)).pull M M = L := by
        rcases hL with (⟨M, -, e⟩ | ⟨M, -, e⟩) | ⟨M, -, e⟩ <;> exact ⟨M, e⟩
      rcases pull_fits (l := lim r v (4 * s + 6)) (L := M) (L' := M) with h2 | h2
      · exact Or.inl (h1.trans h2.1)
      · exact ht _ _ _ h1 h2
  · rintro ⟨⟨R, hR | ⟨h0, hu, hR⟩, h1⟩, h2⟩
    · have hu : v ∈ r.upTo s 6 := by
        by_contra hv
        exact Option.some_ne_none R (hR.symm.trans (ite_eq_right hv))
      have e := (result_eq h hu).1
      exact ⟨hu, Or.inl ⟨R, e.symm.trans hR, h1, (key hu hR h1).2 h2⟩⟩
    · have hR : some (lim r v (4 * s + 6)).root = some R := hR
      obtain rfl := Option.some.inj hR
      rw [awake_eq] at hu
      exact ⟨hu, Or.inr ⟨(result_eq h hu).1.symm.trans h0, root ▸ h1⟩⟩

/-! ### The rules -/

theorem open_eq (h : r.Follows) (v : V) (s : Nat) : (r.voting v s).open' s = r.paper.open (Pq r) v s := by
  change {Q : Proposal V B | Q ∈ _ ∧ Q.block ∈ _} = {Q : Proposal V B | Q ∈ _ ∧ Q.block ∈ (forHead (lim r) r.paper.domain v s (4 * s + 5)).cross}
  rw [vote_limits h]; rfl

theorem follows [Finite V] (hx : x.Valid) (h : r.Follows) (hk : 1 ≤ k) : r.paper.Follows (Pq r) where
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
    have h2 := (vote_head h hk h1).1 h2
    refine ⟨H, h2, open_eq h v s ▸ h3, fun he => ?_⟩
    -- it went early, for a proposal
    obtain ⟨-, a, -⟩ := until_vote h (fit h hk v s)
    obtain ⟨m, sv, e, hg, -⟩ := a h1
    obtain ⟨Q, hQ, H', hh, hQH⟩ := (hg he).goal
    rw [← e] at hh
    have hh := head_unique ((vote_head h hk h1).1 hh) h2
    rw [← sv.reads.2.2.2.2.2 s] at hQ
    rcases h3 with ⟨Q', hQ', -, h4⟩ | ⟨h4, h5⟩
    · exact ⟨Q', hQ'.1, h4⟩
    · rcases hQH with hQH | hQH
      · exact absurd (hQH.trans hh) (h4 Q hQ)
      · exact ⟨Q, hQ.1, h5.trans (hh.symm.trans hQH.symm)⟩
  proposes := by
    intro s p Q hl
    obtain ⟨h1, h2, -⟩ := h.proposes s p Q hl
    obtain ⟨h3, h4, h5⟩ := propose_head h hk h2
    exact ⟨Or.inl h1, h4, h3, Q.parent, h5, rfl⟩

/-! ### What honest validators sign -/

/-- Node `u` held a lock on `T` by time `t`, on paper. -/
def Held (r : TodayCalls.Run (nodes k c committee x)) (u : V) (t : Nat) (T : B) : Prop := ∃ t' ≤ t, (writes r).locked (Pq r) r.paper u t' T
theorem Held.mono {u : V} {t t' : Nat} {T T' : B} (h : Held r u t T) (ht : t ≤ t') (hT : T' ≤ T) : Held r u t' T' := by
  obtain ⟨a, h1, ⟨h2, X, h3, h4⟩ | ⟨h2, y, h3, h4⟩⟩ := h
  · exact ⟨a, h1.trans ht, Or.inl ⟨h2, X, h3, hT.trans h4⟩⟩
  · exact ⟨a, h1.trans ht, Or.inr ⟨h2, y, h3, hT.trans h4⟩⟩
theorem held_stock {v : V} {s : Nat} {L : Lock B} (h : L ∈ (stk r v s).all) : Held r v (4 * s + 2) L.block :=
  ⟨_, le_rfl, Or.inl ⟨by omega, L.block, by rw [show (4 * s + 2 - 2) / 4 = s by omega]; exact ⟨L, h, rfl⟩, le_rfl⟩⟩
theorem held_write {v : V} {s : Nat} {w : Write V B} (h : w ∈ (writes r).all v (s + 1)) : Held r v (4 * s + 5) w.block :=
  ⟨_, le_rfl, Or.inr ⟨by omega, w, by rw [show (4 * s + 5 - 1) / 4 = s + 1 by omega]; exact h, le_rfl⟩⟩
theorem held_from {v : V} {s : Nat} {n : TodayCalls.State (nodes k c committee x)} (h : From r v s n) {y : Nat × Lock B} (hy : y ∈ (lks n).locks) (hl : s < y.2.last) : Held r v (4 * s + 5) y.2.block := by
  rcases h y hy hl with ⟨L, h1, h2⟩ | ⟨w, h1, h2⟩
  · exact (held_stock h1).mono (by omega) h2
  · exact (held_write h1).mono le_rfl h2

/-- Two delays into a slot, also a lock that binds until this slot only was held on paper. -/
theorem held_two [Finite V] (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) (u : V) (s : Nat) : ∀ y ∈ (lk r u (4 * s + 2)).locks, s ≤ y.2.last → Held r u (4 * s + 2) y.2.block := by
  intro y hy hl
  rcases hl.lt_or_eq with hl | hl
  · obtain ⟨L, h1, h2⟩ := from_start h (by omega) u s y hy hl
    exact (held_stock h1).mono le_rfl h2
  rcases s with _ | s
  · rw [(lk_first u _ le_rfl).1] at hy; exact hy.elim
  have F := (slot_from h (by omega) u s).2.2 (len r u (4 * s + 5))
  have same : (lk r u (4 * s + 6)).locks = (lks (r.within u (4 * s + 5) (len r u (4 * s + 5)))).locks → Held r u (4 * (s + 1) + 2) y.2.block := fun e =>
    (held_from F (y := y) (by rw [← e]; exact hy) (by omega)).mono (by omega) le_rfl
  by_cases hu : u ∈ r.upTo s 6
  · rcases h0 : r.paper.result u s with _ | R
    · refine same ?_
      rw [count_write h hu]; exact ite_eq_left h0
    · rcases (count_from h hk hc hu h0).2 y hy with ⟨L, h1, h2, e⟩ | ⟨-, h1⟩
      · rw [e]
        exact (held_from F (y := (y.1, L)) h1 (by dsimp only; omega)).mono (by omega) pull_le.1
      · omega
  · refine same ?_
    rcases state_succ (r := r) u (4 * s + 5) with ⟨hu', e⟩ | ⟨-, e⟩ <;> rw [show lk r u (4 * s + 6) = (r.state u (4 * s + 5 + 1)).locks from rfl, e]
    rcases act_cases (r.within u (4 * s + 5) (len r u (4 * s + 5))) (4 * s + 5 + 1) with ⟨e, -⟩ | ⟨-, s', ht, -⟩ | ⟨hj, -⟩
    · rw [e]
    · omega
    · have := joined_up h hu' hj
      rw [show (4 * s + 5 + 1) / 4 - 1 = s by omega, show 4 * s + 5 + 1 - 4 * s = 6 by omega] at this
      exact absurd this hu

/-- A node confirms nothing on its own vote alone. -/
theorem own_none {finals : V → Nat → Set (Nat × B)} (ha : Assumed r committee finals) {u : V} {s i : Nat} (ho : r.OwnFirst u (4 * s + 4) (i + 1)) : confirmed r u (4 * s + 4) i = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun w hw => ?_
  obtain ⟨-, -, -, -, hp⟩ := confirmed_is hw
  rw [show (4 * s + 4 + 1) / 4 = s + 1 by omega] at hp
  have h1 := (pick_deepest hp).1.2.1
  change 3 * (committee (s + 1)).ncard ≤ 4 * (backers _ w.block ∩ committee (s + 1)).ncard at h1
  have h2 := ha.many (s + 1)
  have h3 : (backers ((r.within u (4 * s + 4) (i + 1)).had (s + 1) ((4 * s + 4 + 1) % 4) (4 * s + 4 + 1)) w.block ∩ committee (s + 1)).ncard ≤ ({u} : Set V).ncard := by
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro z ⟨⟨X, ⟨⟨a, -, h4⟩, -⟩, -⟩, -⟩
    have h5 := (late_votes u (4 * s + 4)).2 (i + 1) _ _ h4
    rcases ((within_fine u (4 * s + 4) (i + 1)).votes _ _ h4).2 with ⟨h6, -⟩ | ⟨-, h6⟩
    · dsimp only at h5 h6; omega
    · rcases ho _ h6 with ⟨b, -, h7⟩ | ⟨X', h7⟩
      · cases h7
      · injection h7
  rw [Set.ncard_singleton] at h3
  omega

/-- **A lock that a node may sign with was held on paper.** -/
theorem held_sign [Finite V] {finals : V → Nat → Set (Nat × B)} (h : r.Follows) (ha : Assumed r committee finals) (hk : 2 ≤ k) (hc : 2 ≤ c) {u : V} {t i : Nat} (ho : r.OwnFirst u t i) :
    ∀ y ∈ (lks (r.within u t i)).locks, t / 4 ≤ y.2.last → Held r u t y.2.block := by
  rw [within_min]
  have ho : r.OwnFirst u t (min i (len r u t)) := fun a ha => ho a (List.take_subset_take_left _ (Nat.min_le_left ..) ha)
  have hi := Nat.min_le_right i (len r u t)
  generalize min i (len r u t) = i at ho hi
  intro y hy hl
  have split : t < 2 ∨ ∃ s, t = 4 * s + 2 ∨ t = 4 * s + 3 ∨ t = 4 * s + 4 ∨ t = 4 * s + 5 := by
    by_cases h0 : t < 2
    · exact Or.inl h0
    · exact Or.inr ⟨(t - 2) / 4, by omega⟩
  rcases split with h0 | ⟨s, rfl | rfl | rfl | rfl⟩
  · rw [(calls_quiet (Q := False) (by omega) False.elim i hi).1, (lk_first u t (by omega)).1] at hy; exact hy.elim
  · rw [(calls_quiet (Q := False) (by omega) False.elim i hi).1] at hy
    exact held_two h hk hc u s y hy (by omega)
  · rw [(calls_quiet (Q := False) (by omega) False.elim i hi).1, (wait_locks u s).1] at hy
    exact (held_two h hk hc u s y hy (by omega)).mono (by omega) le_rfl
  · -- at the start of a slot it has confirmed nothing in it
    have key : ∀ j ≤ i, ∀ y ∈ (lks (r.within u (4 * s + 4) j)).locks, s < y.2.last → ∃ L ∈ (stk r u s).all, y.2.block ≤ L.block := by
      intro j
      induction j with
      | zero => exact fun _ y hy hl => from_start h (by omega) u s y (by rw [← (wait_locks u s).2]; exact hy) hl
      | succ j ih =>
        intro hj
        have ih := ih (by omega)
        obtain ⟨d, -, ed, e⟩ := within_succ (r := r) (v := u) (t := 4 * s + 4) (i := j) (by omega)
        have hn := own_none ha (u := u) (s := s) (i := j) fun a ha => ho a (List.take_subset_take_left _ hj ha)
        obtain ⟨-, -, ⟨-, g⟩ | ⟨-, -, w, g, -⟩⟩ := call_locks ed e
        swap
        · rw [hn] at g; cases g
        rcases take_cases (4 * s + 4 + 1) (r.within u (4 * s + 4) j) d with e' | ⟨-, s', -, e'⟩ <;> rw [e, e']
        · rw [g]; exact ih
        · rintro y ⟨L, h1, -, e2⟩ hl
          have h1 : (y.1, L) ∈ (lks (r.within u (4 * s + 4) j)).locks := by rw [← g]; exact h1
          have e3 : y.2.last = L.last := by
            rw [e2]
            refine pull_le.2.trans ?_
            split
            · exact (backTo_le _ L).2
            · rfl
          obtain ⟨M, h3, h4⟩ := ih _ h1 (by dsimp only; omega)
          exact ⟨M, h3, by rw [e2]; exact pull_le.1.trans h4⟩
    obtain ⟨L, h1, h2⟩ := key i le_rfl y hy (by omega)
    exact (held_stock h1).mono (by omega) h2
  · exact held_from ((slot_from h (by omega) u s).2.2 i) hy (by omega)

/-- **An honest validator votes to leave a height with a block below a lock of the chain**, of this
time or before. If it signs for its root, honest votes for the root are older still. -/
theorem signed_at [Finite V] {finals : V → Nat → Set (Nat × B)} (hx : x.Valid) (h : r.Follows) (ha : Assumed r committee finals) (hk : 2 ≤ k) (hc : 2 ≤ c) (hq : 3 * r.honestᶜ.ncard < 2 * Nat.card V) :
    ∀ t, ∀ u ∈ r.honest, ∀ e T, (e, T) ∈ r.signs u t → (∃ w, Held r w t T) ∨ T ≤ ⊥ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro u hu e T hs
    obtain ⟨-, i₀, ho, C, h1, -, h2⟩ := h.signed u hu t _ hs
    have hT : T ≤ C := h2.1.1
    rcases h1 with ⟨L, ⟨i, hL, hl⟩, h3⟩ | rfl
    · exact Or.inl ⟨u, (held_sign h ha hk hc ho (i, L) hL hl).mono le_rfl (hT.trans h3)⟩
    have hsane : Sane x (r.within u t i₀).known := ((fine (r := r) u t).2 i₀).sane
    rcases hsane.root with h0 | ⟨b, hb, e', hf⟩
    · exact Or.inr (hT.trans h0.le)
    obtain ⟨u', hu', hs'⟩ := honest_in (hx.rules.finalize b e' _ hf).2.2.2.1 hq
    rcases signing_blocks ho hb with rfl | ⟨τ, h3, h4⟩
    · rw [hx.genesis.1] at hs'; exact hs'.elim
    obtain ⟨t₂, h5, h6⟩ := h.unforged u τ b h4 u' hu' _ hs'
    exact (ih t₂ (by omega) u' hu' _ _ h6).imp (fun ⟨w, h7⟩ => ⟨w, h7.mono (by omega) hT⟩) hT.trans

/-- What honest validators sign is on a chain only later. -/
theorem before_block [Finite V] {finals : V → Nat → Set (Nat × B)} (hx : x.Valid) (h : r.Follows) (ha : Assumed r committee finals) (hk : 2 ≤ k) (hc : 2 ≤ c) (hq : 3 * r.honestᶜ.ncard < 2 * Nat.card V)
    {v : V} {t : Nat} {b : B} (hb : b = ⊥ ∨ ∃ τ ≤ t, r.own v τ = some b ∨ .block b ∈ r.calls v τ) {e : Nat} {T : B} {u : V} (hu : u ∈ r.honest) (hl : (u, e, T) ∈ x.record.leaving b) :
    ∃ t' < t, ∃ w, (writes r).locked (Pq r) r.paper w t' T ∨ T ≤ (r.knows w t').root := by
  rcases hb with rfl | ⟨τ, h1, h2⟩
  · rw [hx.genesis.1] at hl; exact hl.elim
  obtain ⟨t₂, h3, h4⟩ := h.unforged v τ b h2 u hu _ hl
  rcases signed_at hx h ha hk hc hq t₂ u hu _ _ h4 with ⟨w, t', a, h5⟩ | h5
  · exact ⟨t', by omega, w, Or.inl h5⟩
  · exact ⟨0, by omega, u, Or.inr (h5.trans bot_le)⟩

theorem tied [Finite V] {finals : V → Nat → Set (Nat × B)} (hx : x.Valid) (h : r.Follows) (ha : Assumed r committee finals) (hk : 2 ≤ k) (hc : 2 ≤ c) (hq : 3 * r.honestᶜ.ncard < 2 * Nat.card V) :
    Tied x.record x.justified r.knows ((writes r).locked (Pq r) r.paper) r.paper r.honest where
  grows := hx.grows
  justifies := hx.justifies
  same := fun _ _ => rfl
  knows := ⟨fun v t => (at_fine v t).sane.finite, fun v t => (at_fine v t).sane.below⟩
  genesis := fun v t => (at_fine v t).sane.genesis
  root := fun v t => (at_fine v t).sane.root
  pair := fun v t => (at_fine v t).sane.pair
  signed := fun v t _ hb _ _ _ hu hl => before_block hx h ha hk hc hq (from_blocks (at_fine v t) hb) hu hl

theorem finalizes [Finite V] {finals : V → Nat → Set (Nat × B)} (hx : x.Valid) (h : r.Follows) (ha : Assumed r committee finals) (hk : 2 ≤ k) (hc : 2 ≤ c) (hq : 3 * r.honestᶜ.ncard < 2 * Nat.card V)
    (v : V) (t : Nat) (b : B) (hb : b ∈ r.paper.has v t) (e : Nat) (T : B) (u : V) (hu : u ∈ r.honest) (hl : (u, e, T) ∈ x.record.finalizing b) :
    ∃ t' < t, ∃ b', Record.Passed (twoThirds V B) (x.record.leaving b') (e, T) ∧ ∀ y ∈ r.honest, (y, e, T) ∈ x.record.leaving b' →
      ∃ t'' < t', ∃ w, (writes r).locked (Pq r) r.paper w t'' T ∨ T ≤ (r.knows w t'').root := by
  rcases from_blocks (at_fine v t) hb with rfl | ⟨τ, h1, h2⟩
  · exact (ha.genesis.subset hl).elim
  obtain ⟨t₁, h3, h4⟩ := ha.unforged v τ b h2 u hu _ hl
  obtain ⟨i, ho, b', hb', hp⟩ := ha.justified u hu t₁ _ h4
  exact ⟨t₁, by omega, b', hp, fun y hy hl' => before_block hx h ha hk hc hq (signing_blocks ho hb') hy hl'⟩

/-! ### All together -/

theorem refines [Finite V] (hx : x.Valid) (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) : (outcome r).Refines ((writes r).outcome (Pq r) r.paper) where
  good := fun _ hs => hs
  onTime := fun _ hs => hs
  awake := funext fun s => (awake_eq s).symm
  voters := rfl
  vote := rfl
  confirms := fun v s C => confirms_iff h hk hc hx.rules.tree
  onlyLeader := fun _ _ _ _ hl => hl
  hasHead := by
    intro v s hh hv
    obtain ⟨H, hH⟩ := hh (r.paper.view twoProposals v s) view_sub
    exact ⟨H, (vote_head h (by omega) hv).2 hH⟩

theorem rule [Finite V] {finals : V → Nat → Set (Nat × B)} (hx : x.Valid) (h : r.Follows) (ha : Assumed r committee finals) (hk : 1 ≤ k) :
    (writes r).Rule (La k c committee) (lim r) (Fresh.fast k c) cnt committee twoProposals r.paper where
  members := ha.members
  direct := direct_ok hx ha
  start := start_ok
  genuine := genuine_ok h
  own := own_ok
  may := fun v s => may_ok h hk v s
  must := fun _ _ h1 h2 _ h3 h4 h5 h6 => must_ok hx h ha hk h1 h2 h3 h4 h5 h6
  order := order_ok ha

end Link

open Chain Node TodayCalls

/-- **The run of the chain in a run of the nodes is a run of today's Goldilocks with optimistic
confirmation on paper**, with the same outcome. -/
theorem quickNodesRun : QuickNodesRun := by
  intro V B _ _ _ k c committee x r finals hk hc hx h ha hq
  refine ⟨⟨⟨fun v s d _ w hw => Link.moments_ok v s d w hw, Link.finalizes hx h ha hk hc hq⟩, hx.ranks,
    Link.follows hx h (by omega), Link.rule hx h ha (by omega), hx.rules, Link.tied hx h ha hk hc hq, hq⟩,
    Link.refines hx h hk hc, fun v t => ?_⟩
  change _ ⊆ (r.at v (t + 1)).known.chains
  by_cases h1 : t % 4 = 1
  · rw [at_id (by omega)]; exact (later_state v (Nat.le_succ t)).1.grows.1
  · have := ((at_later h v (Nat.le_succ t)).1 h1).grows.1
    rwa [at_id h1] at this

end Consensus.Layers.Optimistic
end
