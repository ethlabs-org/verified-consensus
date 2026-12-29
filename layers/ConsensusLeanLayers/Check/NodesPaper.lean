module
public import ConsensusLeanLayers.Check.NodesWrites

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

theorem follows [Finite V] {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) (hk : 1 ≤ k) : r.paper.Follows (Pq r) where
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

/-! ### Locks -/

/-- **What a node confirms at the start of slot `n + 1` before it got anything from others**: `T`, or a block above it. Then this node is the whole committee (`own_lone`). -/
def Lone (r : TodayCalls.Run (nodes k c committee x)) (u : V) (t : Nat) (T : B) : Prop := ∃ n i w, t = 4 * n + 4 ∧ r.OwnFirst u t (i + 1) ∧ confirmed r u t i = some w ∧ T ≤ w.block
/-- Node `u` holds a lock on `T` at time `t`, or did up to 2 delays before, on paper, or it can sign with what it confirmed alone. -/
def Held (r : TodayCalls.Run (nodes k c committee x)) (u : V) (t : Nat) (T : B) : Prop := ∃ t' ≤ t, t ≤ t' + 2 ∧ ((writes r).locked (Pq r) r.paper u t' T ∨ Lone r u t' T)
theorem Held.below {u : V} {t : Nat} {T T' : B} (h : Held r u t T) (hT : T' ≤ T) : Held r u t T' := by
  obtain ⟨a, h1, h1', (⟨h2, X, h3, h4⟩ | ⟨h2, y, h3, h4⟩) | ⟨n, i, w, h2, h3, h4, h5⟩⟩ := h
  · exact ⟨a, h1, h1', Or.inl (Or.inl ⟨h2, X, h3, hT.trans h4⟩)⟩
  · exact ⟨a, h1, h1', Or.inl (Or.inr ⟨h2, y, h3, hT.trans h4⟩)⟩
  · exact ⟨a, h1, h1', Or.inr ⟨n, i, w, h2, h3, h4, hT.trans h5⟩⟩
/-- The paper level holds the locks with which a slot begins until 1 delay into the next. -/
theorem held_stock {v : V} {s t : Nat} {L : Lock B} (h : L ∈ (stk r v s).all) (h1 : 4 * s + 2 ≤ t) (h2 : t ≤ 4 * s + 7) : Held r v t L.block :=
  ⟨min t (4 * s + 5), by omega, by omega, Or.inl (Or.inl ⟨by omega, L.block, by rw [show (min t (4 * s + 5) - 2) / 4 = s by omega]; exact ⟨L, h, rfl⟩, le_rfl⟩)⟩
/-- And what a node confirms early in a slot, 1 delay into it. -/
theorem held_write {v : V} {s t : Nat} {w : Write V B} (h : w ∈ (writes r).all v (s + 1)) (h1 : 4 * s + 5 ≤ t) (h2 : t ≤ 4 * s + 7) : Held r v t w.block :=
  ⟨4 * s + 5, h1, h2, Or.inl (Or.inr ⟨by omega, w, by rw [show (4 * s + 5 - 1) / 4 = s + 1 by omega]; exact h, le_rfl⟩)⟩
theorem held_from {v : V} {s : Nat} {n : TodayCalls.State (nodes k c committee x)} (h : From r v s n) {y : Nat × Lock B} (hy : y ∈ (lks n).locks) (hl : s < y.2.last) : Held r v (4 * s + 5) y.2.block := by
  rcases h y hy hl with ⟨L, h1, h2⟩ | ⟨w, h1, h2⟩
  · exact (held_stock h1 (by omega) (by omega)).below h2
  · exact (held_write h1 (by omega) (by omega)).below h2

/-- What a node confirms alone it can sign with, and holds a lock on 1 delay later. -/
theorem Lone.written {u : V} {t : Nat} {T : B} (h : Lone r u t T) : t % 4 = 0 ∧ ∃ w ∈ (writes r).all u (t / 4), T ≤ w.block := by
  obtain ⟨n, i, w, rfl, -, h3, h4⟩ := h
  exact ⟨by omega, w, by rw [show (4 * n + 4) / 4 = n + 1 by omega]; exact in_writes (Or.inl rfl) (confirmed_lt h3) h3, h4⟩
theorem Lone.locked {u : V} {t : Nat} {T : B} (h : Lone r u t T) : (writes r).locked (Pq r) r.paper u (t + 1) T := by
  obtain ⟨h1, w, h2, h3⟩ := h.written
  exact Or.inr ⟨by omega, w, by rw [show (t + 1 - 1) / 4 = t / 4 by omega]; exact h2, h3⟩

/-- Where a lock comes from that binds a vote of slot `s + 1` or a later one, after the count of slot `s`: from before the slot, from what the node confirmed early in it, or from the result. -/
theorem two_from [Finite V] (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) (u : V) (s : Nat) : ∀ y ∈ (lk r u (4 * (s + 1) + 2)).locks, s + 1 ≤ y.2.last →
    (∃ L ∈ (stk r u s).all, y.2.block ≤ L.block) ∨ (∃ w ∈ (writes r).all u (s + 1), y.2.block ≤ w.block) ∨ (u ∈ r.upTo s 6 ∧ ∃ R, r.paper.result u s = some R ∧ y.2.block ≤ R ∧ s + 2 ≤ y.2.last) := by
  intro y hy hl
  have F := (slot_from h (by omega) u s).2.2 (len r u (4 * s + 5))
  have same : (lk r u (4 * s + 6)).locks = (lks (r.within u (4 * s + 5) (len r u (4 * s + 5)))).locks → _ := fun e => F y (by rw [← e]; exact hy) (by omega)
  by_cases hu : u ∈ r.upTo s 6
  · rcases h0 : r.paper.result u s with _ | R
    · refine (same ?_).imp_right Or.inl
      rw [count_write h hu]; exact ite_eq_left h0
    · rcases (count_from h hk hc hu h0).2 y hy with ⟨L, h1, h2, e⟩ | ⟨h1, h2⟩
      · rw [e]
        exact (F (y.1, L) h1 (by dsimp only; omega)).imp (fun ⟨M, a, b⟩ => ⟨M, a, pull_le.1.trans b⟩) fun ⟨M, a, b⟩ => Or.inl ⟨M, a, pull_le.1.trans b⟩
      · exact Or.inr (Or.inr ⟨hu, R, rfl, h1, h2⟩)
  · refine (same ?_).imp_right Or.inl
    rcases state_succ (r := r) u (4 * s + 5) with ⟨hu', e⟩ | ⟨-, e⟩ <;> rw [show lk r u (4 * s + 6) = (r.state u (4 * s + 5 + 1)).locks from rfl, e]
    rcases act_cases (r.within u (4 * s + 5) (len r u (4 * s + 5))) (4 * s + 5 + 1) with ⟨e, -⟩ | ⟨-, s', ht, -⟩ | ⟨hj, -⟩
    · rw [e]
    · omega
    · have := joined_up h hu' hj
      rw [show (4 * s + 5 + 1) / 4 - 1 = s by omega, show 4 * s + 5 + 1 - 4 * s = 6 by omega] at this
      exact absurd this hu

/-- Two and 3 delays into a slot, also a lock that binds until this slot only was held on paper. -/
theorem held_two [Finite V] (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) (u : V) (s : Nat) {t : Nat} (h1 : 4 * s + 2 ≤ t) (h2 : t ≤ 4 * s + 3) : ∀ y ∈ (lk r u (4 * s + 2)).locks, s ≤ y.2.last → Held r u t y.2.block := by
  intro y hy hl
  rcases hl.lt_or_eq with hl | hl
  · obtain ⟨L, h3, h4⟩ := from_start h (by omega) u s y hy hl
    exact (held_stock h3 h1 (by omega)).below h4
  rcases s with _ | s
  · rw [(lk_first u _ le_rfl).1] at hy; exact hy.elim
  rcases two_from h hk hc u s y hy hl.le with ⟨L, h3, h4⟩ | ⟨w, h3, h4⟩ | ⟨-, R, -, -, h3⟩
  · exact (held_stock h3 (by omega) (by omega)).below h4
  · exact (held_write h3 (by omega) (by omega)).below h4
  · omega

section
variable [Finite V] {finals : V → Nat → Set (Nat × B)} {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) (ha : Assumed r committee finals enough) (hk : 2 ≤ k) (hc : 2 ≤ c)

include ha in
/-- **A node that confirms on its own calls alone is the whole committee**, and has its own vote. -/
theorem own_lone {u : V} {s i : Nat} {w : Write V B} (ho : r.OwnFirst u (4 * s + 4) (i + 1)) (hw : confirmed r u (4 * s + 4) i = some w) :
    committee (s + 1) = {u} ∧ ∃ X, .vote (s + 1) u X ∈ (r.step u (4 * s + 4)).take (i + 1) := by
  have own : ∀ z X a, ((z, X), a) ∈ (r.within u (4 * s + 4) (i + 1)).votes (s + 1) → z = u ∧ .vote (s + 1) u X ∈ (r.step u (4 * s + 4)).take (i + 1) := by
    intro z X a h4
    have h5 := (late_votes u (4 * s + 4)).2 (i + 1) _ _ h4
    rcases ((within_fine u (4 * s + 4) (i + 1)).votes _ _ h4).2 with ⟨h6, -⟩ | ⟨-, h6⟩
    · dsimp only at h5 h6; omega
    · rcases ho _ h6 with ⟨b, -, h7⟩ | ⟨X', h7⟩
      · cases h7
      · injection h7 with _ h8
        exact ⟨h8, h8 ▸ h6⟩
  obtain ⟨y, hy, X, a, hv, -⟩ := write_voter ha hw
  rw [show (4 * s + 4 + 1) / 4 = s + 1 by omega] at hy hv
  obtain ⟨rfl, hX⟩ := own y X a hv
  refine ⟨?_, X, hX⟩
  obtain ⟨-, -, -, -, hp⟩ := confirmed_is hw
  rw [show (4 * s + 4 + 1) / 4 = s + 1 by omega] at hp
  have h1 := (pick_deepest hp).1.2.1
  change 3 * (committee (s + 1)).ncard ≤ 4 * (backers _ w.block ∩ committee (s + 1)).ncard at h1
  have h2 := ha.peopled (s + 1)
  have h3 : (backers ((r.within y (4 * s + 4) (i + 1)).had (s + 1) ((4 * s + 4 + 1) % 4) (4 * s + 4 + 1)) w.block ∩ committee (s + 1)).ncard ≤ ({y} : Set V).ncard := by
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro z ⟨⟨X, ⟨⟨a, -, h4⟩, -⟩, -⟩, -⟩
    exact (own z X a h4).1
  rw [Set.ncard_singleton] at h3
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 (show (committee (s + 1)).ncard = 1 by omega)
  rw [hz] at hy ⊢
  rw [Set.mem_singleton_iff.1 hy]

include h ha hk hc in
/-- **A lock that a node may sign with is held on paper**, or was up to 2 delays before, or the node confirmed the block alone. -/
theorem held_sign {u : V} {t i : Nat} (ho : r.OwnFirst u t i) :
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
    exact held_two h hk hc u s le_rfl (by omega) y hy (by omega)
  · rw [(calls_quiet (Q := False) (by omega) False.elim i hi).1, (wait_locks u s).1] at hy
    exact held_two h hk hc u s (by omega) le_rfl y hy (by omega)
  · -- at the start of a slot what it has confirmed in it, it confirmed alone
    have key : ∀ j ≤ i, ∀ y ∈ (lks (r.within u (4 * s + 4) j)).locks, s < y.2.last → Held r u (4 * s + 4) y.2.block := by
      intro j
      induction j with
      | zero =>
        intro _ y hy hl
        obtain ⟨L, h1, h2⟩ := from_start h (by omega) u s y (by rw [← (wait_locks u s).2]; exact hy) hl
        exact (held_stock h1 (by omega) (by omega)).below h2
      | succ j ih =>
        intro hj
        have ih := ih (by omega)
        obtain ⟨d, -, ed, e⟩ := within_succ (r := r) (v := u) (t := 4 * s + 4) (i := j) (by omega)
        have hg : ∀ y ∈ (lks (got (4 * s + 4 + 1) (r.within u (4 * s + 4) j) d)).locks, s < y.2.last → Held r u (4 * s + 4) y.2.block := by
          obtain ⟨-, -, ⟨-, g⟩ | ⟨-, -, w, g1, g2, g3⟩⟩ := call_locks ed e
          · rw [g]; exact ih
          · intro y hy hl
            rw [g3] at hy
            unfold check at hy
            rw [g2] at hy
            rcases hy with ⟨L, h1, h2, e⟩ | hy
            · rw [e] at hl ⊢
              exact (ih (y.1, L) h1 hl).below pull_le.1
            · rw [Set.mem_singleton_iff.1 hy]
              exact ⟨_, le_rfl, by omega, Or.inr ⟨s, j, w, rfl, fun a ha => ho a (List.take_subset_take_left _ hj ha), g1, pull_le.1⟩⟩
        rcases take_cases (4 * s + 4 + 1) (r.within u (4 * s + 4) j) d with e' | ⟨-, s', -, e'⟩ <;> rw [e, e']
        · exact hg
        · rintro y ⟨L, h1, -, e2⟩ hl
          have e3 : y.2.last = L.last := by
            rw [e2]
            refine pull_le.2.trans ?_
            split
            · exact (backTo_le _ L).2
            · rfl
          exact (hg _ h1 (by dsimp only; omega)).below (by rw [e2]; exact pull_le.1)
    exact key i le_rfl y hy (by omega)
  · exact held_from ((slot_from h (by omega) u s).2.2 i) hy (by omega)

/-! ### What is on a chain already -/

/-- Somebody took the block `b` before slot `n` began, or right then. -/
def Old (r : TodayCalls.Run (nodes k c committee x)) (n : Nat) (b : B) : Prop := b = ⊥ ∨ ∃ v, ∃ τ ≤ 4 * n, r.own v τ = some b ∨ .block b ∈ r.calls v τ
/-- So it is with a block that somebody has at the start of the slot. -/
theorem known_old {v : V} {t n : Nat} {b : B} (hb : b = ⊥ ∨ ∃ τ ≤ t, r.own v τ = some b ∨ .block b ∈ r.calls v τ) (ht : t ≤ 4 * n) : Old r n b :=
  hb.imp id fun ⟨τ, h1, h2⟩ => ⟨v, τ, h1.trans ht, h2⟩

include h ha hk hc in
/-- **A node has the blocks that it holds locks on.** -/
theorem stk_known (v : V) : ∀ s, ∀ L ∈ (stk r v s).all, L.block ∈ (r.state v (4 * s + 2)).known.chains := by
  intro s
  induction s with
  | zero =>
    intro L hL
    obtain ⟨⟨i, hi⟩, -⟩ := ((fit h (by omega) v 0).rel.all L).1 hL
    rw [show (lk r v (4 * 0 + 2)).locks = ∅ from (lk_first v _ le_rfl).1] at hi; exact hi.elim
  | succ s ih =>
    intro L hL
    obtain ⟨⟨i, hi⟩, hl⟩ := ((fit h (by omega) v (s + 1)).rel.all L).1 hL
    have sane := (fine (r := r) v (4 * (s + 1) + 2)).1.sane
    rcases two_from h hk hc v s (i, L) hi (by dsimp only; omega) with ⟨M, h1, h2⟩ | ⟨w, h1, h2⟩ | ⟨hu, R, hR, h1, -⟩
    · exact sane.below _ ((later_state v (by omega)).1.grows.1 (ih M h1)) _ h2
    · obtain ⟨t, i, ht, -, h3⟩ := all_from h1
      obtain ⟨-, -, X, -, -, h4, h5⟩ := write_voter ha h3
      exact sane.below _ ((within_two ht).1 h4) _ (h2.trans h5)
    · have e := (result_eq h hu).2
      dsimp only at e
      rw [hR] at e
      split at e
      · next hex =>
        obtain rfl := Option.some.inj e
        obtain ⟨z, X, ⟨-, h3, -⟩, h4⟩ := voter (Paper.numbersCount V) hex.choose_spec.1.2
        have h3 : X ∈ (r.at v (4 * s + 2)).known.chains := h3
        rw [at_id (by omega)] at h3
        exact sane.below _ ((later_state v (by omega)).1.grows.1 h3) _ (h1.trans h4)
      · cases e

include h ha hk hc in
/-- **What was held by the start of a slot is on a chain that somebody had by then.** -/
theorem held_old {n t : Nat} {w : V} {T b : B} (hH : Held r w t T) (ht : t ≤ 4 * n) (hb : b ≤ T) : Old r n b := by
  obtain ⟨t', h1, -, (⟨h2, _, ⟨L, hL, rfl⟩, h3⟩ | ⟨h2, y, hy, h3⟩) | ⟨m, i, y, rfl, ho, hw, h3⟩⟩ := hH
  · have F := (fine (r := r) w (4 * ((t' - 2) / 4) + 2)).1
    exact known_old (from_blocks F (F.sane.below _ (stk_known h ha hk hc w _ L hL) _ (hb.trans h3))) (by omega)
  · obtain ⟨t₀, i, h4, -, h5⟩ := all_from hy
    obtain ⟨-, -, X, -, -, h6, h7⟩ := write_voter ha h5
    have F := (fine (r := r) w t₀).2 (i + 1)
    exact known_old (from_blocks F (F.sane.below _ h6 _ (hb.trans (h3.trans h7)))) (by omega)
  · obtain ⟨-, -, X, -, -, h6, h7⟩ := write_voter ha hw
    exact known_old (signing_blocks ho (((fine (r := r) w (4 * m + 4)).2 (i + 1)).sane.below _ h6 _ (hb.trans (h3.trans h7)))) (h1.trans ht)

variable {honest : Nat → Set V} (hb : NodesBacked r committee honest enough)

include ha hb in
/-- **What a node knows when it votes is older than what it confirms alone.** It votes before it gets its vote, and until then it got only its own block. -/
theorem lone_old {n : Nat} {u : V} {T b : B} (hu : u ∈ honest (4 * n + 4)) (hl : Lone r u (4 * n + 4) T) (hk : b ∈ (r.voting u n).known.chains) : committee (n + 1) = {u} ∧ Old r (n + 1) b := by
  obtain ⟨m, i, w, e, ho, hw, -⟩ := hl
  obtain rfl : m = n := by omega
  obtain ⟨h1, X, hX⟩ := own_lone ha ho hw
  refine ⟨h1, ?_⟩
  have h2 : .vote (m + 1) u X ∈ r.calls u (4 * m + 4 + 1) := by
    rcases List.mem_append.1 (List.mem_of_mem_take hX) with h3 | h3
    · obtain ⟨_, -, e⟩ := List.mem_map.1 h3; cases e
    · exact h3
  have h3 : untilVote r u (m + 1) ≤ i + 1 := by
    by_contra hn
    exact hb.once m u hu _ X h2 X (List.take_subset_take_left _ (by omega) hX)
  rw [(voting_within u m).1] at hk
  exact known_old (signing_blocks (fun a ha => ho a (List.take_subset_take_left _ h3 ha)) hk) (by omega)

/-! ### What honest validators sign -/

/-- Somebody who was honest then held a lock on `T` by time `t`, or could sign with it. -/
def HeldBy (r : TodayCalls.Run (nodes k c committee x)) (honest : Nat → Set V) (t : Nat) (T : B) : Prop := ∃ t' ≤ t, ∃ w ∈ honest t', (writes r).locked (Pq r) r.paper w t' T ∨ Lone r w t' T
omit [Finite V] in
theorem HeldBy.mono {t t' : Nat} {T T' : B} (h : HeldBy r honest t T) (ht : t ≤ t') (hT : T' ≤ T) : HeldBy r honest t' T' := by
  obtain ⟨a, h1, w, hw, h2⟩ := h
  rcases h2 with h2 | h2
  · exact ⟨a, h1.trans ht, w, hw, Or.inl (h2.imp (fun ⟨h5, X, h6, h7⟩ => ⟨h5, X, h6, hT.trans h7⟩) fun ⟨h5, y, h6, h7⟩ => ⟨h5, y, h6, hT.trans h7⟩)⟩
  · obtain ⟨n, i, y, h5, h6, h7, h8⟩ := h2
    exact ⟨a, h1.trans ht, w, hw, Or.inr ⟨n, i, y, h5, h6, h7, hT.trans h8⟩⟩

include hx h ha hk hc hb

/-- **An honest validator votes to leave a height with a block below a lock of the chain**, of this
time or before. If it signs for its root, somebody signed for the root before. -/
theorem signed_at :
    ∀ t, ∀ u ∈ honest t, ∀ i, r.OwnFirst u t i → ∀ e T, (r.within u t i).MaySign (t / 4) e T → HeldBy r honest t T ∨ T ≤ ⊥ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rintro u hu i₀ ho e T ⟨C, h1, -, h2⟩
    have hT : T ≤ C := h2.1.1
    rcases h1 with ⟨L, ⟨i, hL, hl⟩, h3⟩ | rfl
    · obtain ⟨t', h4, -, h5⟩ := (held_sign h ha hk hc ho (i, L) hL hl).below (hT.trans h3)
      exact Or.inl ⟨t', h4, u, hb.less _ _ h4 hu, h5⟩
    have hsane : Sane x (r.within u t i₀).known := ((fine (r := r) u t).2 i₀).sane
    rcases hsane.root with h0 | ⟨b, hb', e', hf⟩
    · exact Or.inr (hT.trans h0.le)
    obtain ⟨hne, hs⟩ := hb.decided b _ (hx.rules.decided hf)
    obtain ⟨τ, h3, h4⟩ := (signing_blocks ho hb').resolve_left hne
    obtain ⟨t₂, h5, u', hu', i', ho', h6⟩ := hs u τ h4
    exact (ih t₂ (by omega) u' hu' i' ho' _ _ h6).imp (fun h7 => h7.mono (by omega) hT) hT.trans

/-- What honest validators signed for on a chain, somebody held a lock on before a node had the chain. -/
theorem before_block {v : V} {t : Nat} {b : B} (hv : b = ⊥ ∨ ∃ τ ≤ t, r.own v τ = some b ∨ .block b ∈ r.calls v τ) {p : Nat × B} (hne : b ≠ ⊥) (hs : r.SignedOn honest b p) :
    ∃ t' < t, HeldBy r honest t' p.2 ∨ p.2 ≤ ⊥ := by
  obtain ⟨τ, h1, h2⟩ := hv.resolve_left hne
  obtain ⟨t₂, h3, u, hu, i, ho, h4⟩ := hs v τ h2
  exact ⟨t₂, by omega, signed_at hx h ha hk hc hb t₂ u hu i ho _ _ h4⟩

/-- What was signed before a slot was locked by its start. -/
theorem old_locked {n : Nat} {b : B} (ho : Old r n b) {p : Nat × B} (hne : b ≠ ⊥) (hs : r.SignedOn honest b p) :
    ∃ t' ≤ 4 * n, ∃ w, (writes r).locked (Pq r) r.paper w t' p.2 ∨ p.2 ≤ (r.knows w t').root := by
  obtain ⟨v, τ, h1, h2⟩ := ho.resolve_left hne
  obtain ⟨t, h3, ⟨t', h4, w, -, h5 | h5⟩ | h4⟩ := before_block hx h ha hk hc hb (v := v) (Or.inr ⟨τ, le_rfl, h2⟩) hne hs
  · exact ⟨t', by omega, w, Or.inl h5⟩
  · exact ⟨t' + 1, by omega, w, Or.inl h5.locked⟩
  · exact ⟨0, by omega, v, Or.inr (h4.trans bot_le)⟩

/-- What honest validators signed for on a chain that a node has was locked before. -/
theorem signed_low {v : V} {t : Nat} {b : B} (hv : b ∈ r.paper.has v t) {p : Nat × B} (hne : b ≠ ⊥) (hs : r.SignedOn honest b p) :
    ∃ t' < t, ∃ w, (writes r).signs (Pq r) r.paper w t' p.2 ∨ p.2 ≤ (r.knows w t').root := by
  obtain ⟨t', h1, ⟨t₂, h2, w, -, h3 | h3⟩ | h2⟩ := before_block hx h ha hk hc hb (from_blocks (at_fine v t) hv) hne hs
  · exact ⟨t₂, by omega, w, Or.inl (Or.inl h3)⟩
  · exact ⟨t₂, by omega, w, Or.inl (Or.inr h3.written)⟩
  · exact ⟨t', h1, v, Or.inr (h2.trans bot_le)⟩

theorem tied :
    Backed x.record x.justified r.knows ((writes r).signs (Pq r) r.paper) r.paper enough where
  grows := hx.grows
  justifies := hx.justifies
  same := fun _ _ => rfl
  knows := ⟨fun v t => (at_fine v t).sane.finite, fun v t => (at_fine v t).sane.below⟩
  genesis := fun v t => (at_fine v t).sane.genesis
  root := fun v t => (at_fine v t).sane.root
  pair := fun v t => (at_fine v t).sane.pair
  signed := fun _ _ _ _ _ _ _ hu => hu.elim
  backed := fun _ _ b hv p hp =>
    let ⟨hne, hs⟩ := hb.decided b p hp
    signed_low hx h ha hk hc hb hv hne hs

/-- **What a voter knows when it votes rests on no early confirmation of its slot.** Who signs with one is the whole committee, so it is this voter. -/
theorem first_low (s : Nat) (v : V) (hv : v ∈ r.voters s) (b : B) (hk' : b ∈ r.paper.has v (4 * s + 1)) {p : Nat × B} (hne : b ≠ ⊥) (hs : r.SignedOn honest b p) :
    ∃ t' ≤ 4 * s, ∃ w, (writes r).locked (Pq r) r.paper w t' p.2 ∨ p.2 ≤ (r.knows w t').root := by
  obtain ⟨t', h1, ⟨t₂, h2, w, hw, h3 | h3⟩ | h2⟩ := before_block hx h ha hk hc hb (from_blocks (at_fine v (4 * s + 1)) hk') hne hs
  · exact ⟨t₂, by omega, w, Or.inl h3⟩
  · obtain ⟨n, hn⟩ : ∃ n, t₂ = 4 * n + 4 := let ⟨n, _, _, h, _⟩ := h3; ⟨n, h⟩
    subst hn
    rcases Nat.lt_or_ge (n + 1) s with h4 | h4
    · exact ⟨_, by omega, w, Or.inl h3.locked⟩
    obtain rfl : s = n + 1 := by omega
    have h5 := (lone_old ha hb hw h3 (voting_fine w n).sane.genesis).1
    obtain rfl : v = w := by have := ha.members _ (Or.inl hv); rwa [h5] at this
    have hk' : b ∈ (r.at v (4 * n + 5)).known.chains := hk'
    rw [at_vote] at hk'
    exact old_locked hx h ha hk hc hb (lone_old ha hb hw h3 hk').2 hne hs
  · exact ⟨0, by omega, v, Or.inr (h2.trans bot_le)⟩

theorem first (s : Nat) (v : V) (hv : v ∈ r.voters s) (b : B) (hk' : b ∈ r.paper.has v (4 * s + 1)) (p : Nat × B) (hp : x.record.Decided x.justified enough b p) :
    ∃ t' ≤ 4 * s, ∃ w, (writes r).locked (Pq r) r.paper w t' p.2 ∨ p.2 ≤ (r.knows w t').root :=
  let ⟨hne, hs⟩ := hb.decided b p hp
  first_low hx h ha hk hc hb s v hv b hk' hne hs

/-- **The chain that justified what a node finalizes** 1 delay into a slot is older than this slot, if somebody confirmed a block alone in it, and the others of this slot are few. -/
theorem justified_old {n i : Nat} {u w : V} {T b : B} (hw : w ∈ honest (4 * n + 4)) (hl : Lone r w (4 * n + 4) T) (ho : r.OwnFirst u (4 * n + 5) i)
    (hv : (∃ L ∈ (nodes k c committee x).keeper.holds (r.within u (4 * n + 5) i).locks ((4 * n + 5) / 4), b ≤ L.block) ∨ b ≤ (r.within u (4 * n + 5) i).known.root) : Old r (n + 1) b ∨ (committee (n + 1)).ncard ≤ 2 * (r.others (n + 1)).ncard := by
  rcases hv with ⟨L, ⟨a, hL, h1⟩, h2⟩ | h2
  · rcases (slot_from h (by omega) u n).2.2 i (a, L) hL (by dsimp only; omega) with ⟨M, h3, h4⟩ | ⟨y, h3, h4⟩
    · exact Or.inl (held_old h ha hk hc (held_stock h3 le_rfl (by omega)) (by omega) (h2.trans h4))
    -- it confirmed the block early, on the vote of this one member
    obtain ⟨t, j, ht, -, h5⟩ := all_from h3
    obtain ⟨z, hz, X, a, h6, -, h7⟩ := write_voter ha h5
    rw [show (t + 1) / 4 = n + 1 by omega] at hz h6
    have hone := (lone_old ha hb hw hl (voting_fine w n).sane.genesis).1
    rw [hone] at hz
    obtain rfl := Set.mem_singleton_iff.1 hz
    have h9 := (late_votes u t).2 (j + 1) _ _ h6
    have h10 := ((fine (r := r) u t).2 (j + 1)).votes _ _ h6
    have h13 := from_calls h10.2
    -- if this member is no voter of the slot, it is one of the others
    rcases (h.genuine u _ (n + 1) z X (by dsimp only at h9; omega) (by have := h10.1; dsimp only at this; omega) h13).1 with hv | ho'
    swap
    · refine Or.inr ?_
      have := (Set.ncard_pos (Set.toFinite _)).2 ⟨z, ho'⟩
      rw [hone, Set.ncard_singleton]
      omega
    have h8 := hb.alone n z hw hv hone u _ X (by dsimp only at h9; omega) (by have := h10.1; dsimp only at this; omega) h13
    exact Or.inl (lone_old ha hb hw hl ((voting_fine z n).sane.below _ h8 _ (h2.trans (h4.trans h7)))).2
  · rcases ((fine (r := r) u (4 * n + 5)).2 i).sane.root with h0 | ⟨d, hd, e, hf⟩
    · exact Or.inl (Or.inl (le_bot_iff.1 (h2.trans h0.le)))
    obtain ⟨hne, hs⟩ := hb.decided d _ (hx.rules.decided hf)
    obtain ⟨t, h3, ⟨t', h4, z, -, h5⟩ | h4⟩ := before_block hx h ha hk hc hb (signing_blocks ho hd) hne hs
    · exact Or.inl (held_old (w := z) h ha hk hc ⟨t', le_rfl, by omega, h5⟩ (by omega) h2)
    · exact Or.inl (Or.inl (le_bot_iff.1 (h2.trans h4)))

/-- **When somebody votes to finalize a block**, those that justified it had locks before, or right then in a slot whose others are not few (`Timed.finalizes`). -/
theorem justified_low {u : V} {t₁ i : Nat} (ho : r.OwnFirst u t₁ i) {b' : B} (hb' : b' ∈ (r.within u t₁ i).known.chains)
    (hj : (∃ L ∈ (nodes k c committee x).keeper.holds (r.within u t₁ i).locks (t₁ / 4), b' ≤ L.block) ∨ b' ≤ (r.within u t₁ i).known.root) {p : Nat × B} (hne : b' ≠ ⊥) (hs : r.SignedOn honest b' p) :
    ∃ t'', (t'' < t₁ ∨ t'' = t₁ ∧ ∃ s, t₁ = 4 * s + 1 ∧ (committee s).ncard ≤ 2 * (r.others s).ncard) ∧ ∃ w, (writes r).locked (Pq r) r.paper w t'' p.2 ∨ p.2 ≤ (r.knows w t'').root := by
  obtain ⟨t', h5, ⟨t₂, h6, w, hw, h7 | h7⟩ | h6⟩ := before_block hx h ha hk hc hb (signing_blocks ho hb') hne hs
  · exact ⟨t₂, Or.inl (by omega), w, Or.inl h7⟩
  · rcases Nat.lt_or_ge (t₂ + 1) t₁ with h8 | h8
    · exact ⟨_, Or.inl h8, w, Or.inl h7.locked⟩
    -- it signs 1 delay after the start of the slot
    obtain ⟨n, hn⟩ : ∃ n, t₂ = 4 * n + 4 := let ⟨n, _, _, h, _⟩ := h7; ⟨n, h⟩
    subst hn
    obtain rfl : t₁ = 4 * n + 5 := by omega
    rcases justified_old hx h ha hk hc hb hw h7 ho hj with hold | weak
    · obtain ⟨t₃, h9, h10⟩ := old_locked hx h ha hk hc hb hold hne hs
      exact ⟨t₃, Or.inl (by omega), h10⟩
    · exact ⟨_, Or.inr ⟨rfl, n + 1, rfl, weak⟩, w, Or.inl h7.locked⟩
  · exact ⟨t', Or.inl h5, u, Or.inr (h6.trans bot_le)⟩

theorem finalizes (v : V) (t : Nat) (b : B) (hv : b ∈ r.paper.has v t) (p : Nat × B) (hF : x.record.final b = some p) :
    ∃ t' < t, ∃ t'', (t'' < t' ∨ t'' = t' ∧ ∃ s, t' = 4 * s + 1 ∧ (committee s).ncard ≤ 2 * (r.others s).ncard) ∧ ∃ w, (writes r).locked (Pq r) r.paper w t'' p.2 ∨ p.2 ≤ (r.knows w t'').root := by
  obtain ⟨τ, h1, h2⟩ := (from_blocks (at_fine v t) hv).resolve_left (hb.decided b p (hx.rules.decided hF)).1
  obtain ⟨t₁, h3, u, i, ho, b', hb', hj, hne, hs⟩ := hb.finalized b p hF v τ h2
  exact ⟨t₁, by omega, justified_low hx h ha hk hc hb ho hb' hj hne hs⟩

end

/-! ### All together -/

theorem refines [Finite V] {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) : (outcome r).Refines ((writes r).outcome (Pq r) r.paper) where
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

theorem rule [Finite V] {finals : V → Nat → Set (Nat × B)} {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) (ha : Assumed r committee finals enough) (hk : 1 ≤ k) :
    (writes r).Rule (La k c committee) (lim r) (Fresh.fast k c) cnt committee twoProposals r.paper where
  members := ha.members
  direct := direct_ok hx ha.direct
  start := start_ok
  genuine := genuine_ok h
  own := own_ok
  may := fun v s => may_ok h hk v s
  must := fun _ _ h1 h2 _ h3 h4 h5 h6 => must_ok hx h ha hk h1 h2 h3 h4 h5 h6
  order := order_ok ha

end Link

open Chain Finality Framed Node TodayCalls

/-- Some validator is on a committee. -/
theorem Assumed.someone {V B : Type} [PartialOrder B] [OrderBot B] {P : TodayCalls.Parts V B} {r : TodayCalls.Run P} {committee : Nat → Set V} {finals : V → Nat → Set (Nat × B)} {enough : B → Set V → Prop}
    (ha : Assumed r committee finals enough) : Nonempty V := (Set.nonempty_of_ncard_ne_zero (ha.peopled 0).ne').to_type

/-- **For a fixed set the numbers give what nodes need** of the quorum rule. -/
theorem Assumed.backed {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {P : TodayCalls.Parts V B} {r : TodayCalls.Run P} {committee : Nat → Set V} {finals : V → Nat → Set (Nat × B)}
    (ha : Assumed r committee finals) (hx : P.text.Valid) (h : r.Follows) (hq : 3 * r.honestᶜ.ncard < 2 * Nat.card V) : NodesBacked r committee (fun _ => r.honest) (twoThirds V B) where
  decided := h.backed hx hq
  less _ _ _ := le_rfl
  finalized b p hF v t hb := by
    obtain ⟨u, hu, hv⟩ := honest_in (hx.rules.finalize b p.1 p.2 hF).2.2.2.2 hq
    obtain ⟨t', h1, h2⟩ := ha.unforged v t b hb u hu p hv
    obtain ⟨i, ho, b', hb', hj, hp⟩ := ha.justified u hu t' p h2
    obtain ⟨y, hy, hs⟩ := honest_in hp hq
    refine ⟨t', h1, u, i, ho, b', hb', hj, fun e => ?_, fun w τ hw => ?_⟩
    · rw [e, hx.genesis.1] at hs; exact hs.elim
    · obtain ⟨t₂, h3, h4⟩ := h.unforged w τ b' hw y hy _ hs
      obtain ⟨-, i', h5⟩ := h.signed y hy t₂ _ h4
      exact ⟨t₂, h3, y, hy, i', h5⟩
  once s u hu t X hX := (ha.casts s u hu u t X hX).2
  alone s u hu _ _ v t X _ _ hX := (ha.casts s u hu v t X hX).1

/-- **The run of the chain in a run of the nodes is a run of today's Goldilocks with optimistic
confirmation on paper**, with the same outcome. -/
theorem quickNodesRun : QuickNodesRun := by
  intro V B _ _ _ k c committee x r finals honest enough hk hc hx h ha hb
  refine ⟨⟨⟨⟨fun v s d _ w hw => Link.moments_ok v s d w hw, fun _ _ _ _ _ _ _ _ hu => hu.elim, fun _ _ _ _ _ _ _ hu => hu.elim⟩, Link.first hx h ha hk hc hb, Link.finalizes hx h ha hk hc hb⟩, hx.ranks,
    Link.follows hx h (by omega), Link.rule hx h ha (by omega), hx.rules, Link.tied hx h ha hk hc hb⟩,
    Link.refines hx h hk hc, fun v t => ?_⟩
  change _ ⊆ (r.at v (t + 1)).known.chains
  by_cases h1 : t % 4 = 1
  · rw [at_id (by omega)]; exact (later_state v (Nat.le_succ t)).1.grows.1
  · have := ((at_later h v (Nat.le_succ t)).1 h1).grows.1
    rwa [at_id h1] at this

/-- **For a fixed set** the votes themselves are those of the honest. -/
theorem quickRuns {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {x : Text V B} {r : TodayCalls.Run (nodes k c committee x)} {finals : V → Nat → Set (Nat × B)}
    (hk : 2 ≤ k) (hc : 2 ≤ c) (hx : x.Valid) (h : r.Follows) (ha : Assumed r committee finals) (hq : 3 * r.honestᶜ.ncard < 2 * Nat.card V) :
    Runs k c committee x.rank r.paper x.record x.justified r.knows r.honest (writes r) := by
  have hb := ha.backed hx h hq
  obtain ⟨R, -⟩ := quickNodesRun V B k c committee x r finals _ _ hk hc hx h ha hb
  refine ⟨⟨R.moments, fun s v hv b hb' e T u hu hl => ?_, fun v t b hv e T u hu hl => ?_⟩, R.ranks, R.chain, R.quick, R.finality, { R.tied with signed := fun v t b hv e T u hu hl => ?_ }, hq⟩
  · obtain ⟨hne, hs⟩ := h.signedOn hx hu hl
    exact Link.first_low (p := (e, T)) hx h ha hk hc hb s v hv b hb' hne hs
  · rcases from_blocks (at_fine v t) hv with rfl | ⟨τ, h1, h2⟩
    · exact (ha.genesis.subset hl).elim
    obtain ⟨t₁, h3, h4⟩ := ha.unforged v τ b h2 u hu _ hl
    obtain ⟨i, ho, b', hb', hj, hp⟩ := ha.justified u hu t₁ _ h4
    refine ⟨t₁, by omega, b', hp, fun y hy hl' => ?_⟩
    obtain ⟨hne, hs⟩ := h.signedOn hx hy hl'
    exact Link.justified_low (p := (e, T)) hx h ha hk hc hb ho hb' hj hne hs
  · obtain ⟨hne, hs⟩ := h.signedOn hx hu hl
    exact Link.signed_low (p := (e, T)) hx h ha hk hc hb hv hne hs

end Consensus.Layers.Optimistic
end
