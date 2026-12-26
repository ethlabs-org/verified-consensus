module
public import ConsensusLeanTest.Layers.Check.TodayNodeRun
public import ConsensusLeanTest.Layers.Check.Nodes

@[expose] public section

/-! # A check of the step from nodes: the rules, the outcome, and what nodes know

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.TodayNode

open Chain Finality Framed Node

variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {x : Text V B} {r : Run (goldilocks k c committee x)}

/-- The parts of the chain. -/
noncomputable abbrev Pp (k c : Nat) (committee : Nat → Set V) (x : Text V B) (r : Run (goldilocks k c committee x)) : Chain.Parts V B :=
  Today.goldilocks k c committee x.rank (lim r) r.paper.domain

theorem awake_eq {P : Parts V B} {r : Run P} (s : Nat) : r.paper.awake s = r.awake s := by
  ext v
  change v ∈ r.upTo s (r.at v (4 * s + 6)) ↔ _
  rw [at_id (by omega)]
  exact Iff.rfl

/-! ### Heads -/

/-- Until its vote a node has the locks from the count before. -/
theorem before_vote (h : r.Follows) {v : V} {s : Nat} :
    (lk r v (r.at v (4 * s + 5) - 1)).locks = (lk r v (4 * s + 2)).locks := by
  have i3 : Idle r v (4 * s + 2) := (step_cases h v (4 * s + 2)).resolve_right fun ⟨_, m, _, _, h'⟩ => by omega
  rcases at_cases (r := r) v (4 * s + 5) with ⟨h1, h2⟩ | ⟨-, h2, h1⟩ <;> rw [h1]
  · have i4 : Idle r v (4 * s + 3) := (step_cases h v (4 * s + 3)).resolve_right fun ⟨_, m, _, _, h'⟩ => by
      rcases h' with ⟨-, h', -⟩ | h'
      · exact h2 (by omega) (show (r.state v (4 * s + 3 + 1)).voted by rw [h']; trivial)
      · omega
    exact (idle_lk i4).1.trans (idle_lk i3).1
  · exact (idle_lk i3).1

/-- What binds a vote. -/
theorem vote_binds (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s (r.at v (4 * s + 5))) :
    (goldilocks k c committee x).keeper.binds (r.state v (r.at v (4 * s + 5))).locks s = (Pp k c committee x r).binds r.paper v s (r.paper.view twoProposals v s) := by
  have K := kept h v s
  have e := (settled_lk h hu).1
  rw [before_vote h] at e
  change Lock.block '' (lk r v (r.at v (4 * s + 5))).before s = Lock.block '' (_ '' (Lk k c committee r).held v (did r v) s)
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

/-- **A voter's head** is that of the chain. -/
theorem vote_head (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s (r.at v (4 * s + 5))) {H : B} :
    (r.state v (r.at v (4 * s + 5))).IsVoteHead s H ↔ r.paper.Head (Pp k c committee x r) v s (r.paper.view twoProposals v s) H := by
  have e : ((r.state v (r.at v (4 * s + 5))).limits.inside ((r.state v (r.at v (4 * s + 5))).domain s)) = forHead (lim r) r.paper.domain v s (4 * s + 5) := by
    rw [forHead_vote, domain_eq h]; rfl
  unfold State.IsVoteHead State.IsHead
  rw [e, vote_binds h hu, (settled_lk h hu).2.2.1]
  exact Iff.rfl

theorem start_locks (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s (4 * s + 4)) : (r.state v (4 * s + 4)).atStart = (r.state v (4 * s + 3)).locks := by
  obtain ⟨n, e, hn⟩ := entry h v (4 * s + 3) (hu _ (by omega) (by omega))
  obtain rfl : n = r.state v (4 * s + 3) := (e.resolve_right fun h' => h'.1 (hu _ (by omega) (by omega))).2
  have hs := sane h v (4 * s + 3)
  have a1 := (act_view (r.state v (4 * s + 3)) (4 * s + 3 + 1) (r.blocks v (4 * s + 3 + 1)) (r.arrives v (4 * s + 3 + 1)) hs).2.2.2.2.2.2
  have a2 := (before_got (r.state v (4 * s + 3)) (4 * s + 3 + 1) (r.blocks v (4 * s + 3 + 1)) hs).same.2.2.2.2.2.2.2.2
  rw [← hn] at a1
  refine a1.trans (a2.trans ?_)
  rw [ite_eq_left (by omega)]
  rfl

/-- **A proposer's head** is that of the chain. -/
theorem propose_head (h : r.Follows) {p : V} {s : Nat} (hu : p ∈ r.upTo s (4 * s + 4)) {Q : Proposal V B} (hQ : (r.state p (4 * (s + 1))).MayPropose s Q) :
    Q.votes = r.paper.look p s 4 (4 * s + 4) ∧ Q.parent < Q.block ∧ r.paper.Head (Pp k c committee x r) p s Q.votes Q.parent := by
  obtain ⟨h1, h2, h3⟩ := hQ
  have a4 : r.at p (4 * s + 4) = 4 * (s + 1) + 0 := at_id (by omega)
  have hv : Q.votes = r.paper.look p s 4 (4 * s + 4) := h1.trans (had_look h (d := 4) (e := 0) (by omega) hu (by omega) (by omega) a4)
  refine ⟨hv, h2, ?_⟩
  have i3 : Idle r p (4 * s + 2) := (step_cases h p (4 * s + 2)).resolve_right fun ⟨_, m, _, _, h'⟩ => by omega
  have e : (r.state p (4 * (s + 1))).atStart = lk r p (4 * s + 2) := (start_locks h hu).trans ((idle_lk i3).2.1 (hu _ (by omega) (by omega)) (hu _ (by omega) (by omega)))
  have el : (r.state p (4 * (s + 1))).limits = lim r p (4 * s + 4) := (lim_at a4).symm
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
theorem result_eq (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.awake s) : r.paper.result v s = (r.state v (4 * s + 6)).result ∧
    let found := {D | (lim r v (4 * s + 6)).root ≤ D ∧ Majority (fun _ A => A.ncard) s (r.paper.look v s 2 (4 * s + 6)).resolved (r.paper.seen v s 6) D}
    r.paper.result v s = if h : ∃ R, IsGreatest found R then some h.choose else none := by
  have e0 : r.paper.result v s = (r.state v (4 * s + 6)).result := ite_eq_left hu
  refine ⟨e0, ?_⟩
  obtain ⟨m, h1, h2, h3⟩ := count_step h hu
  obtain ⟨-, -, -, r4, -⟩ := h1.reads
  have e1 : r.at v (4 * s + 6) = 4 * (s + 1) + 2 := at_id (by omega)
  have a1 : m.had s 2 (4 * s + 6) = r.paper.look v s 2 (4 * s + 6) := (r4 _ _ _).symm.trans (had_look h (d := 2) (t := 4 * s + 6) le_rfl hu le_rfl (by omega) e1)
  have a2 : by' m.last 6 = r.paper.seen v s 6 := (congrArg (by' · 6) h1.2.1).symm.trans (heard_all h (d := 6) le_rfl hu (by omega))
  have a3 : m.known.root = (lim r v (4 * s + 6)).root := by
    rw [lim_at (r := r) (t := 4 * s + 6) (at_id (by omega))]
    exact (congrArg Known.root h1.2.2.2.2.1).symm
  dsimp only
  rw [e0, h3, ← a1, ← a2, ← a3]
  rfl

/-- With a result a node trims its locks, those that it had and new ones. -/
theorem count_locks (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.awake s) (hr : r.paper.result v s ≠ none) :
    ∃ W : Set (Nat × Lock B), (∀ y ∈ W, y.1 = s) ∧ (lk r v (4 * s + 6)).locks =
      (fun y : Nat × Lock B => (y.1, (lim r v (4 * s + 6)).pull y.2 y.2)) '' ({y ∈ (lk r v (4 * s + 5)).locks | s < y.2.last} ∪ W) := by
  refine ⟨{y | y.1 = s ∧ y.2 ∈ (Today.locks (fun _ A => A.ncard) committee k c).writes s ((lk r v (4 * s + 5)).past s (r.paper.notes v s))
    {L | ∃ i < s, (i, L) ∈ (fun y : Nat × Lock B => (y.1, (lim r v (4 * s + 6)).pull y.2 y.2)) '' {y ∈ (lk r v (4 * s + 5)).locks | s < y.2.last}}}, fun y hy => hy.1, ?_⟩
  rw [count_lk h hu]
  exact ite_eq_right hr

/-- The locks that stop what a node outputs are those of the chain, if it has a result. -/
theorem count_binds (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.awake s) (hr : r.paper.result v s ≠ none) :
    (goldilocks k c committee x).keeper.binds (r.state v (4 * s + 6)).locks s = (Pp k c committee x r).vetoes r.paper v s := by
  obtain ⟨o5, b5⟩ := next_lk h (kept h v s)
  have hset : v ∈ r.paper.up s 5 := fun t h1 h2 => hu t h1 (by have := (at_le (r := r) v (4 * s + 5)).1; omega)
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
    rw [lim_at (r := r) (t := 4 * s + 6) (at_id (by omega))]; rfl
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
    · have hu : v ∈ r.awake s := by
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

/-- Who has voted at the start of a slot had a proposal on its head. -/
theorem early_goal (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s (4 * s + 4)) (hv : (r.state v (4 * s + 4)).voted) :
    ∃ Q ∈ (r.state v (4 * s + 4)).votable s, (r.state v (4 * s + 4)).IsVoteHead s Q.parent := by
  obtain ⟨n, e, hn⟩ := entry h v (4 * s + 3) (hu _ (by omega) (by omega))
  obtain rfl : n = r.state v (4 * s + 3) := (e.resolve_right fun h' => h'.1 (hu _ (by omega) (by omega))).2
  have hs := sane h v (4 * s + 3)
  have hj : Joined (r.state v (4 * s + 3)) (4 * s + 3 + 1) :=
    ⟨by omega, by rw [show (4 * s + 3 + 1) / 4 - 1 = s by omega]; exact (since_iff h (hu _ (by omega) (by omega)) (by omega)).2 fun t h1 h2 => hu t h1 (by omega)⟩
  have hb := (before_got (r.state v (4 * s + 3)) (4 * s + 3 + 1) (r.blocks v (4 * s + 3 + 1)) hs).same.2.2.2.2.2.2.1
  replace hb := hb.trans (congrArg State.voted (ite_eq_left (show (4 * s + 3 + 1) % 4 = 0 by omega)))
  rcases act_eq (r.state v (4 * s + 3)) (4 * s + 3 + 1) (r.blocks v (4 * s + 3 + 1)) (r.arrives v (4 * s + 3 + 1)) hs with
    ⟨h1, -⟩ | ⟨-, ⟨-, h2, e1⟩ | ⟨-, -, e1⟩ | h' | h' | h' | h'⟩
  · exact absurd hj h1
  · rw [show (4 * s + 3 + 1) / 4 - 1 = s by omega] at h2 e1
    obtain ⟨Q, hQ, h3⟩ := h2
    have e2 := hn.trans e1
    rw [show 4 * s + 4 = 4 * s + 3 + 1 by omega, e2]
    exact ⟨Q, hQ, h3⟩
  · have e2 := hn.trans e1
    rw [show 4 * s + 4 = 4 * s + 3 + 1 by omega, e2] at hv
    exact (hb.mp (show ((if (4 * s + 3 + 1) % 4 = 0 then (r.state v (4 * s + 3)).turn else r.state v (4 * s + 3)).getBlocks (4 * s + 3 + 1) (r.blocks v (4 * s + 3 + 1))).voted from hv)).elim
  all_goals omega

theorem offers_ok (h : r.Follows) (v : V) : ∀ t, ∀ Q ∈ (r.state v t).offers, Q.parent < Q.block := by
  have key : ∀ (n : State (goldilocks k c committee x)) t, Sane x n.known → (∀ Q ∈ n.offers, Q.parent < Q.block) →
      ∀ Q ∈ (n.act t (r.blocks v t) (r.arrives v t)).offers, Q.parent < Q.block := by
    intro n t hs hn Q hQ
    rw [(act_view n t (r.blocks v t) (r.arrives v t) hs).2.2.1] at hQ
    rcases hQ with hQ | hQ
    · rw [(before_got n t (r.blocks v t) hs).same.2.2.1] at hQ
      split at hQ
      · exact absurd hQ (Set.notMem_empty Q)
      · exact hn Q hQ
    · exact (h.offers v t _ Q hQ).1
  intro t
  induction t with
  | zero => rw [h.first v]; exact key _ 0 (fresh_sane (P := goldilocks k c committee x)) fun Q hQ => absurd hQ (Set.notMem_empty Q)
  | succ t ih =>
    by_cases hu : r.up v (t + 1)
    · obtain ⟨n, e, hn⟩ := entry h v t hu
      rw [hn]
      refine key n _ (e.known.1 ▸ sane h v t) ?_
      rcases e with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ih
      · exact fun Q hQ => absurd hQ (Set.notMem_empty Q)
    · rw [h.sleeps v t hu]; exact ih

theorem seen_mono {v : V} {s d d' : Nat} (hd : d ≤ d') : r.paper.seen v s d ⊆ r.paper.seen v s d' :=
  fun _ ⟨t, h1, h2, h3⟩ => ⟨t, h1, h2.trans (at_mono v (by omega)), h3⟩

theorem follows [Finite V] (hx : x.Valid) (h : r.Follows) : r.paper.Follows (Pp k c committee x r) where
  tree := hx.rules.tree
  start := h.start
  genuine := fun v s d y X ⟨t, _, _, _, ht⟩ => h.genuine v t s y X ht
  before := fun s d d' hd v hv t h1 h2 => hv t h1 (h2.trans (at_mono v (by omega)))
  keeps := fun s d' _ v _ d hd => seen_mono hd
  stores := fun v t t' ht => (grows h v (at_mono v ht)).1
  roots := fun _ _ => rfl
  climbs := fun v t t' ht => (grows h v (at_mono v ht)).2
  joined := fun s v hv => by
    have := (h.votes s v hv).1
    rwa [voteTime_eq] at this
  results := by
    classical
    intro s v hv C
    rw [awake_eq] at hv
    obtain ⟨-, e⟩ := result_eq h hv
    dsimp only at e
    rw [e]
    have hsub : (r.paper.look v s 2 (4 * s + 6)).resolved ⊆ r.paper.seen v s 6 := fun y hy => seen_mono (by omega) hy.1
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
  onParent := fun s v Q hQ => ⟨offers_ok h v _ Q hQ.1, hQ.2⟩
  votes := by
    intro s v hv
    obtain ⟨h1, H, h2, h3⟩ := h.votes s v hv
    rw [voteTime_eq] at h1 h2 h3
    have h2 := (vote_head h h1).1 h2
    have eo : (r.state v (r.at v (4 * s + 5))).votable s = r.paper.open (Pp k c committee x r) v s := by
      change {Q : Proposal V B | Q ∈ _ ∧ Q.block ∈ _} = {Q : Proposal V B | Q ∈ _ ∧ Q.block ∈ (forHead (lim r) r.paper.domain v s (4 * s + 5)).cross}
      rw [forHead_vote, domain_eq h]; rfl
    refine ⟨H, h2, eo ▸ h3, fun he => ?_⟩
    -- it went early, for a proposal on its head
    have he : (r.state v (4 * s + 4)).voted := he
    have ha : r.at v (4 * s + 5) = 4 * s + 4 := (at_cases v (4 * s + 5)).elim (fun h' => absurd he (h'.2 (by omega))) fun h' => h'.2.2
    have h1' := h1
    rw [ha] at h1'
    obtain ⟨Q, hQ, hh⟩ := early_goal h h1' he
    rw [show 4 * s + 4 = r.at v (4 * s + 5) from ha.symm] at hQ hh
    have hh := head_unique ((vote_head h h1).1 hh) h2
    rcases h3 with ⟨Q', hQ', -, h4⟩ | ⟨h4, -⟩
    · exact ⟨Q', hQ'.1, h4⟩
    · exact absurd hh (h4 Q hQ)
  proposes := by
    intro s p Q hl
    obtain ⟨h1, h2⟩ := h.proposes s p Q hl
    obtain ⟨h3, h4, h5⟩ := propose_head h h1 h2
    exact ⟨fun t a b => h1 t a (b.trans (at_le p _).1), h4, h3, Q.parent, h5, rfl⟩

/-! ### What honest validators sign -/

/-- Today's rules write no lock that binds no vote. -/
theorem writes_bind (hk : 2 ≤ k) (hc : 2 ≤ c) {j : Nat} {n : Past V B j} {H : Set (Lock B)} (hH : ∀ L ∈ H, j < L.last ∧ L.last ≤ j + k) :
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

/-- Without a count, each lock comes from one that the node had, by moving down. -/
theorem down (h : r.Follows) (v : V) {t : Nat} (ht : (t + 1) % 4 ≠ 2) : ∀ y ∈ (lk r v (t + 1)).locks, ∃ L, (y.1, L) ∈ (lk r v t).locks ∧ y.2.block ≤ L.block ∧ y.2.last = L.last := by
  intro y hy
  rcases step_cases h v t with hi | ⟨-, m, -, h2, ⟨-, h3, -⟩ | ⟨h3, -⟩⟩
  · exact ⟨y.2, (idle_lk hi).1 ▸ hy, le_rfl, rfl⟩
  · have e : lk r v (t + 1) = (goldilocks k c committee x).keeper.move m.locks m.limits ((t + 1) / 4 - 1) (m.view ((t + 1) / 4 - 1)) := congrArg State.locks h3
    rw [e, h2] at hy
    obtain ⟨L, h4, -, h5⟩ := hy
    exact ⟨L, h4, by rw [h5]; exact pull_le.1, by rw [h5]; exact pull_le.2.trans (backTo_le _ L).2⟩
  · exact absurd h3 ht
theorem downs (h : r.Follows) (v : V) (s : Nat) : ∀ d ≤ 3, ∀ y ∈ (lk r v (4 * s + 2 + d)).locks, ∃ L, (y.1, L) ∈ (lk r v (4 * s + 2)).locks ∧ y.2.block ≤ L.block ∧ y.2.last = L.last
  | 0, _, y, hy => ⟨y.2, hy, le_rfl, rfl⟩
  | d + 1, hd, y, hy => by
    obtain ⟨L, h1, h2, h3⟩ := down h v (t := 4 * s + 2 + d) (by omega) y hy
    obtain ⟨L', h4, h5, h6⟩ := downs h v s d (by omega) _ h1
    exact ⟨L', h4, h2.trans h5, h3.trans h6⟩

/-- What a node holds after a count comes from what it held before, or binds the next vote too. -/
theorem down_count [Finite V] (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) (v : V) (s : Nat) : ∀ y ∈ (lk r v (4 * s + 6)).locks,
    s + 2 ≤ y.2.last ∨ ∃ L, (y.1, L) ∈ (lk r v (4 * s + 5)).locks ∧ y.2.block ≤ L.block ∧ y.2.last = L.last := by
  classical
  intro y hy
  by_cases hu : v ∈ r.awake s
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
      obtain ⟨L₀, h5, -, h6⟩ := downs h v s 3 le_rfl _ (show (j, L') ∈ (lk r v (4 * s + 2 + 3)).locks from h2)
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
  · have i6 : Idle r v (4 * s + 5) := (step_cases h v (4 * s + 5)).resolve_right fun ⟨hf, _⟩ => hu (by
      have := hf.2
      rwa [show (4 * s + 5 + 1) / 4 - 1 = s by omega] at this)
    exact Or.inr ⟨y.2, (idle_lk i6).1 ▸ hy, le_rfl, rfl⟩

/-- **A lock that a node holds, in whatever way, lies below a lock of the chain**, of this time or
before. -/
theorem holds_lock [Finite V] (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) {u : V} {t : Nat} {L : Lock B} (hL : L ∈ (goldilocks k c committee x).keeper.holds (r.state u t).locks (t / 4)) :
    ∃ t' ≤ t, 2 ≤ t' ∧ ∃ X ∈ (Pp k c committee x r).holds r.paper u ((t' - 2) / 4), L.block ≤ X := by
  obtain ⟨i, hi, hl⟩ : ∃ i, (i, L) ∈ (lk r u t).locks ∧ t / 4 ≤ L.last := hL
  -- a lock of the node after the count of slot `s - 1` that binds a vote in slot `s + 1`
  have found : ∀ s, 4 * s + 2 ≤ t → ∀ L', (i, L') ∈ (lk r u (4 * s + 2)).locks → s < L'.last → L.block ≤ L'.block →
      ∃ t' ≤ t, 2 ≤ t' ∧ ∃ X ∈ (Pp k c committee x r).holds r.paper u ((t' - 2) / 4), L.block ≤ X := by
    intro s h1 L' h2 h3 h4
    have K := kept h u s
    refine ⟨4 * s + 2, h1, by omega, L'.block, ?_, h4⟩
    rw [show (4 * s + 2 - 2) / 4 = s by omega]
    refine ⟨L', ?_, rfl⟩
    change L' ∈ (Lk k c committee r).held u (did r u) s
    rw [← K.held]
    exact ⟨i, K.old _ h2, h2, h3⟩
  have empty : ∀ t ≤ 2, ∀ y, y ∉ (lk r u t).locks := fun t ht y hy => by rw [lk_first h u t ht] at hy; exact hy
  rcases Nat.lt_or_ge (t % 4) 2 with hd | hd
  · rcases Nat.eq_zero_or_pos (t / 4) with h0 | h0
    · exact absurd hi (empty t (by omega) _)
    · obtain ⟨s, hs⟩ : ∃ s, t / 4 = s + 1 := ⟨t / 4 - 1, by omega⟩
      obtain ⟨L', h1, h2, h3⟩ := downs h u s (t % 4 + 2) (by omega) (i, L) (by rwa [show 4 * s + 2 + (t % 4 + 2) = t by omega])
      exact found s (by omega) L' h1 (by have h3 : L.last = L'.last := h3; omega) h2
  · obtain ⟨L', h1, h2, h3⟩ := downs h u (t / 4) (t % 4 - 2) (by omega) (i, L) (by rwa [show 4 * (t / 4) + 2 + (t % 4 - 2) = t by omega])
    have h3 : L.last = L'.last := h3
    rcases hl.lt_or_eq with hl | hl
    · exact found (t / 4) (by omega) L' h1 (by omega) h2
    -- the last vote that it binds is the one of this slot
    rcases Nat.eq_zero_or_pos (t / 4) with h0 | h0
    · exact absurd h1 (empty _ (by omega) _)
    obtain ⟨s, hs⟩ : ∃ s, t / 4 = s + 1 := ⟨t / 4 - 1, by omega⟩
    rw [hs, show 4 * (s + 1) + 2 = 4 * s + 6 by omega] at h1
    rcases down_count h hk hc u s _ h1 with h4 | ⟨L₁, h4, h5, h6⟩
    · have h4 : s + 2 ≤ L'.last := h4
      omega
    · obtain ⟨L₂, h7, h8, h9⟩ := downs h u s 3 le_rfl (i, L₁) h4
      have h6 : L'.last = L₁.last := h6
      have h9 : L₁.last = L₂.last := h9
      exact found s (by omega) L₂ h7 (by omega) (h2.trans (h5.trans h8))

/-- An honest validator votes to leave a height with a block below a lock or a root of the chain. -/
theorem signed_at [Finite V] (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) {u : V} (hu : u ∈ r.honest) {t e : Nat} {T : B} (hs : (e, T) ∈ r.signs u t) :
    (∃ t' ≤ t, 2 ≤ t' ∧ ∃ X ∈ (Pp k c committee x r).holds r.paper u ((t' - 2) / 4), T ≤ X) ∨ T ≤ (r.state u t).known.root := by
  obtain ⟨-, C, -, h1, -, h2⟩ := h.signed u hu t _ hs
  rcases h1 with ⟨L, hL, h3⟩ | rfl
  · obtain ⟨t', a, b, X, hX, h4⟩ := holds_lock h hk hc hL
    exact Or.inl ⟨t', a, b, X, hX, h2.1.1.trans (h3.trans h4)⟩
  · exact Or.inr h2.1.1

theorem tied [Finite V] (hx : x.Valid) (h : r.Follows) (hk : 2 ≤ k) (hc : 2 ≤ c) (hq : 3 * r.honestᶜ.ncard < 2 * Nat.card V) :
    Tied x.record x.justified r.knows (Pp k c committee x r) r.paper r.honest where
  grows := hx.grows
  justifies := hx.justifies
  same := fun _ _ => rfl
  knows := ⟨fun v t => (sane h v _).finite, fun v t => (sane h v _).below⟩
  genesis := fun v t => (sane h v _).genesis
  root := fun v t => (sane h v _).root
  pair := fun v t => (sane h v _).pair
  signed := by
    -- a block with a vote that was signed at some time comes later
    have from' : ∀ {v t b u e T}, u ∈ r.honest → b ∈ (r.state v t).known.chains → (u, e, T) ∈ x.record.leaving b → ∃ t' < t, (e, T) ∈ r.signs u t' := by
      intro v t b u e T hu hb hl
      rcases from_blocks h v t b hb with rfl | ⟨τ, h1, h2⟩
      · rw [hx.genesis] at hl; exact hl.elim
      · obtain ⟨t', h3, h4⟩ := h.unforged v τ b h2 u hu _ hl
        exact ⟨t', by omega, h4⟩
    have read : ∀ {w t}, t % 4 ≠ 1 → (r.knows w t).root = (r.state w t).known.root := fun {w t} ht => by unfold Run.knows; rw [at_id ht]
    intro v t b hb e T u hu hl
    obtain ⟨t', h1, h2⟩ := from' hu (show b ∈ (r.state v (r.at v t)).known.chains from hb) hl
    have h1 : t' < t := h1.trans_le (at_le v t).1
    rcases signed_at h hk hc hu h2 with ⟨t₁, a1, a2, a3⟩ | h3
    · exact ⟨t₁, by omega, u, Or.inl ⟨a2, a3⟩⟩
    by_cases h4 : t' % 4 = 1
    swap
    · exact ⟨t', h1, u, Or.inr (by rw [read h4]; exact h3)⟩
    -- a voter may be read before it got this root. But then honest votes for the root are older still
    rcases (sane h u t').root with h0 | ⟨b', hb', e', hf⟩
    · exact ⟨0, by omega, u, Or.inr ((h3.trans h0.le).trans bot_le)⟩
    obtain ⟨u', hu', hs⟩ := honest_in (hx.rules.finalize b' e' _ hf).2.2.2.1 hq
    obtain ⟨t₂, h5, h6⟩ := from' hu' hb' hs
    rcases signed_at h hk hc hu' h6 with ⟨t₃, a1, a2, X, hX, a3⟩ | h7
    · exact ⟨t₃, by omega, u', Or.inl ⟨a2, X, hX, h3.trans a3⟩⟩
    by_cases h8 : t₂ % 4 = 1
    · refine ⟨t₂ + 1, by omega, u', Or.inr ?_⟩
      rw [read (by omega)]
      exact (h3.trans h7).trans (grows h u' (Nat.le_succ t₂)).2
    · exact ⟨t₂, by omega, u', Or.inr (by rw [read h8]; exact h3.trans h7)⟩

/-! ### The outcome -/

theorem got_eq (h : r.Follows) {v : V} {s d : Nat} (hd : d ≤ 6) (hu : v ∈ r.upTo s (4 * s + d)) (ha : r.at v (4 * s + d) = 4 * s + d) : r.got v s d = r.paper.seen v s d := by
  change by' (if d < 4 then _ else _) d = Heard r v s (r.at v (4 * s + d))
  rw [ha]
  split
  · next h4 => exact current_eq h h4 hu
  · obtain ⟨e, rfl⟩ : ∃ e, d = 4 + e := ⟨d - 4, by omega⟩
    have := last_eq h (d := 4 + e) (e := e) (by omega) (show v ∈ r.upTo s (4 * (s + 1) + e) from fun t h1 h2 => hu t h1 (by omega))
    rw [show 4 * s + (4 + e) = 4 * (s + 1) + e by omega]
    rw [this]
    congr 1
    omega

theorem onTime (h : r.Follows) {s : Nat} (hs : r.OnTime s) : r.paper.OnTime (Pp k c committee x r).toCount s := by
  have a2 : ∀ v, r.at v (4 * s + 2) = 4 * s + 2 := fun v => at_id (by omega)
  have up2 : ∀ {v}, v ∈ r.paper.up s 2 → v ∈ r.upTo s (4 * s + 2) := fun {v} hv => by
    have hv : v ∈ r.upTo s (r.at v (4 * s + 2)) := hv
    rwa [a2] at hv
  refine ⟨fun y hy v hv => ?_, fun y hy v hv hr => ?_, hs.majority⟩
  · rw [← got_eq h (by omega) (up2 hv) (a2 v)]; exact hs.votes y hy v (up2 hv)
  · change _ ∈ (r.state v (r.at v (4 * s + 2))).known.chains
    have hr : (r.state v (r.at v (4 * s + 2))).known.root ≤ r.vote s y := hr
    rw [a2] at hr ⊢
    exact hs.blocks y hy v (up2 hv) hr

theorem good (h : r.Follows) {s : Nat} (hs : r.Good s) : r.paper.Good (Pp k c committee x r).toCount s := by
  have up : ∀ {v d}, v ∈ r.paper.up s d → r.at v (4 * s + d) = 4 * s + d → v ∈ r.upTo s (4 * s + d) := fun {v d} hv ha => by
    have hv : v ∈ r.upTo s (r.at v (4 * s + d)) := hv
    rwa [ha] at hv
  -- between two times at which both nodes are read as they are
  have plain : ∀ d, 2 ≤ d → d ≤ 5 → ∀ v w, r.at v (4 * s + d) = 4 * s + d → r.at w (4 * s + (d + 1)) = 4 * s + (d + 1) → v ∈ r.paper.up s d → w ∈ r.paper.up s (d + 1) →
      Backed (r.paper.seen v s d) (r.paper.seen w s (d + 1)) ∧ ∀ b ∈ r.paper.has v (4 * s + d),
        (Pp k c committee x r).root w (4 * s + (d + 1)) ≤ b → b ∈ r.paper.has w (4 * s + (d + 1)) := by
    intro d h1 h2 v w av aw hv hw
    refine ⟨?_, fun b hb hr => ?_⟩
    · rw [← got_eq h (by omega) (up hv av) av, ← got_eq h (by omega) (up hw aw) aw]
      exact hs.relay d h1 h2 v (up hv av) w (up hw aw)
    · change b ∈ (r.state v (r.at v (4 * s + d))).known.chains at hb
      change (r.state w (r.at w (4 * s + (d + 1)))).known.root ≤ b at hr
      change b ∈ (r.state w (r.at w (4 * s + (d + 1)))).known.chains
      rw [av] at hb
      rw [aw] at hr ⊢
      exact hs.relayed d h1 h2 v (up hv av) w (up hw aw) b hb hr
  refine { onTime h hs.toOnTime with relay := fun d h1 h2 v hv w hw he => ?_, earlier := fun i hi y hy v hv hr => ?_, proposal := fun y hy v hv he hr => ?_ }
  · by_cases h5 : d = 5
    · subst h5
      have aw : r.at w (4 * s + 6) = 4 * s + 6 := at_id (by omega)
      rcases at_cases (r := r) v (4 * s + 5) with ⟨av, -⟩ | ⟨-, -, av⟩
      · exact plain 5 (by omega) le_rfl v w av aw hv hw
      -- it was read when it voted early, a delay before
      have hw6 := up hw aw
      have hv4 : v ∈ r.upTo s (4 * s + 4) := by
        have hv : v ∈ r.upTo s (r.at v (4 * s + 5)) := hv
        rwa [av] at hv
      have hw5 : w ∈ r.upTo s (4 * s + 4 + 1) := fun t a b => hw6 t a (by omega)
      have a4 : r.at v (4 * s + 4) = 4 * s + 4 := at_id (by omega)
      have e4 : r.paper.seen v s 5 = r.paper.seen v s 4 := by
        change Heard r v s (r.at v (4 * s + 5)) = Heard r v s (r.at v (4 * s + 4))
        rw [av, a4]; rfl
      refine ⟨?_, fun b hb hr => ?_⟩
      · rw [e4, ← got_eq h (by omega) hv4 a4]
        refine (hs.relay 4 (by omega) (by omega) v hv4 w hw5).trans (backed_of fun y hy => ?_)
        have e5 : r.got w s 5 = Heard r w s (4 * s + 5) := by
          change by' (r.state w (4 * (s + 1) + 1)).last 5 = _
          rw [last_eq h (d := 5) (e := 1) (by omega) (show w ∈ r.upTo s (4 * (s + 1) + 1) from hw5)]
          congr 1
          omega
        have hy : y ∈ r.got w s 5 := hy
        rw [e5] at hy
        obtain ⟨t, a, b, c⟩ := hy
        exact ⟨t, a, by rw [aw]; omega, c⟩
      · change b ∈ (r.state v (r.at v (4 * s + 5))).known.chains at hb
        change (r.state w (r.at w (4 * s + 6))).known.root ≤ b at hr
        change b ∈ (r.state w (r.at w (4 * s + 6))).known.chains
        rw [av] at hb
        rw [aw] at hr ⊢
        have g := grows h w (show 4 * s + 4 + 1 ≤ 4 * s + 6 by omega)
        exact g.1 (hs.relayed 4 (by omega) (by omega) v hv4 w hw5 b hb (g.2.trans hr))
    · refine plain d h1 h2 v w (at_id (by omega)) ?_ hv hw
      by_cases h4 : d = 4
      · subst h4
        exact ((at_cases w (4 * s + 5)).resolve_right fun h' => he rfl h'.2.1).1
      · exact at_id (by omega)
  · have a3 : r.at v (4 * s + 3) = 4 * s + 3 := at_id (by omega)
    change _ ∈ (r.state v (r.at v (4 * s + 3))).known.chains
    have hr : (r.state v (r.at v (4 * s + 3))).known.root ≤ r.vote i y := hr
    rw [a3] at hr ⊢
    exact hs.earlier i hi y hy v (up hv a3) hr
  · have a5 : r.at v (4 * s + 5) = 4 * s + 5 := ((at_cases v (4 * s + 5)).resolve_right fun h' => he h'.2.1).1
    have hr : (r.state v (r.at v (4 * s + 5))).known.root ≤ y.2.block := hr
    change y.2 ∈ (r.state v (r.at v (4 * s + 5))).open'
    rw [a5] at hr ⊢
    exact hs.proposals y hy v (up hv a5) hr

theorem refines [Finite V] (hx : x.Valid) (h : r.Follows) : r.outcome.Refines (r.paper.outcome (Pp k c committee x r)) where
  good := fun s hs => good h hs
  onTime := fun s hs => onTime h hs
  awake := funext fun s => (awake_eq s).symm
  voters := rfl
  vote := rfl
  confirms := fun v s C => confirms_iff h hx.rules.tree
  onlyLeader := by
    intro s p Q _ ⟨h1, h2⟩
    refine ⟨h1, fun v hv Q' hQ' => ?_⟩
    have hv : v ∈ r.upTo s (r.at v (4 * s + 5)) := hv
    have ha := at_le (r := r) v (4 * s + 5)
    refine h2 v (fun t a b => hv t a (by omega)) (?_ : Q' ∈ (r.state v (4 * s + 5)).open')
    have hQ' : Q' ∈ (r.state v (r.at v (4 * s + 5))).open' := hQ'
    rcases at_cases (r := r) v (4 * s + 5) with ⟨a5, -⟩ | ⟨-, -, a5⟩
    · rwa [a5] at hQ'
    -- it was read a delay before, and a node loses no proposal in a slot
    rw [show 4 * s + 5 - 1 = 4 * s + 4 by omega] at a5
    rw [a5] at hQ' hv
    refine ⟨?_, (grows h v (Nat.le_succ (4 * s + 4))).1 hQ'.2⟩
    by_cases hu : r.up v (4 * s + 4 + 1)
    · obtain ⟨n, e, hn⟩ := entry h v (4 * s + 4) hu
      obtain rfl : n = r.state v (4 * s + 4) := (e.resolve_right fun h' => h'.1 (hv _ (by omega) le_rfl)).2
      have hs := sane h v (4 * s + 4)
      rw [show 4 * s + 5 = 4 * s + 4 + 1 by omega, hn, (act_view _ (4 * s + 4 + 1) (r.blocks v (4 * s + 4 + 1)) (r.arrives v (4 * s + 4 + 1)) hs).2.2.1]
      refine Or.inl ?_
      rw [(before_got _ (4 * s + 4 + 1) (r.blocks v (4 * s + 4 + 1)) hs).same.2.2.1, ite_eq_right (by omega)]
      exact hQ'.1
    · rw [show 4 * s + 5 = 4 * s + 4 + 1 by omega, h.sleeps v _ hu]; exact hQ'.1
  hasHead := by
    intro v s hh hv
    rw [voteTime_eq] at hv ⊢
    obtain ⟨H, hH⟩ := hh (r.paper.view twoProposals v s) view_sub
    exact ⟨H, (vote_head h hv).2 hH⟩

/-- **The run of the chain in a run of the nodes is a run of today's Goldilocks on paper**, with the
same outcome. -/
theorem nodesRun : NodesRun := by
  intro V B _ _ _ k c committee x r hk hc hx h hq
  refine ⟨⟨hx.ranks, follows hx h, hx.rules, tied hx h hk hc hq, hq⟩, refines hx h, fun v t => (grows h v ?_).1⟩
  have := at_le (r := r) v (t + 1)
  omega

end Consensus.Layers.TodayNode
end
