module
public import ConsensusLeanTest.Layers.Check.TodayStepsClaims
public import ConsensusLeanTest.Layers.Combined.TodayWalks

public section

/-! # The claims hold when a voter can walk twice

Not part of the design and not measured. The run is one of `TodaySteps`, so only progress is new: a
walk by the step of the proposer reaches its proposal, whichever of the two walks it is. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayWalks
open Chain Finality Framed ValidatorSet TodaySteps Relation

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {τ : Steps V} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {r : Run V B}

theorem voting_self (w : V) (s : Nat) : voting τ w s (τ.step w s (4 * s + 5)) = τ := by
  unfold voting
  refine congrArg (fun f => ({ τ with step := f } : Steps V)) (funext fun u => funext fun i => funext fun t => ?_)
  split
  · next h => obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · rfl
theorem voting_at (w : V) (s e : Nat) : (voting τ w s e).step w s (4 * s + 5) = e := ite_eq_left ⟨rfl, rfl, rfl⟩
theorem voting_ne {w : V} {s e u i t} (h : i ≠ s ∨ t ≠ 4 * s + 5) : (voting τ w s e).step u i t = τ.step u i t :=
  ite_eq_right fun ⟨_, h1, h2⟩ => h.elim (fun h => h h1) fun h => h h2

omit [PartialOrder B] [OrderBot B] in
/-- Locks that move alike and are written alike are held alike. -/
theorem held_same {Λ Λ' : Locks V B} {v : V} {D : Diary V B} (hw : Λ.writes = Λ'.writes) (ht : Λ.trims = Λ'.trims) : ∀ n, (∀ i < n, Λ.moves v i (D.used i) = Λ'.moves v i (D.used i)) →
    Λ.held v D n = Λ'.held v D n := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro hm
    have e : ∀ H, Λ.next v D n H = Λ'.next v D n H := fun H => by unfold Locks.next Locks.moved; rw [hm n (Nat.lt_succ_self n)]
    have e' : ∀ N, Λ.stored v D n N = Λ'.stored v D n N := fun N => by unfold Locks.stored; rw [ht]
    rw [Locks.held, Locks.held, ih fun i hi => hm i (by omega)]
    simp only [e, e', hw, ht]

/-- The step of one vote does not change the locks held before it. -/
theorem holds_same (w : V) (s e : Nat) : (goldilocks (voting τ w s e) k c committee rank Φ dom 0).holds r w s = (goldilocks τ k c committee rank Φ dom 0).holds r w s := by
  have hc : ∀ u j, (voting τ w s e).checks u j = τ.checks u j := fun u j => by
    unfold Steps.checks; rw [voting_ne (by omega)]
  refine congrArg (Lock.block '' ·) (held_same (Λ := (locks (voting τ w s e) k c committee w).within Φ) (Λ' := (locks τ k c committee w).within Φ) (D := r.diary twoProposals w) ?_ rfl s fun i hi => ?_)
  · change (locks (voting τ w s e) k c committee w).writes = (locks τ k c committee w : Locks V B).writes
    unfold locks
    simp only [hc]; rfl
  · have hs : (voting τ w s e).step w i (4 * i + 5) = τ.step w i (4 * i + 5) := voting_ne (Or.inl (by omega))
    funext L
    change (Φ w (4 * i + 5)).pull L (givingUp ((voting τ w s e).size ((voting τ w s e).step w i (4 * i + 5))) committee i (r.used twoProposals w i) L) = _
    rw [hs]; rfl
end

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {σ τ : Steps V} {sets : B → Set (V → Nat)} {committee : Nat → Set V} {rank : B → Nat}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V}
  (R : Runs τ k c committee rank sets r f justified K honest)
include R

/-- The locks that a node can hold lie below finitely many blocks. -/
theorem held_finite (w s) : {X | ∃ Y ∈ (lev τ k c committee rank f K r 0).holds r w s, X ≤ Y}.Finite := by
  refine ((Set.finite_singleton (⊥ : B)).union ((Set.finite_Iio s).biUnion fun j _ => Set.finite_iUnion fun u => R.tied.knows.finite u (4 * j + 2))).subset fun X ⟨Y, hY, hXY⟩ => ?_
  rcases resting (σ := τ) (k := k) (c := c) (committee := committee) (rank := rank) (Φ := lim f K) (dom := r.domain) 0 R.chain.tree w s Y (Or.inl hY) with rfl | ⟨j, hj, u, Z, hZ, hYZ⟩
  · exact Or.inl (le_bot_iff.1 hXY)
  · exact Or.inr (Set.mem_biUnion (Set.mem_Iio.2 hj) (Set.mem_iUnion.2 ⟨u, result_known R ⟨Z, hZ, hXY.trans hYZ⟩⟩))

/-- A voter finds a head by any step. -/
theorem head_exists (w s e) : ∃ H, r.Head (lev (voting τ w s e) k c committee rank f K r 0) w s (r.view twoProposals w s) H := by
  set P := lev (voting τ w s e) k c committee rank f K r 0
  have low : P.binds r w s (r.view twoProposals w s) ⊆ {X | ∃ Y ∈ (lev τ k c committee rank f K r 0).holds r w s, X ≤ Y} := fun X hX =>
    have ⟨Y, hY, h⟩ := binds_held hX
    ⟨Y, (holds_same (τ := τ) (k := k) (c := c) (committee := committee) (rank := rank) (Φ := lim f K) (dom := r.domain) (r := r) w s e).subset hY, h⟩
  have tog := (holds_each P.toCount (fun v => (locks (voting τ w s e) k c committee v).within (lim f K)) twoProposals r k (fun _ _ => True) (fun _ _ _ => trivial) R.chain.tree locks_sound locks_lower).1
  have key : ∀ X ∈ P.binds r w s (r.view twoProposals w s), OneChain (forHead (lim f K) r.domain w s (4 * s + 5)).root X := by
    rintro _ ⟨_, ⟨L, _, rfl⟩, rfl⟩
    rw [forHead_root]
    exact (pull_fits (l := lim f K w (4 * s + 5)) (L := L)).elim (fun h => Or.inl h.1) Or.inr
  obtain ⟨X, hX⟩ := greatest (((held_finite R w s).subset low).insert (forHead (lim f K) r.domain w s (4 * s + 5)).root) ⟨_, Or.inl rfl⟩ (by
    rintro X (rfl | hX) Y (rfl | hY)
    exacts [Or.inl le_rfl, key Y hY, (key X hX).symm, tog w s _ X hX Y hY])
  obtain ⟨H, h1, h2⟩ := ends (g := byScore ((voting τ w s e).size ((voting τ w s e).step w s (4 * s + 5))) rank (forHead (lim f K) r.domain w s (4 * s + 5)).cross
    (forHead (lim f K) r.domain w s (4 * s + 5)).stop s (r.view twoProposals w s)) ((cross_finite R w _).subset forHead_sub) (Guide.tells R.ranks) X
  exact ⟨H, X, hX, h1, h2⟩

omit [Finite V] [OrderBot B] R in
/-- It is the only one. -/
theorem head_unique {P : Parts V B} {size : Nat → Set V → Nat} {w : V} {s : Nat} {S : Look V B} {H H' : B} (hP : P.heads w s (P.binds r w s S) S = (byWalkIn size rank (lim f K) r.domain).heads w s (P.binds r w s S) S)
    (h : r.Head P w s S H) (h' : r.Head P w s S H') : H = H' := by
  unfold Run.Head at h h'
  rw [hP] at h h'
  obtain ⟨X, hX, h1, h2⟩ := h
  obtain ⟨X', hX', h1', h2'⟩ := h'
  obtain rfl := hX.unique hX'
  exact ends_unique h1 h1' h2 h2' (fun _ _ => rfl) fun _ _ _ => Iff.rfl

/-- **The walk by the step of a sole proposer reaches its proposal.** -/
theorem leader_reached {s p Q} (hs : (TodaySteps.outcome τ k c committee rank (lim f K) r.domain r).good s) (hL : r.LocksFollowed (lev τ k c committee rank f K r 0) s) (hl : r.OnlyLeader s p Q)
    (ahead : τ.size (τ.step p s (4 * s + 4)) s (r.others s) < τ.size (τ.step p s (4 * s + 4)) s (r.voters s)) {w} (hws : w ∈ r.up s 5) (he : w ∉ r.early (s + 1)) :
    Reaches τ k c committee rank (lim f K) r w s (τ.step p s (4 * s + 4)) := by
  obtain ⟨hrec, hent, hsame⟩ := leader_walk R hs hL hl ahead hws he
  obtain ⟨H, hH⟩ := head_exists R w s (τ.step p s (4 * s + 4))
  refine ⟨H, hH, Q, ⟨hrec ▸ rfl, hent⟩, (hsame ((lev (voting τ w s (τ.step p s (4 * s + 4))) k c committee rank f K r 0).binds r w s (r.view twoProposals w s)) (fun X hX => ?_) H ?_).symm⟩
  · obtain ⟨Y, hY, h⟩ := binds_held hX
    exact ⟨Y, (holds_same (τ := τ) (k := k) (c := c) (committee := committee) (rank := rank) (Φ := lim f K) (dom := r.domain) (r := r) w s _).subset hY, h⟩
  · have hH : H ∈ (byWalkIn (τ.size ((voting τ w s (τ.step p s (4 * s + 4))).step w s (4 * s + 5))) rank (lim f K) r.domain).heads w s ((lev (voting τ w s (τ.step p s (4 * s + 4))) k c committee rank f K r 0).binds r w s (r.view twoProposals w s)) (r.view twoProposals w s) := hH
    rw [voting_at] at hH; exact hH

omit [Finite V] in
/-- If the walk that a voter took reaches a proposal, it votes for the only one that there is. -/
theorem reached_vote {s p Q w} (hl : r.OnlyLeader s p Q) (hw : w ∈ r.voters (s + 1)) (h : Reaches τ k c committee rank (lim f K) r w s (τ.step w s (4 * s + 5))) : r.vote (s + 1) w = Q.block := by
  have hws := R.chain.joined s hw
  unfold Reaches at h
  rw [voting_self] at h
  obtain ⟨H, hH, Q', hQ', hpar⟩ := h
  obtain ⟨H', hH', hpk, -⟩ := R.chain.votes s w hw
  obtain rfl := head_unique (size := τ.size (τ.step w s (4 * s + 5))) rfl hH hH'
  rcases hpk with ⟨Q₁, hQ₁, -, hv⟩ | ⟨hno, -⟩
  · rw [hv, hl.2 w hws hQ₁.1]
  · exact absurd hpar (hno Q' hQ')

/-- **All voters vote for the proposal.** -/
theorem exact_vote (T : Twice σ τ k c committee rank (lim f K) r) {s p Q} (hs : (TodaySteps.outcome τ k c committee rank (lim f K) r.domain r).good s)
    (hL : r.LocksFollowed (lev τ k c committee rank f K r 0) s) (hl : (outcome σ τ k c committee rank (lim f K) r).onlyLeader s p Q) : ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block := by
  obtain ⟨hl, ahead, two⟩ := hl
  intro w hw
  have hws := R.chain.joined s hw
  by_cases he : w ∈ r.early (s + 1)
  · obtain ⟨-, -, -, hea⟩ := R.chain.votes s w hw
    obtain ⟨Q', hQ', hv⟩ := hea he
    rw [hv, hl.2 w hws hQ']
  have hp : τ.step p s (4 * s + 4) = σ.step p s (4 * s + 4) := T.same p s _ (by omega)
  have reach := leader_reached R hs hL hl (by unfold Steps.size at ahead ⊢; rw [T.weigh, hp]; exact ahead) hws he
  rw [hp] at reach
  obtain ⟨h1, h2⟩ := T.second s w hws
  refine reached_vote R hl hw ?_
  by_cases hn : Reaches τ k c committee rank (lim f K) r w s (σ.step w s (4 * s + 5))
  · rw [h2 fun h => h.1 hn]; exact hn
  · rcases two w hws with h | h
    · have hb := h ▸ reach
      rw [h1 ⟨hn, hb⟩]; exact hb
    · exact absurd (h ▸ reach) hn
end

theorem claimed {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : Claims V B k c := by
  intro σ τ sets committee rank r f justified K honest Φ R T
  have F := facts R
  exact claims_of R { F with exact := fun s p Q hs hL hl => exact_vote R T hs hL hl }

end Consensus.Layers.TodayWalks
end
