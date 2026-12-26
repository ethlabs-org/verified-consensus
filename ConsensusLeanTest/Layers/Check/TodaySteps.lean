module
public import ConsensusLeanTest.Layers.Check.Fast
public import ConsensusLeanTest.Layers.Check.Framed
public import ConsensusLeanTest.Layers.Check.GiveUp
public import ConsensusLeanTest.Layers.Check.Guide
public import ConsensusLeanTest.Layers.Check.Rest
public import ConsensusLeanTest.Layers.Combined.TodaySteps
public import ConsensusLeanTest.Layers.Combined.TodayWeightsGlue

public section

/-! # What decides the claims when nodes weigh a slot differently

Not part of the design and not measured. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodaySteps
open Chain Finality Framed ValidatorSet

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {σ : Steps V} {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B}
  {dom : V → Nat → Set B} {r : Run V B}

/-- The rules do not depend on the step by which a slot is judged. -/
theorem follows_any {e e' : Nat} (h : r.Follows (goldilocks σ k c committee rank Φ dom e)) : r.Follows (goldilocks σ k c committee rank Φ dom e') :=
  ⟨h.tree, h.start, h.genuine, h.before, h.keeps, h.stores, h.roots, h.climbs, h.joined, h.results, h.asleep, h.onParent, h.votes, h.proposes⟩

theorem counts [Finite V] (σ : Steps V) (e : Nat) : Counts (σ.size e) := Weights.weightsCount V (σ.weigh e)

/-- What binds a vote lies below a lock that the node held. -/
theorem binds_held {e v s S X} (h : X ∈ (goldilocks σ k c committee rank Φ dom e).binds r v s S) : ∃ Y ∈ (goldilocks σ k c committee rank Φ dom e).holds r v s, X ≤ Y := by
  obtain ⟨_, ⟨L, hL, rfl⟩, rfl⟩ := h
  exact ⟨_, ⟨L, hL, rfl⟩, highestUpTo_le _ _⟩

/-- The locks of a node are sound, since it checks its own step. -/
theorem locks_sound (v : V) : (locks σ k c committee v : Locks V B).writes.Sound k :=
  bothSound V B _ _ k (Paper.slowLocks_ok V B k).1 ⟨fun _ _ _ _ hL => hL.2.2.1.trans_le (FastLocks.addsUpWithin _ _ _ _ _),
    fun _ _ _ _ hL _ => (hL.2.2.2.1.1 _ ⟨Nat.le_succ _, Nat.le_succ _⟩).1, fun _ _ _ _ _ _ hL M hM _ => hL.2.2.2.1.2 M hM⟩
theorem locks_lower (v : V) : ((locks σ k c committee v : Locks V B).within Φ).Lowers :=
  ⟨fun _ _ _ _ => ⟨highestUpTo_le _ _, rfl⟩, fun _ _ _ => ⟨highestUpTo_le _ _, rfl⟩⟩
/-- Every lock lies below an earlier result. -/
theorem resting (e : Nat) (ht : Tree B) : r.Resting (goldilocks σ k c committee rank Φ dom e) := fun v =>
  (chainWorks.holding V B (count σ rank Φ dom e) ((locks σ k c committee v).within Φ) twoProposals r k ht (locks_sound v) (locks_lower v)).resting v

theorem locksStand [Finite V] : LocksStand V B k c := by
  intro σ committee rank r Φ dom P hr s v e ho L hall
  exact backTo_eq (GiveUp.tolerated_of_all (P := goldilocks σ k c committee rank Φ dom e) (counts σ e) (follows_any hr) ho hall)
end

theorem ownChecked : OwnChecked := fun V σ high h v s hs t h1 h2 => by
  have a1 := h.later v s t (4 * s + 6) h2
  have a2 := h.settled v s hs
  have a3 := h.grows v (4 * s) t h1
  have a4 := (h.near v s t).2
  exact ⟨by omega, by omega⟩

/-! ## The head of a proposer and of a voter -/

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {σ : Steps V} {sets : B → Set (V → Nat)} {committee : Nat → Set V} {rank : B → Nat}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V}

/-- The limits of the nodes. -/
abbrev lim (f : Record V B) (K : V → Nat → Known B) (v : V) (t : Nat) : Limits B := (K v t).limits f
/-- The level, judged by step `e`. -/
noncomputable abbrev lev (σ : Steps V) (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (f : Record V B) (K : V → Nat → Known B) (r : Run V B) (e : Nat) : Parts V B :=
  goldilocks σ k c committee rank (lim f K) r.domain e

variable (R : Runs σ k c committee rank sets r f justified K honest)
include R

theorem lawful : Lawful (lim f K) (lev σ k c committee rank f K r 0) r :=
  fromEnough V B f justified K _ r honest _ R.finality R.tied (TodayWeights.needs_honest Weights.weightsCount R.enough) R.chain.stores fun _ _ ⟨_, hL, _⟩ => hL.elim
omit [Finite V] in
theorem dom_ok : Domain r r.domain := (domains V B _ r R.chain R.tied.knows).1
omit [Finite V] in
theorem cross_finite (v t) : (lim f K v t).cross.Finite :=
  (R.tied.knows.finite v t).subset fun C ⟨_, W, hW, hC⟩ => R.tied.knows.below v t W (R.tied.same v t ▸ hW.1) C hC
/-- A block that no lock is against is on one chain with every root until the count. -/
theorem root_chain {s C} (hu : r.Uncontested (lev σ k c committee rank f K r 0) (s + 1) C) (v) {t} (ht : t ≤ 4 * s + 6) : OneChain C (lim f K v t).root := by
  refine one_down (X := C) R.chain.tree ?_ le_rfl (R.chain.climbs v _ (4 * (s + 1) + 2) (by omega))
  rcases (lawful R).root v (s + 1) with h0 | ⟨u, t, h1, X, hX, h2⟩
  · exact Or.inr (h0.le.trans bot_le)
  · exact one_down R.chain.tree (hu u t h1 X hX) le_rfl h2

/-- **A head extends each block that has a majority by the step of its node**, if no lock is against the block and it fits the limits. -/
theorem takes {v s} {S : Look V B} {C H : B} (hsub : S.resolved ⊆ S.all) (hH : r.Head (lev σ k c committee rank f K r 0) v s S H)
    (hu : r.Uncontested (lev σ k c committee rank f K r 0) (s + 1) C) (hm : Majority (σ.size (σ.step v s S.time)) s S.resolved S.all C)
    (hin : (forHead (lim f K) r.domain v s S.time).Fits C) : C ≤ H := by
  obtain ⟨X, hX, hwalk, hend⟩ := hH
  have hRX : (forHead (lim f K) r.domain v s S.time).root ≤ X := hX.2 (Or.inl rfl)
  rcases hin with hin | hin
  swap; · exact (hin.trans hRX).trans (walk_le hwalk)
  have one : OneChain C X := by
    rcases hX.1 with rfl | hX
    · exact Or.inr hin.1
    · obtain ⟨Y, hY, hXY⟩ := binds_held hX
      exact one_down R.chain.tree (hu v s (Nat.lt_succ_self s) Y hY) le_rfl hXY
  refine one.elim (·.trans (walk_le hwalk)) fun hXC => ?_
  exact walk_le (walkPasses V B _ rank _ _ s _ X C H hsub (counts σ _) R.chain.tree ((cross_finite R v _).subset forHead_sub) hXC hm
    (fun D h1 h2 => cross_between hin (hRX.trans h1.le) h2) hwalk hend).2

/-- The same for a voter that had the locked blocks in time. -/
theorem voter_takes {w s} {C H : B} (hready : r.Ready (lev σ k c committee rank f K r 0) w s) (hu : r.Uncontested (lev σ k c committee rank f K r 0) (s + 1) C)
    (hH : r.Head (lev σ k c committee rank f K r 0) w s (r.view twoProposals w s) H)
    (hm : (lim f K w (4 * s + 5)).root ≤ C → Majority (σ.size (σ.step w s (4 * s + 5))) s (r.view twoProposals w s).resolved (r.view twoProposals w s).all C ∧ ∃ W ∈ r.has w (4 * s + 3), C ≤ W) : C ≤ H := by
  have hr : (lim f K w (4 * s + 5)).root ≤ H := by
    obtain ⟨X, hX, hwalk, -⟩ := hH
    exact (forHead_root (Φ := lim f K) (dom := r.domain) (v := w) (s := s) (t := 4 * s + 5)).symm.le.trans ((hX.2 (Or.inl rfl)).trans (walk_le hwalk))
  rcases root_chain R hu w (t := 4 * s + 5) (by omega) with hle | hle
  · exact hle.trans hr
  obtain ⟨own, W, hW, hCW⟩ := hm hle
  have hk := R.tied.knows
  have hd := dom_ok R
  refine takes R (S := r.view twoProposals w s) view_sub hH hu own ?_
  change (forHead (lim f K) r.domain w s (4 * s + 5)).Fits C
  rw [forHead_vote]
  exact (lawful R).stays w (s + 1) (4 * s + 5) (by omega) _ le_rfl C (Or.inl (hk.below w _ W (R.chain.stores w _ _ (by omega) hW) C hCW)) hu _ (hd.below w s)
    (hd.below w s W (hd.frozen w s hW) C hCW) fun u t ht' Y hY hYR => let ⟨Z, hZ, hYZ⟩ := hready u t (by omega) Y hY hYR; hd.below w s Z (hd.frozen w s hZ) Y hYZ

/-- What a node finds has a majority under each step that it checks, and it has counted the slot. -/
theorem found_maj {v s C} (h : ∃ R', r.result v s = some R' ∧ C ≤ R') : v ∈ σ.counters r s ∧ ∀ i ∈ σ.checks v s, Majority (σ.size i) s (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C := by
  obtain ⟨R', hR, hC⟩ := h
  have hv := awake_of R.chain hR
  obtain ⟨set, D, hCD, -, hm⟩ := (R.chain.results s v hv C).2 ⟨R', hR, hC⟩
  exact ⟨⟨hv, set⟩, fun i hi => majority_mono (counts σ i) hCD (hm i hi)⟩
end

theorem stillHead {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : StillHead V B k c := by
  intro σ sets committee rank r f justified K honest R Φ P s hs v C hR hu w hw hready H hH
  obtain ⟨hv, hm⟩ := found_maj R hR
  exact voter_takes R hready hu hH fun hle => (countingWorks V B (lev σ k c committee rank f K r _) r (counts σ _) (follows_any R.chain)).passed s C
    (hs.1.2 _ (Or.inr ⟨w, hw, rfl⟩)) v hv.1 (hm _ (hs.2 v hv w hw)) w hw hle

end Consensus.Layers.TodaySteps
end
