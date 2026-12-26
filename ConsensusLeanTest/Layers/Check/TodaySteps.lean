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

theorem stillHead {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : StillHead V B k c := by
  intro σ sets committee rank r f justified K honest R Φ P s hs v C ⟨R', hR, hCR⟩ hu w hw hready H hH
  set e := σ.step w s (4 * s + 5) with he
  have hf := follows_any (e' := e) R.chain
  have hP := R.chain
  have ht := hP.tree
  have law := (fromEnough V B f justified K P r honest _ R.finality R.tied (TodayWeights.needs_honest Weights.weightsCount R.enough) hP.stores
    fun v X ⟨L, hL, _⟩ => hL.elim).untilVote
  have hk := R.tied.knows
  have hd := (domains V B P r hP hk).1
  have fin : ∀ v t, (Φ v t).cross.Finite := fun v t => (hk.finite v t).subset fun C ⟨_, W, hW, hC⟩ => hk.below v t W (R.tied.same v t ▸ hW.1) C hC
  -- the root of the voter is part of an earlier lock
  have root : OneChain C (Φ w (4 * s + 5)).root := by
    refine one_down (X := C) ht ?_ le_rfl (hP.climbs w _ (4 * (s + 1) + 2) (by omega))
    rcases law.root w (s + 1) with h0 | ⟨u, t, h1, X, hX, h2⟩
    · exact Or.inr (h0.le.trans bot_le)
    · exact one_down ht (hu u t h1 X hX) le_rfl h2
  have hv : v ∈ r.awake s := awake_of hP hR
  -- the majority by the voter's step
  obtain ⟨-, D, hCD, -, hm⟩ := (hP.results s v hv C).2 ⟨R', hR, hCR⟩
  have hc := counts σ e
  have maj : Majority (σ.size e) s (r.look v s 2 (4 * s + 6)).resolved (r.seen v s 6) C := majority_mono hc hCD (hm e (hs.2 v hv w hw))
  have good := hs.1.2.1 e (Or.inr ⟨w, hw, he⟩)
  obtain ⟨X, hX, hwalk, hend⟩ := hH
  have hS : (r.view P.ballot w s).time = 4 * s + 5 := rfl
  have hRX : (forHead Φ r.domain w s (r.view P.ballot w s).time).root ≤ X := hX.2 (Or.inl rfl)
  have hRX' : (Φ w (4 * s + 5)).root ≤ X := (forHead_root (Φ := Φ) (dom := r.domain) (v := w) (s := s) (t := 4 * s + 5)).symm.le.trans hRX
  rcases root with hle | hle
  · exact hle.trans (hRX'.trans (walk_le hwalk))
  obtain ⟨own, W, hW, hCW⟩ := (countingWorks V B (goldilocks σ k c committee rank Φ r.domain e) r hc hf).passed s C good v hv maj w hw hle
  have one : OneChain C X := by
    rcases hX.1 with rfl | hX
    · exact (forHead_root (Φ := Φ) (dom := r.domain) (v := w) (s := s) (t := 4 * s + 5)) ▸ Or.inr hle
    · obtain ⟨Y, hY, hXY⟩ := binds_held hX
      exact one_down ht (hu w s (Nat.lt_succ_self s) Y hY) le_rfl hXY
  refine one.elim (·.trans (walk_le hwalk)) fun hXC => ?_
  have hin : ((Φ w (4 * s + 5)).inside (r.domain w s)).Fits C :=
    law.stays w (s + 1) (4 * s + 5) (by omega) _ le_rfl C (Or.inl (hk.below w _ W (hP.stores w _ _ (by omega) hW) C hCW)) hu _ (hd.below w s)
      (hd.below w s W (hd.frozen w s hW) C hCW) fun u t ht' Y hY hYR => let ⟨Z, hZ, hYZ⟩ := hready u t (by omega) Y hY hYR; hd.below w s Z (hd.frozen w s hZ) Y hYZ
  rw [← forHead_vote] at hin
  rcases hin with hin | hin
  · exact walk_le (walkPasses V B _ rank _ _ s _ X C H view_sub hc ht ((fin w _).subset forHead_sub) hXC own
      (fun D h1 h2 => cross_between hin (hRX.trans h1.le) h2) hwalk hend).2
  · exact (hin.trans hRX).trans (walk_le hwalk)

end Consensus.Layers.TodaySteps
end
