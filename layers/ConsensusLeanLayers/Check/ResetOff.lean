module
public import ConsensusLeanLayers.Check.Backed
public import ConsensusLeanLayers.Check.QuickSame
public import ConsensusLeanLayers.Check.ResetQuick

public section

/-! # The reset without early confirmation

Not part of the design and not measured.

`Today.BackedRenewsInTime` is the case of the reset with early confirmation (`Check/ResetQuick`) in
which nobody confirms early. By `NoneIsToday` nodes then hold the same locks in both levels, but for
locks on genesis. Such a lock changes nothing: every root is at or above genesis, so a head starts
from the same block (`none_head`), and what is at or below genesis is at or below a root. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {r : Run V B} {f : Record V B} {K : V → Nat → Known B}

/-- Nobody confirms a block early. -/
abbrev noneEarly : Quick V B := fun _ _ _ => []

theorem none_early {v : V} {s : Nat} {w : Write V B} (h : w ∈ (noneEarly : Quick V B).all v s) : False := List.not_mem_nil h

/-- Sets that differ in genesis only have one greatest block with any root. -/
theorem greatest_same {S S' : Set B} {R X : B} (h : S \ {⊥} = S' \ {⊥}) (hX : IsGreatest (insert R S) X) : IsGreatest (insert R S') X := by
  constructor
  · rcases hX.1 with e | h1
    · exact Or.inl e
    · by_cases h0 : X = ⊥
      · exact Or.inl (h0.trans (le_bot_iff.1 ((hX.2 (Or.inl rfl)).trans h0.le)).symm)
      · exact Or.inr ((Set.ext_iff.1 h X).1 ⟨h1, h0⟩).1
  · rintro Y (e | h1)
    · exact hX.2 (Or.inl e)
    · by_cases h0 : Y = ⊥
      · exact h0 ▸ bot_le
      · exact hX.2 (Or.inr ((Set.ext_iff.1 h Y).2 ⟨h1, h0⟩).1)

section
variable (ht : Tree B)
include ht

/-- Nodes hold the same locks, but for those on genesis. -/
theorem none_holds {v : V} {s : Nat} {X : B} (hX : X ≠ ⊥) : X ∈ (level k c committee (Way.walk rank) (lim f K) r.domain noneEarly).holds r v s ↔ X ∈ (Today.goldilocks k c committee rank (lim f K) r.domain).holds r v s :=
  have h := Set.ext_iff.1 (noneIsToday V B k c committee rank r (lim f K) r.domain ht v s).1 X
  ⟨fun h1 => (h.1 ⟨h1, hX⟩).1, fun h1 => (h.2 ⟨h1, hX⟩).1⟩

theorem none_locked {w : V} {t : Nat} {T : B} (h : (Today.goldilocks k c committee rank (lim f K) r.domain).locked r w t T) : T = ⊥ ∨ noneEarly.locked (level k c committee (Way.walk rank) (lim f K) r.domain noneEarly) r w t T := by
  obtain ⟨h1, X, hX, h2⟩ := h
  by_cases h0 : X = ⊥
  · exact Or.inl (le_bot_iff.1 (h2.trans h0.le))
  · exact Or.inr (Or.inl ⟨h1, X, (none_holds ht h0).2 hX, h2⟩)

theorem none_rests {w : V} {t : Nat} {T : B} (h : (Today.goldilocks k c committee rank (lim f K) r.domain).locked r w t T ∨ T ≤ (K w t).root) : noneEarly.locked (level k c committee (Way.walk rank) (lim f K) r.domain noneEarly) r w t T ∨ T ≤ (K w t).root :=
  h.elim (fun h => (none_locked ht h).elim (fun e => Or.inr (e.le.trans bot_le)) Or.inl) Or.inr

/-- They find the same heads. -/
theorem none_head {v : V} {s : Nat} {S : Look V B} {H : B} (h : r.Head (Today.goldilocks k c committee rank (lim f K) r.domain) v s S H) : r.Head (level k c committee (Way.walk rank) (lim f K) r.domain noneEarly) v s S H := by
  obtain ⟨X, h1, h2⟩ : (byScore count rank (forHead (lim f K) r.domain v s S.time).cross (forHead (lim f K) r.domain v s S.time).stop s S).IsEnd (insert (forHead (lim f K) r.domain v s S.time).root ((Today.goldilocks k c committee rank (lim f K) r.domain).binds r v s S)) H := h
  exact ⟨X, greatest_same ((noneIsToday V B k c committee rank r (lim f K) r.domain ht v s).2.2 S).symm h1, h2⟩

/-- A new fast lock is one there too, on the block or above. -/
theorem none_writes {u : V} {j : Nat} {C : B} (h : (wayLocks k c committee (Way.walk rank) r.domain f K noneEarly r).writes u j C) : (Today.signerLocks k c committee rank f K r).writes u j C := by
  obtain ⟨_, ⟨⟨N, hN, rfl⟩, -⟩, hC⟩ := h
  have h1 := ((held_same (k := k) (c := c) (committee := committee) (Φ := lim f K) (r := r) ht u j).2.counted).image (g := ((Today.locks count committee k c).within (lim f K)).trims u j) (fun L => ((Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := lim f K)).2 _ _ _).1) trims_kind
  exact ⟨N, (Set.ext_iff.1 (h1.fast (committee := committee) (k := k) (c := c) j fun i _ => r.notes u i) N).1 hN, hC.trans (highestUpTo_le _ _)⟩
end

theorem none_follows (h : r.Follows (Today.goldilocks k c committee rank (lim f K) r.domain)) : r.Follows (level k c committee (Way.walk rank) (lim f K) r.domain noneEarly) :=
  { h with
    votes := fun s v hv => let ⟨H, h1, h2⟩ := h.votes s v hv; ⟨H, none_head h.tree h1, h2⟩
    proposes := fun s p Q hQ => let ⟨h1, h2, h3, H, h4, h5⟩ := h.proposes s p Q hQ; ⟨h1, h2, h3, H, none_head h.tree h4, h5⟩ }
end

/-- **A healthy run is renewed in time, without early confirmation**, for any quorum rule. -/
theorem _root_.Consensus.Layers.Today.backedRenewsInTime {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : Today.BackedRenewsInTime V B k c := by
  intro committee rank r f justified K honest e enough tested g H z X P o n hr some few direct sole first grow D good hz hX h6 h8 hk hc
  have : Nonempty V := (some 0).to_type
  have ht := hr.chain.tree
  have chain := none_follows hr.chain
  have tied : Backed f justified K (wayLocks k c committee (Way.walk rank) r.domain f K noneEarly r).holds r enough :=
    { hr.tied with
      signed := fun _ _ _ _ _ _ _ hu => hu.elim
      backed := fun v t b hb p hp => let ⟨t', h1, w, h2⟩ := hr.tied.backed v t b hb p hp; ⟨t', h1, w, (none_rests ht h2).imp_left Or.inl⟩ }
  have timed : Timed committee (level k c committee (Way.walk rank) (lim (f.byAll justified enough) K) r.domain noneEarly) noneEarly r (f.byAll justified enough) justified K Set.univ :=
    { moments := fun _ _ _ _ _ hw => (List.not_mem_nil hw).elim
      first := fun s v _ b hb h T _ _ hd => let ⟨t', h1, w, h2⟩ := hr.tied.backed v _ b hb (h, T) hd; ⟨t', by omega, w, none_rests ht h2⟩
      finalizes := fun v t b hb h T _ _ hF =>
        let ⟨t', h1, t'', h2, w, h3⟩ := first v t b hb (h, T) hF
        ⟨t', h1, b, (hr.finality.decided (justified := justified) hF).byAll, fun _ _ _ => ⟨t'', Or.inl h2, w, none_rests ht h3⟩⟩ }
  have allowed : noneEarly.Allowed (Today.locks count committee k c) (lim (f.byAll justified enough) K) (Fresh.fast k c) count committee twoProposals r :=
    { members := grow.members, direct := direct, start := fun _ _ => rfl
      genuine := fun _ _ _ hw => (none_early hw).elim
      own := fun _ _ _ _ _ hw => (List.not_mem_nil hw).elim
      may := fun _ _ => ⟨trivial, trivial⟩
      order := fun _ => ⟨fun _ => 0, fun _ _ _ hw => (List.not_mem_nil hw).elim⟩ }
  have G := (given_of (committee := committee) (way := Way.walk rank) (dom := r.domain) (k := k) (c := c) (q := noneEarly) (K := K) (f := f.byAll justified enough) chain allowed timed hr.finality.byAll tied.byAll all_honest (domains V B _ r chain hr.tied.knows).1
    (fun s => (Set.ncard_pos (Set.toFinite _)).2 (some s)) few).1
  have S : Ground k c g H committee rank r.domain r (f.byAll justified enough) justified K Set.univ noneEarly :=
    ⟨⟨timed, hr.finality.byAll, tied.byAll, all_honest⟩, G, sole.byAll, D.old⟩
  obtain ⟨a, h1, h2, v, ⟨Y, hY, hh⟩ | ⟨_, hx, _⟩⟩ := S.renews (rank := rank) (L₀ := f.leaving) (F₀ := f.finalizing) (S.given.walk_votes fun v t W hW => hW.2.1) (fun _ _ _ _ h => h.ge) (fun _ _ _ hQ => hQ.1 ▸ rfl) hk hc hr.finality tied
    { grow with
      signing := { grow.signing with
        only := fun t u hu x hx =>
          let ⟨X, h1, h2, h3, h4, h5⟩ := grow.signing.only t u hu x hx
          ⟨X, h1, h2, h3, h4, h5.elim (fun ⟨t', h6, h7⟩ => (none_locked ht h7).elim (fun e => Or.inr (e.le.trans bot_le)) fun h => Or.inl ⟨t', h6, Or.inl h⟩) Or.inr⟩
        highest := fun t h1 h2 u hu h3 j h4 h5 C hw h6 h7 h8 => grow.signing.highest t h1 h2 u hu h3 j h4 h5 C (none_writes ht hw) h6 h7 fun h9 => ⟨fun _ hl => hl.elim, (h8 h9).2⟩ } }
    { D with
      stayed := fun s hs => D.stayed s fun i h1 h2 => (hs i h1 h2).1
      recent := fun t u hu X hX => (D.recent t u hu X hX).elim (fun ⟨t', h1, h2, h3⟩ => (none_locked ht h3).elim (fun e => Or.inr (e.le.trans bot_le)) fun h => Or.inl ⟨t', h1, h2, Or.inl h⟩) Or.inr }
    (fun i h1 h2 => ⟨good i h1 h2, fun _ _ hw => (none_early hw).elim⟩) hz h6 h8 le_rfl
  swap; · exact (none_early hx).elim
  have h0 : Y ≠ ⊥ := by
    rintro rfl
    exact absurd (D.old v ⊥ (hr.tied.genesis v _)) (not_le.2 hh)
  exact ⟨a, h1, h2, D.toBefore.mono fun i (h : n < i) => h2.trans_lt h, fun i h3 h4 => good i h3 (by omega), v, Y, (none_holds ht h0).1 hY, hh⟩

end Consensus.Layers.Optimistic

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Today.backedRenewsInTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Today.backedRenewsInTime
end
