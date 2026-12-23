module
public import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Optimistic

public section

/-! # Counting the votes of confirmations of one slot

Goldilocks and ePBS confirm in two ways. A *regular* confirmation reads a pool of votes and counts a
majority of its voters; an *optimistic* one counts three quarters of the committee. This file knows
only votes `W`, their signers `V` and the slot's committee `C` of `c` members: no node, network or
time.

* `Confirms.meet`: two confirmations of one slot count a common vote. In each protocol the head of
  that vote is above both confirmed blocks, so they are on one chain.
* `Confirms.honest`: a confirmation counts a vote of an honest validator. -/

namespace Consensus.ProtocolBlocks.AC

variable {V W : Type*} {signer : W → V} {C F : Set V} {c : Nat} {T T' P : Set W}
  {p p' : Option (Set W)}

/-- The pool `P` has the vote `w`, or two votes of its signer. -/
abbrev Held (signer : W → V) (P : Set W) (w : W) : Prop :=
  w ∈ P ∨ ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ signer a = signer w ∧ signer b = signer w

/-- **The votes `T` confirm**: regularly from the pool `P` (`some P`) or optimistically (`none`). -/
inductive Confirms (signer : W → V) (c : Nat) (T : Set W) : Option (Set W) → Prop
  /-- Each vote of `T` is its signer's only one in `P`, and `T` has a majority of `P`'s voters. -/
  | regular {P : Set W} (seats : (signer '' P).ncard ≤ c)
      (once : ∀ w ∈ T, w ∈ P ∧ ∀ a ∈ P, signer a = signer w → a = w)
      (majority : (signer '' P).ncard < 2 * (signer '' T).ncard) : Confirms signer c T (some P)
  /-- `T` has three quarters of the committee. -/
  | optimistic (quorum : 3 * c ≤ 4 * (signer '' T).ncard) : Confirms signer c T none

variable [Finite V]

/-- Votes `T` that `P` holds and votes `T'` that a regular confirmation counts in `P` share one, if
together they have more signers than `P`. -/
private theorem common_of_held (hT : ∀ w ∈ T, Held signer P w)
    (hT' : ∀ w ∈ T', w ∈ P ∧ ∀ a ∈ P, signer a = signer w → a = w)
    (h : (signer '' P).ncard < (signer '' T).ncard + (signer '' T').ncard) : ∃ w ∈ T, w ∈ T' := by
  have hs : signer '' T ∪ signer '' T' ⊆ signer '' P := by
    rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact (hT w hw).elim (⟨w, ·, rfl⟩) fun ⟨a, ha, _, _, _, h, _⟩ => ⟨a, ha, h⟩
    · exact ⟨w, (hT' w hw).1, rfl⟩
  have := Set.ncard_le_ncard hs
  have := Set.ncard_union_add_ncard_inter (signer '' T) (signer '' T')
  obtain ⟨_, ⟨w, hw, rfl⟩, w', hw', he⟩ :=
    Set.nonempty_of_ncard_ne_zero (s := signer '' T ∩ signer '' T') (by omega)
  obtain ⟨-, hu⟩ := hT' w' hw'
  rcases hT w hw with hp | ⟨a, ha, b, hb, hne, hsa, hsb⟩
  · exact ⟨w, hw, hu w hp he.symm ▸ hw'⟩
  · exact (hne ((hu a ha (hsa.trans he.symm)).trans (hu b hb (hsb.trans he.symm)).symm)).elim

/-- **Two confirmations of one slot count a common vote**, if the pool of a regular one holds the
votes that the other counts. For two optimistic ones, fewer than half of the committee may be in a
set `F` (the faulty), outside which a validator has one vote. -/
theorem Confirms.meet (h : Confirms signer c T p) (h' : Confirms signer c T' p')
    (forth : ∀ P ∈ p', ∀ w ∈ T, Held signer P w) (back : ∀ P ∈ p, ∀ w ∈ T', Held signer P w)
    (one : p = none → p' = none → signer '' T ⊆ C ∧ signer '' T' ⊆ C ∧ C.ncard = c ∧
      ∃ F : Set V, 2 * (C ∩ F).ncard < c ∧
        ∀ w ∈ T, ∀ w' ∈ T', signer w = signer w' → signer w ∉ F → w = w') :
    ∃ w ∈ T, w ∈ T' := by
  have flip : (∃ w ∈ T', w ∈ T) → ∃ w ∈ T, w ∈ T' := fun ⟨w, a, b⟩ => ⟨w, b, a⟩
  rcases h with @⟨P, hP, hT, hm⟩ | hq <;> rcases h' with @⟨P', hP', hT', hm'⟩ | hq'
  · rcases lt_or_ge (signer '' P').ncard
        ((signer '' T).ncard + (signer '' T').ncard) with h | h
    · exact common_of_held (forth _ rfl) hT' h
    · exact flip (common_of_held (back _ rfl) hT (by omega))
  · exact flip (common_of_held (back _ rfl) hT (by omega))
  · exact common_of_held (forth _ rfl) hT' (by omega)
  · obtain ⟨hC, hC', rfl, F, hF, he⟩ := one rfl rfl
    obtain ⟨_, ⟨⟨w, hw, rfl⟩, w', hw', hs⟩, hn⟩ := quorums_meet C rfl hC hC' hq hq' hF
    exact ⟨w, hw, he w hw w' hw' hs.symm hn ▸ hw'⟩

/-- **A confirmation counts a vote of a validator outside `F`** (the faulty), if the pool of a
regular one has more voters outside `F` than the committee has members in `F`, and if fewer than
half of the committee of an optimistic one is in `F`. -/
theorem Confirms.honest (h : Confirms signer c T p) (hC : signer '' T ⊆ C)
    (reg : ∀ P ∈ p, (C ∩ F).ncard < (signer '' P \ F).ncard)
    (opt : p = none → 2 * (C ∩ F).ncard < c) : ∃ w ∈ T, signer w ∉ F := by
  by_contra! hn
  have := Set.ncard_le_ncard (show signer '' T ⊆ C ∩ F by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨hC ⟨w, hw, rfl⟩, hn w hw⟩)
  rcases h with @⟨P, hP, hT, hm⟩ | hq
  · have := reg P rfl
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard (signer '' P) F (Set.toFinite _)
    have := Set.ncard_le_ncard (show signer '' T ⊆ signer '' P ∩ F by
      rintro _ ⟨w, hw, rfl⟩; exact ⟨⟨w, (hT w hw).1, rfl⟩, hn w hw⟩)
    omega
  · have := opt rfl
    omega

end Consensus.ProtocolBlocks.AC

end
