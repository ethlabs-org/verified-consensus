import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-! # Confirmations of one slot agree, and later votes carry them

`α` are the points of a tree that votes name: blocks in Goldilocks, blocks with a payload status in
ePBS. The proofs use the votes, their signers and ancestry, and nothing of a node. -/

namespace Consensus.ProtocolBlocks.Votes

variable {V W α : Type*} [Finite V] {signer : W → V} {C : Set V} {c : Nat} {T T' P : Set W}

/-- The pool `P` has the vote, or two votes of its signer. -/
def Held (signer : W → V) (P : Set W) (w : W) : Prop :=
  w ∈ P ∨ ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ signer a = signer w ∧ signer b = signer w

/-- The votes `T` confirm: in a regular confirmation from the pool `P` they are the only ones of
their signers there and a majority of its at most `c` voters; in an optimistic one they are three
quarters of `c`. -/
def Confirm (signer : W → V) (c : Nat) (T : Set W) : Option (Set W) → Prop
  | some P => (signer '' P).ncard ≤ c ∧ (∀ w ∈ T, w ∈ P ∧ ∀ a ∈ P, signer a = signer w → a = w) ∧
      (signer '' P).ncard < 2 * (signer '' T).ncard
  | none => 3 * c ≤ 4 * (signer '' T).ncard

/-- Votes held by a pool, and the counted votes there for something else, have different signers. -/
theorem disjoint_count (hT : ∀ w ∈ T, Held signer P w)
    (hT' : ∀ w ∈ T', w ∈ P ∧ ∀ a ∈ P, signer a = signer w → a = w)
    (h : ¬ ∃ w ∈ T, w ∈ T') :
    (signer '' T).ncard + (signer '' T').ncard ≤ (signer '' P).ncard := by
  have hd : Disjoint (signer '' T) (signer '' T') := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
    obtain ⟨-, hu⟩ := hT' w' hw'
    rcases hT w hw with hp | ⟨a, ha, b, hb, hne, hsa, hsb⟩
    · exact h ⟨w, hw, hu w hp he.symm ▸ hw'⟩
    · exact hne ((hu a ha (hsa.trans he.symm)).trans (hu b hb (hsb.trans he.symm)).symm)
  rw [← Set.ncard_union_eq hd]
  refine Set.ncard_le_ncard ?_
  rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
  · rcases hT w hw with hp | ⟨a, ha, -, -, -, hsa, -⟩
    · exact ⟨w, hp, rfl⟩
    · exact ⟨a, ha, hsa⟩
  · exact ⟨w, (hT' w hw).1, rfl⟩

/-- **Two confirmations of one slot count a common vote**, when each regular one holds the votes
that the other counts, and two optimistic ones have fewer than half of the committee `C` faulty. -/
theorem Confirm.meet {p p' : Option (Set W)} (h : Confirm signer c T p)
    (h' : Confirm signer c T' p') (forth : ∀ P ∈ p', ∀ w ∈ T, Held signer P w)
    (back : ∀ P ∈ p, ∀ w ∈ T', Held signer P w)
    (one : p = none → p' = none → signer '' T ⊆ C ∧ signer '' T' ⊆ C ∧
      C.ncard ≤ c ∧ ∃ F : Set V, 2 * (C ∩ F).ncard < c ∧
      ∀ w ∈ T, ∀ w' ∈ T', signer w = signer w' → signer w ∉ F → w = w') :
    ∃ w ∈ T, w ∈ T' := by
  by_contra hn
  have hn' : ¬ ∃ w ∈ T', w ∈ T := fun ⟨w, a, b⟩ => hn ⟨w, b, a⟩
  rcases p with _ | P <;> rcases p' with _ | P'
  · obtain ⟨hC, hC', hc, F, hF, he⟩ := one rfl rfl
    have hi := Set.ncard_union_add_ncard_inter (signer '' T) (signer '' T')
    have hu := Set.ncard_le_ncard (Set.union_subset hC hC')
    have hs : signer '' T ∩ signer '' T' ⊆ C ∩ F := by
      rintro _ ⟨⟨w, hw, rfl⟩, w', hw', hs⟩
      refine ⟨hC ⟨w, hw, rfl⟩, by_contra fun hf => hn ⟨w, hw, ?_⟩⟩
      exact he w hw w' hw' hs.symm hf ▸ hw'
    have := Set.ncard_le_ncard hs
    change 3 * _ ≤ _ at h h'
    omega
  · have := disjoint_count (forth P' rfl) h'.2.1 hn
    have := h'.1
    have := h'.2.2
    change 3 * _ ≤ _ at h
    omega
  · have := disjoint_count (back P rfl) h.2.1 hn'
    have := h.1
    have := h.2.2
    change 3 * _ ≤ _ at h'
    omega
  · have := disjoint_count (forth P' rfl) h'.2.1 hn
    have := disjoint_count (back P rfl) h.2.1 hn'
    have := h.2.2
    have := h'.2.2
    omega

/-- **A confirmation counts a vote of an honest validator**, when the honest voters of a regular
one outnumber the faulty seats, and fewer than half of the seats of an optimistic one are faulty. -/
theorem Confirm.honest {p : Option (Set W)} (h : Confirm signer c T p) {F : Set V}
    (reg : ∀ P ∈ p, signer '' P ⊆ C ∧ (C ∩ F).ncard < (signer '' P \ F).ncard)
    (opt : p = none → signer '' T ⊆ C ∧ 2 * (C ∩ F).ncard < c) : ∃ w ∈ T, signer w ∉ F := by
  by_contra! hn
  rcases p with _ | P
  · obtain ⟨hC, _⟩ := opt rfl
    change 3 * _ ≤ _ at h
    have := Set.ncard_le_ncard (s := signer '' T) (t := C ∩ F)
      (by rintro _ ⟨w, hw, rfl⟩; exact ⟨hC ⟨w, hw, rfl⟩, hn w hw⟩)
    omega
  · obtain ⟨hC, _⟩ := reg P rfl
    obtain ⟨-, hP, hm⟩ := h
    have hT : signer '' T ⊆ signer '' P ∩ F := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, (hP w hw).1, rfl⟩, hn w hw⟩
    have := Set.ncard_le_ncard hT
    have := Set.ncard_le_ncard (Set.inter_subset_inter_left F hC)
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard (signer '' P) F (Set.toFinite _)
    omega

/-- **The confirmations of slot `s` agree with each other and with the earlier ones**, when those of
slot `s` agree, each has an honest vote of slot `s` above it, and every such vote is above the
earlier confirmations. -/
theorem agree_step {Below : α → W → Prop} {Comparable : α → α → Prop} {Origin : Nat → α → Prop}
    {Cast : W → Prop} (line : ∀ x z w, Below x w → Below z w → Comparable x z)
    (symm : ∀ x z, Comparable x z → Comparable z x) {s : Nat}
    (old : ∀ k l x z, k < s → l < s → Origin k x → Origin l z → Comparable x z)
    (same : ∀ x z, Origin s x → Origin s z → Comparable x z)
    (supporter : ∀ z, Origin s z → ∃ w, Cast w ∧ Below z w)
    (votes : ∀ k < s, ∀ x, Origin k x → ∀ w, Cast w → Below x w) :
    ∀ k l x z, k < s + 1 → l < s + 1 → Origin k x → Origin l z → Comparable x z := by
  have new : ∀ k x z, k < s → Origin k x → Origin s z → Comparable x z := fun k x z hk hx hz =>
    let ⟨w, hw, hb⟩ := supporter z hz
    line x z w (votes k hk x hx w hw) hb
  intro k l x z hk hl hx hz
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl <;>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
  · exact old k l x z hk hl hx hz
  · exact new k x z hk hx hz
  · exact symm _ _ (new l z x hl hz hx)
  · exact same x z hx hz

end Consensus.ProtocolBlocks.Votes
