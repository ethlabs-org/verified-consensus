import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import ConsensusLean.Spec.Problem.Basic

/-! # A reader confirms what the honest votes of a slot extend

Every honest vote of a slot, and what it names, reaches the reader before the cutoff, so the reader
counts it. The honest voters outnumber all other seats of the committee, so the reader confirms a
candidate at or above everything that the honest votes extend (`Reading.confirms_above`).

Candidates are blocks in Goldilocks, and blocks with a payload status in ePBS. -/

namespace Consensus.ProtocolBlocks

/-- One slot's votes `W` by validators `V`, over the candidates `α`, as one reader confirms from them. -/
structure Reading (V W α : Type) where
  signer : W → V
  /-- The slot's committee. -/
  seats : Set V
  /-- The validators still honest at the confirmation. -/
  honest : Set V
  /-- The honest votes of the slot. -/
  Cast : W → Prop
  /-- The votes of the slot that the reader holds, and those that it resolved before the cutoff. -/
  held : Set W
  early : Set W
  /-- The candidate is at or below the vote's target. -/
  Below : α → W → Prop
  /-- The validators that count for a candidate. -/
  supp : α → Set V
  Cand : α → Prop
  result : Option α
  Le : α → α → Prop

namespace Reading

variable {V W α : Type} (R : Reading V W α)

/-- The validators with a held vote. -/
def voters : Set V := R.signer '' R.held

/-- The honest validators that voted. -/
def honestVoters : Set V := {v | v ∈ R.honest ∧ ∃ w, R.Cast w ∧ R.signer w = v}

/-- A strict majority of the voters. -/
def Majority (c : α) : Prop := R.voters.ncard < 2 * (R.supp c).ncard

/-- What a protocol proves about its votes and its counting rule. -/
structure Lawful : Prop where
  /-- Fewer faulty seats than honest voters. -/
  margin : (R.seats \ R.honest).ncard < R.honestVoters.ncard
  /-- Every honest vote arrives in time. -/
  arrives : ∀ w, R.Cast w → R.signer w ∈ R.honest → w ∈ R.early
  early_held : R.early ⊆ R.held
  seated : R.voters ⊆ R.seats
  /-- A held vote of an honest signer is its own, and it votes once. -/
  own : ∀ w ∈ R.held, R.signer w ∈ R.honest → R.Cast w
  once : ∀ w w', R.Cast w → R.Cast w' → R.signer w = R.signer w' → w = w'
  /-- A candidate counts each validator with one held vote if that vote is early and extends it, and
  counts nobody without a held vote that extends it. -/
  counts : ∀ c, ∀ w ∈ R.early, (∀ w' ∈ R.held, R.signer w' = R.signer w → w' = w) →
    R.Below c w → R.signer w ∈ R.supp c
  counted : ∀ c, ∀ v ∈ R.supp c, ∃ w ∈ R.held, R.signer w = v ∧ R.Below c w
  /-- Two candidates below one vote are on one line. -/
  line : ∀ c c' w, R.Below c w → R.Below c' w → R.Le c c' ∨ R.Le c' c
  /-- The reader confirms a deepest majority candidate. -/
  confirms : ∀ b, R.Cand b → R.Majority b →
    ∃ c, R.result = some c ∧ R.Majority c ∧ (R.Le b c ∨ R.Le c b → R.Le b c)

variable {R} [Finite V]

/-- **The reader confirms a candidate at or above every candidate that all honest votes extend.** -/
theorem Lawful.confirms_above (h : R.Lawful) {b : α} (hb : R.Cand b)
    (hext : ∀ w ∈ R.early, R.Cast w → R.Below b w) : ∃ c, R.result = some c ∧ R.Le b c := by
  -- every honest voter has exactly one held vote, it is early, and it extends `b`
  have vote : ∀ v ∈ R.honestVoters, ∃ w ∈ R.early, R.signer w = v ∧ R.Below b w ∧
      ∀ w' ∈ R.held, R.signer w' = v → w' = w := by
    rintro v ⟨hv, w, hw, rfl⟩
    have he := h.arrives w hw hv
    exact ⟨w, he, rfl, hext w he hw, fun w' hw' hs => h.once _ _ (h.own w' hw' (hs ▸ hv)) hw hs⟩
  have hsupp : R.honestVoters ⊆ R.supp b := fun v hv => by
    obtain ⟨w, he, rfl, hbw, hu⟩ := vote v hv
    exact h.counts b w he hu hbw
  have hcover : R.voters ⊆ R.honestVoters ∪ (R.seats \ R.honest) := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases hv : R.signer w ∈ R.honest
    · exact Or.inl ⟨hv, w, h.own w hw hv, rfl⟩
    · exact Or.inr ⟨h.seated ⟨w, hw, rfl⟩, hv⟩
  have h1 := (Set.ncard_le_ncard hcover (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have h2 := Set.ncard_le_ncard hsupp (Set.toFinite _)
  have h3 := h.margin
  obtain ⟨c, hc, hmaj, hle⟩ := h.confirms b hb (by unfold Majority; omega)
  refine ⟨c, hc, hle ?_⟩
  -- the validators that count for `c` include an honest voter
  obtain ⟨v, hvc, hvH⟩ : (R.supp c ∩ R.honestVoters).Nonempty := by
    by_contra hne
    have hsub : R.supp c ∪ R.honestVoters ⊆ R.voters := by
      rintro v (hv | hv)
      · obtain ⟨w, hw, rfl, -⟩ := h.counted c v hv; exact ⟨w, hw, rfl⟩
      · obtain ⟨w, he, rfl, -⟩ := vote v hv; exact ⟨w, h.early_held he, rfl⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq (Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hne))]
      at this
    unfold Majority at hmaj
    omega
  obtain ⟨w, -, -, hbw, hu⟩ := vote v hvH
  obtain ⟨w', hw', hs', hcw⟩ := h.counted c v hvc
  exact h.line b c w hbw (hu w' hw' hs' ▸ hcw)

end Reading
end Consensus.ProtocolBlocks
