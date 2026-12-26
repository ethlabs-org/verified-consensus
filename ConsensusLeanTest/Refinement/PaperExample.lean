module
public import ConsensusLeanTest.Refinement.Paper
import Mathlib.Data.Fintype.Card

@[expose] public section

/-! # A run of `Paper` with an outage

Validators 0, 1, 2 are honest and 3, 4 are faulty; `k = 3`. Honest validators vote for block `a`
from slot 1 on, faulty ones always for the conflicting block `b`. In slots 11 and 12 no honest vote
arrives. Each honest node then hears only votes for `b`, and `b` is its result. Its lock keeps it on
`a`. So the rules and the conditions of an outage can hold together, with something at stake. -/

namespace Consensus.Goldilocks.Test.Paper.Example

/-- Genesis and two conflicting blocks on it. -/
inductive Blk | g | a | b
  deriving DecidableEq

instance : Fintype Blk := ⟨{.g, .a, .b}, fun x => by cases x <;> decide⟩

instance : PartialOrder Blk where
  le x y := x = .g ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans x y z h h' := by rcases h with h | rfl <;> [exact Or.inl h; exact h']
  le_antisymm x y h h' := by
    rcases h with rfl | h <;> [skip; exact h]
    rcases h' with h | h <;> exact h.symm

instance : OrderBot Blk where
  bot := .g
  bot_le _ := Or.inl rfl

instance (x y : Blk) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x = .g ∨ x = y))

/-- What everybody sees in a slot in which the honest validators vote for `X`. -/
def full (X : Blk) : Votes (Fin 5) Blk := {x | x.2 = if x.1 < 3 then X else .b}

/-- What a node sees in the outage. -/
def lost : Votes (Fin 5) Blk := {x | 3 ≤ x.1 ∧ x.2 = .b}

/-- The honest vote of a slot. -/
def honest (s : Nat) : Blk := if s = 0 then .g else .a

/-- The outage. -/
def Bad (s : Nat) : Prop := s = 11 ∨ s = 12

instance (s : Nat) : Decidable (Bad s) := inferInstanceAs (Decidable (s = 11 ∨ s = 12))

def first : Proposal (Fin 5) Blk := ⟨.a, .g, full .g⟩

def run : Run (Fin 5) Blk where
  voters _ := {v | v < 3}
  others _ := {v | 3 ≤ v}
  awake _ := {v | v < 3}
  vote s _ := honest s
  seen _ s d := if Bad s ∨ d < 2 then lost else full (honest s)
  received s _ := if s = 1 then some first else none
  leader s := if s = 1 then some (0, first) else none
  result v s := if v < 3 then some (if Bad s then .b else honest s) else none

theorem majority_full {X C : Blk} (hX : X ≠ .b) : Majority (full X) (full X) C ↔ C ≤ X := by
  have h1 : heard (full X) = ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) := by
    ext v
    exact ⟨fun _ => by simp, fun _ => ⟨if v < 3 then X else .b, rfl⟩⟩
  have h2 : support (full X) (full X) C = ((Finset.univ.filter fun v : Fin 5 =>
      C ≤ if v < 3 then X else .b : Finset (Fin 5)) : Set (Fin 5)) := by
    ext v
    simp only [support, full, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨Y, hY, h⟩, _⟩ => hY ▸ h, fun h => ⟨⟨_, rfl, h⟩, fun Y Z hY hZ => hY.trans hZ.symm⟩⟩
  rw [Majority, h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset]
  clear h1 h2
  revert X C
  decide

theorem majority_lost {C : Blk} : Majority lost lost C ↔ C ≤ .b := by
  have h1 : heard lost = ((Finset.univ.filter fun v : Fin 5 => 3 ≤ v : Finset (Fin 5)) :
      Set (Fin 5)) := by
    ext v
    simp [heard, lost]
  have h2 : support lost lost C = ((Finset.univ.filter fun v : Fin 5 => 3 ≤ v ∧ C ≤ .b :
      Finset (Fin 5)) : Set (Fin 5)) := by
    ext v
    simp only [support, lost, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨Y, ⟨h, hY⟩, hC⟩, _⟩ => ⟨h, hY ▸ hC⟩, fun ⟨h, hC⟩ => ⟨⟨_, ⟨h, rfl⟩, hC⟩,
      fun Y Z hY hZ => hY.2.trans hZ.2.symm⟩⟩
  rw [Majority, h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset]
  clear h1 h2
  revert C
  decide

theorem honest_ne (s : Nat) : honest s ≠ .b := by unfold honest; split <;> decide

theorem honest_le (s : Nat) : honest s ≤ .a := by unfold honest; split <;> decide

theorem seen_late (v : Fin 5) (s : Nat) {d : Nat} (hd : 2 ≤ d) :
    run.seen v s d = if Bad s then lost else full (honest s) := by
  simp [run, show ¬ d ≤ 1 by omega]

/-- What an honest node finds in a slot. -/
theorem majority_seen (v : Fin 5) (s : Nat) {d d' : Nat} (hd : 2 ≤ d) (hd' : 2 ≤ d') {C : Blk} :
    Majority (run.seen v s d) (run.seen v s d') C ↔ C ≤ if Bad s then .b else honest s := by
  rw [seen_late v s hd, seen_late v s hd']
  split
  · exact majority_lost
  · exact majority_full (honest_ne s)

theorem lock_le {v : Fin 5} {s : Nat} {X : Blk} (h : run.Locked 3 v s X) : X ≤ .a := by
  obtain ⟨j, -, -, h3, h⟩ := h
  obtain ⟨i, h1, h2, hi⟩ : ∃ i, j < i + 3 ∧ i ≤ j ∧ ¬ Bad i := by
    by_cases h1 : Bad j
    · by_cases h2 : Bad (j - 1)
      · exact ⟨j - 2, by omega, by omega, by unfold Bad at *; omega⟩
      · exact ⟨j - 1, by omega, by omega, h2⟩
    · exact ⟨j, by omega, le_rfl, h1⟩
  obtain ⟨R, hR, hX⟩ := h i h1 h2
  simp only [run, hi, ite_false] at hR
  split at hR
  · exact hX.trans (Option.some.inj hR ▸ honest_le i)
  · exact absurd hR.symm (Option.some_ne_none R)

theorem locked {v : Fin 5} (hv : v < 3) {s : Nat} (h1 : 12 ≤ s) (h2 : s ≤ 13) :
    run.Locked 3 v s .a :=
  ⟨10, by omega, by omega, by omega, fun i h3 h4 => ⟨.a, by
    have : ¬ Bad i := by unfold Bad; omega
    simp [run, hv, this, honest, show i ≠ 0 by omega], le_rfl⟩⟩

theorem view_eq (v : Fin 5) (s : Nat) : run.view v s = if Bad s then lost else full (honest s) := by
  rw [Run.view, seen_late v s (by omega), seen_late v s (by omega)]
  exact Set.union_eq_self_of_subset_right fun _ hx => hx.1

/-- The head of an honest node is genesis in slot 1 and `a` after it. -/
theorem head {v : Fin 5} (hv : v < 3) (s : Nat) :
    run.Head 3 v (s + 1) (if Bad s then lost else full (honest s)) (honest s) := by
  have maj : ∀ C, Majority (if Bad s then lost else full (honest s))
      (if Bad s then lost else full (honest s)) C ↔ C ≤ if Bad s then .b else honest s := by
    intro C
    split
    · exact majority_lost
    · exact majority_full (honest_ne s)
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun X ⟨j, h, _⟩ => by omega, fun C hC _ => (maj C).1 hC, Or.inl rfl⟩
  have ha : honest s = .a := ite_eq_right (by omega)
  rw [ha] at maj ⊢
  refine ⟨fun X hX => lock_le hX, fun C hC hl => ?_, ?_⟩
  · by_cases hb : Bad s
    · have h1 := (maj C).1 hC
      have h2 := hl .a (locked hv (by unfold Bad at hb; omega) (by unfold Bad at hb; omega))
      rw [ite_eq_left hb] at h1
      clear hC hl maj
      revert h1 h2
      unfold OneChain
      revert C
      decide
    · exact (ite_eq_right hb ▸ (maj C).1 hC :)
  · by_cases hb : Bad s
    · exact Or.inr (Or.inl (locked hv (by unfold Bad at hb; omega) (by unfold Bad at hb; omega)))
    · exact Or.inr (Or.inr ((maj _).2 (by rw [ite_eq_right hb])))

/-- **The run follows the rules.** -/
theorem run_follows : run.Follows 3 where
  tree := by unfold OneChain; decide
  genuine v s d x X hx := by
    refine ⟨lt_or_ge x 3, fun h => ?_⟩
    have hx3 : x < 3 := h
    simp only [run] at hx
    split at hx
    · exact absurd hx.1 (not_le.2 hx3)
    · exact hx.trans (ite_eq_left hx3)
  start _ _ := rfl
  keeps s v _ d d' h x hx := by
    simp only [run] at hx ⊢
    split at hx
    · split
      · exact hx
      · exact hx.2.trans (ite_eq_right (not_lt.2 hx.1)).symm
    · rename_i hn
      rw [ite_eq_right fun h' => hn (h'.imp_right (by omega))]
      exact hx
  joined _ := subset_rfl
  results s v hv C := by
    rw [majority_seen v s le_rfl (by omega)]
    have hv3 : v < 3 := hv
    simp [run, hv3]
  asleep s v hv := ite_eq_right hv
  onParent s v P h := by
    simp only [run] at h
    split at h
    · exact Option.some.inj h ▸ (by decide : (Blk.g ≤ Blk.a ∧ ¬ Blk.a ≤ Blk.g))
    · exact absurd h.symm (Option.some_ne_none P)
  votes s v hv := by
    refine ⟨honest s, view_eq v s ▸ head hv s, ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact Or.inl ⟨first, rfl, rfl, rfl⟩
    · refine Or.inr ⟨fun P h => ?_, by simp [run, honest, show s ≠ 0 by omega]⟩
      simp [run, show s ≠ 0 by omega] at h
  proposes s p P h := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨show (0 : Fin 5) < 3 by decide, (seen_late 0 0 (by omega)).symm,
        head (v := 0) (by decide) 0⟩
    · simp [run, show s ≠ 0 by omega] at h

theorem run_good {s : Nat} (hs : ¬ Bad s) : run.Good s where
  arrive x hx v _ := by
    rw [seen_late v s le_rfl, ite_eq_right hs]
    exact (ite_eq_left (show x < 3 from hx)).symm
  relay v _ w _ d hd _ := by rw [seen_late v s hd, seen_late w s (by omega)]
  proposal p P h v _ := by
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · exact congrArg some (Prod.mk.inj (Option.some.inj h)).2
    · simp [run, show s ≠ 0 by omega] at h
  majority := by
    have h1 : run.others s = ((Finset.univ.filter fun v : Fin 5 => 3 ≤ v : Finset (Fin 5)) :
      Set (Fin 5)) := by ext v; simp [run]
    have h2 : run.voters s = ((Finset.univ.filter fun v : Fin 5 => v < 3 : Finset (Fin 5)) :
      Set (Fin 5)) := by ext v; simp [run]
    rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset]
    decide

/-- **It has an outage** in slots 11 and 12. -/
theorem run_outage : run.Outage 3 10 13 :=
  ⟨fun _ h => run_good (by unfold Bad; omega), fun _ h => run_good (by unfold Bad; omega),
    by omega, fun _ _ _ _ hv _ _ _ => hv⟩

/-- **Something is at stake**: `a` was confirmed early enough, and in the outage the result of every
awake node is a block that conflicts with it. -/
theorem at_stake {v : Fin 5} (hv : v < 3) : run.Confirms 3 v 6 .a ∧ run.result v 11 = some .b ∧
    ¬ OneChain Blk.a Blk.b :=
  ⟨⟨⟨.a, by simp [run, hv, Bad, honest], le_rfl⟩, fun _ hX => Or.inr (lock_le hX)⟩,
    by simp [run, hv, Bad], by unfold OneChain; decide⟩

end Consensus.Goldilocks.Test.Paper.Example
end
