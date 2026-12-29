module
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.ByContra

public section

set_option linter.style.longLine false

/-! # The counting of the reset: four stretches, and the rounds of one

Not part of the design and not measured.

Two facts about numbers, with no block, node or vote in them. `Check/ResetFrames` says what the
levels are, and the proof of the reset says who the leaders are.

* `stays_in_one`: something that only moves up and has four values stays in one of four stretches
  in a row, and in the stretch number `i` it has moved up `i` times at least.
* `rises`: in a stretch each leader after a timeout is one height up, so `R` rounds after the first
  leader a leader's block is `R` heights up.
* `enough_rounds`: the stretch number `i` has 2, 1, 1 or 0 rounds, and that is what its level
  needs.
* `reset_count`: the three together. What a level has to give for a stretch are its premises `near`,
  `climbs` and `locks`. -/

namespace Consensus.Layers.Today

/-- **It stays in one of four stretches.** `A x t` says that the level is `x` or more at time `t`.
The stretches end at the times `a 1`, …, `a 4`. If the level is `c` at the start and never `c + 4`,
then in one stretch it is `c + i` at the start and not above at the end. That the level only moves
up is not asked: the conclusion speaks of the two ends only. -/
theorem stays_in_one {A : Nat → Nat → Prop} {a : Nat → Nat} {c : Nat} (base : A c (a 0))
    (top : ¬ A (c + 4) (a 4)) : ∃ i < 4, A (c + i) (a i) ∧ ¬ A (c + i + 1) (a (i + 1)) := by
  by_contra hn
  push Not at hn
  have h : ∀ i ≤ 4, A (c + i) (a i) := by
    intro i
    induction i with
    | zero => exact fun _ => base
    | succ i ih => exact fun hi => hn i (by omega) (ih (by omega))
  exact top (h 4 (Nat.le_refl 4))

/-- **`R` rounds after the first leader a leader's block is `R` heights up.** `Led i`: slot `i` has
a sole leader. `At i h`: it has one whose block is at height `h` or more. From slot `lo` to slot
`hi`, every `X` slots have a leader, a leader's block is at `base` or more, and a leader a timeout
after another is one up. -/
theorem rises {Led : Nat → Prop} {At : Nat → Nat → Prop} {lo hi X T base : Nat}
    (led : ∀ s, lo ≤ s → s + X ≤ hi → ∃ i, s ≤ i ∧ i < s + X ∧ Led i)
    (first : ∀ i, lo ≤ i → i < hi → Led i → At i base)
    (next : ∀ i h, lo ≤ i → At i h → ∀ i', i + T ≤ i' → i' < hi → Led i' → At i' (h + 1)) :
    ∀ R, lo + X + R * (T + X) ≤ hi → ∃ i, lo ≤ i ∧ i < lo + X + R * (T + X) ∧ At i (base + R) := by
  intro R
  induction R with
  | zero =>
    intro h
    obtain ⟨i, h1, h2, h3⟩ := led lo (Nat.le_refl lo) (by omega)
    exact ⟨i, h1, by omega, first i h1 (by omega) h3⟩
  | succ R ih =>
    intro h
    rw [Nat.succ_mul] at h ⊢
    obtain ⟨i, h1, h2, h3⟩ := ih (by omega)
    obtain ⟨i', h4, h5, h6⟩ := led (i + T) (by omega) (by omega)
    exact ⟨i', by omega, by omega, next i _ h1 h3 i' h4 (by omega) h6⟩

/-- The rounds of the stretch number `i`: 2, 1, 1, 0. -/
@[expose] def stretchRounds (i : Nat) : Nat := if i = 0 then 2 else if i = 3 then 0 else 1

/-- **The rounds are enough.** A level `x` stands for the greatest height `x / 2`, and it is odd if
a pair is justified right below that height. A leader's block is at the greatest height or one
behind, and above the pair if there is one: at `(x + 1) / 2 - 1` or more. In the stretch number `i`
the level is `2 H + i` or more, so after its rounds a leader's block is above `H`. Heights are
counted one up here, so that nothing is subtracted. -/
theorem enough_rounds {H x i : Nat} (hi : i < 4) (hx : 2 * H + i ≤ x) :
    H + 2 ≤ (x + 1) / 2 + stretchRounds i := by
  unfold stretchRounds
  split_ifs <;> omega

/-- **The reset, as a count.** `A x s`: all nodes are at level `x` or more in slot `s`. `Led i`: slot `i` has a sole leader. `At i h`: it has one whose
block is at height `h - 1` or more. `Raised a`: in slot `a` a node holds a lock above height `H`.

After `k + 1` slots four stretches follow, of `S 0`, …, `S 3` slots, and `n` is the last slot, so the fourth stretch is one slot short. In a stretch whose
level stays, from slot `s` to slot `s'`: a leader's block is at the greatest height or one behind, and above a justified pair (`near`); a leader a timeout
after another is one height up (`climbs`); and a leader's block above `H` gets a lock two slots later (`locks`). Leaders count from `k` slots into the
stretch. Then the chain is renewed by slot `n`. -/
theorem reset_count {A : Nat → Nat → Prop} {Led : Nat → Prop} {At : Nat → Nat → Prop} {Raised : Nat → Prop} {g H k X T n : Nat} {S : Nat → Nat}
    (hS : ∀ i < 4, k + X + stretchRounds i * (T + X) + 2 ≤ S i) (hn : g + k + S 0 + S 1 + S 2 + S 3 ≤ n)
    (base : A (2 * H) (g + k + 1)) (top : ¬ A (2 * H + 4) n)
    (led : ∀ s, g ≤ s → s + X ≤ n + 1 → ∃ i, s ≤ i ∧ i < s + X ∧ Led i)
    (near : ∀ x s s', g + k + 1 ≤ s → s' ≤ n → A x s → ¬ A (x + 1) s' → ∀ i, s + k ≤ i → i + 2 ≤ s' → Led i → At i ((x + 1) / 2))
    (climbs : ∀ x s s', g + k + 1 ≤ s → s' ≤ n → A x s → ¬ A (x + 1) s' → ∀ i h, s + k ≤ i → At i h → ∀ i', i + T ≤ i' → i' + 2 ≤ s' → Led i' → At i' (h + 1))
    (locks : ∀ x s s', g + k + 1 ≤ s → s' ≤ n → A x s → ¬ A (x + 1) s' → ∀ i h, s + k ≤ i → i + 2 ≤ s' → H + 2 ≤ h → At i h → Raised (i + 2)) :
    ∃ a ≤ n, Raised a := by
  let a : Nat → Nat := fun i => match i with
    | 0 => g + k + 1
    | 1 => g + k + 1 + S 0
    | 2 => g + k + 1 + S 0 + S 1
    | 3 => g + k + 1 + S 0 + S 1 + S 2
    | _ => n
  obtain ⟨i, hi, hlo, hhi⟩ := stays_in_one (A := A) (a := a) (c := 2 * H) base top
  have ha : g + k + 1 ≤ a i ∧ a (i + 1) ≤ n ∧ a i + k + X + stretchRounds i * (T + X) + 1 ≤ a (i + 1) := by
    have h0 := hS 0 (by omega)
    have h1 := hS 1 (by omega)
    have h2 := hS 2 (by omega)
    have h3 := hS 3 (by omega)
    rcases i with _ | _ | _ | _ | i
    · exact ⟨Nat.le_refl _, by change g + k + 1 + S 0 ≤ n; omega, by change g + k + 1 + k + X + stretchRounds 0 * (T + X) + 1 ≤ g + k + 1 + S 0; omega⟩
    · exact ⟨by change g + k + 1 ≤ g + k + 1 + S 0; omega, by change g + k + 1 + S 0 + S 1 ≤ n; omega,
        by change g + k + 1 + S 0 + k + X + stretchRounds 1 * (T + X) + 1 ≤ g + k + 1 + S 0 + S 1; omega⟩
    · exact ⟨by change g + k + 1 ≤ g + k + 1 + S 0 + S 1; omega, by change g + k + 1 + S 0 + S 1 + S 2 ≤ n; omega,
        by change g + k + 1 + S 0 + S 1 + k + X + stretchRounds 2 * (T + X) + 1 ≤ g + k + 1 + S 0 + S 1 + S 2; omega⟩
    · exact ⟨by change g + k + 1 ≤ g + k + 1 + S 0 + S 1 + S 2; omega, Nat.le_refl n,
        by change g + k + 1 + S 0 + S 1 + S 2 + k + X + stretchRounds 3 * (T + X) + 1 ≤ n; omega⟩
    · omega
  obtain ⟨h1, h2, h3⟩ := ha
  obtain ⟨j, h4, h5, h6⟩ := rises (Led := Led) (At := At) (lo := a i + k) (hi := a (i + 1) - 1) (X := X) (T := T) (base := (2 * H + i + 1) / 2)
    (fun s hs hs' => led s (by omega) (by omega))
    (fun j hj hj' => near _ _ _ h1 h2 hlo hhi j hj (by omega))
    (fun j h hj hA j' hj' hj'' => climbs _ _ _ h1 h2 hlo hhi j h hj hA j' hj' (by omega))
    (stretchRounds i) (by omega)
  exact ⟨j + 2, by omega, locks _ _ _ h1 h2 hlo hhi j _ h4 (by omega) (enough_rounds hi (Nat.le_refl _)) h6⟩

end Consensus.Layers.Today
end
