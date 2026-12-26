module
public import ConsensusLeanTest.Refinement.Weights
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # Reading the dynasty of a slot at its view freeze

An experiment, not used by any other module. It checks a rule proposed for EIP-8453: a node weighs
the votes of a slot by the blocks that it held at the slot's view freeze `F`, and confirms only a
majority under the dynasties that the blocks received shortly before and shortly after `F` give.

* `inEffect_eq`: the dynasty that `get_ac_dynasty_state` and `get_dynasty_at_slot` give a slot is
  the largest over the held blocks, so it can only grow with more blocks.
* `between`: so what one honest node reads at `F` lies between what another reads at `F - Δ` and
  at `F + Δ`.
* `confirmed_follows`, `confirmed_meet`: a node that checks *every* dynasty from the one to the
  other gives the agreement of `Weights`: its majority is one for each honest next voter, and two
  such nodes never confirm disjoint votes. How far nodes are apart does not matter.
* `ends_suffice`, `ends_not_enough`: checking only the two ends is the same if they are at most one
  apart, and is not enough if they are two apart.
* `neighbours_follow`, `neighbours_meet`: the same for a node that checks its own dynasty and both
  neighbours, if honest nodes are at most one dynasty apart for the slot.
* `two_apart_fails`, `three_apart_conflict`: what goes wrong further apart.

`between`, `confirmed_follows` and `confirmed_meet` assume that every block reaches both nodes
within `Δ` (`Relay`), also a block that no vote names. `ForkWeights` checks a rule that needs no
such assumption. -/

namespace Consensus.Goldilocks.Test.ViewFreeze
open Weights

/-- What a block's post-state says about dynasties: its dynasty, and the slot in which it starts. -/
structure Entry where
  dynasty : ℕ
  start : ℕ

/-- `get_dynasty_at_slot`. -/
def Entry.at (e : Entry) (s : ℕ) : ℕ :=
  if e.dynasty = 0 ∨ e.start ≤ s then e.dynasty else e.dynasty - 1

/-- The dynasty that a set of held blocks gives a slot: the largest over the blocks. -/
def inEffect (S : Finset Entry) (s : ℕ) : ℕ := S.sup (·.at s)

/-- **The spec's choice is the largest.** `get_ac_dynasty_state` picks a block `p` of the highest
dynasty, and among those one that starts earliest. -/
theorem inEffect_eq {S : Finset Entry} {p : Entry} (s : ℕ) (hp : p ∈ S)
    (high : ∀ e ∈ S, e.dynasty ≤ p.dynasty)
    (early : ∀ e ∈ S, e.dynasty = p.dynasty → p.start ≤ e.start) : inEffect S s = p.at s := by
  refine le_antisymm (Finset.sup_le fun e he => ?_) (Finset.le_sup (f := (·.at s)) hp)
  have h1 := high e he
  have h2 := early e he
  unfold Entry.at
  split_ifs <;> omega

theorem inEffect_mono {S T : Finset Entry} (h : S ⊆ T) (s : ℕ) : inEffect S s ≤ inEffect T s :=
  Finset.sup_mono h

section Network
variable {Node Blk : Type*} {recv : Node → Blk → ℤ} {D : Set Blk → ℕ}

/-- The blocks that node `x` received before `t`. -/
def held (recv : Node → Blk → ℤ) (x : Node) (t : ℤ) : Set Blk := {b | recv x b < t}

/-- **An assumption on the network**: each node has every block at most `Δ` after the other. A
gossip rule that forwards only the first block of a proposer in a slot does not give it: a faulty
proposer can sign two blocks and show each to some nodes only. -/
def Relay (recv : Node → Blk → ℤ) (Δ : ℤ) (x y : Node) : Prop :=
  ∀ b, recv y b ≤ recv x b + Δ ∧ recv x b ≤ recv y b + Δ

/-- **One node's reading at the freeze lies in the other's window**, for any reading `D` that can
only grow with more blocks. -/
theorem between (hD : Monotone D) {Δ F : ℤ} {x y : Node} (h : Relay recv Δ x y) :
    D (held recv y F) ∈ Set.Icc (D (held recv x (F - Δ))) (D (held recv x (F + Δ))) :=
  ⟨hD fun b (hb : recv x b < _) => show recv y b < F by have := (h b).1; omega,
    hD fun b (hb : recv y b < F) => show recv x b < _ by have := (h b).2; omega⟩

variable {V : Type*} [Finite V] {P T T' : Set V}

/-- Every weighting from dynasty `lo` to dynasty `hi`. -/
def window (W : ℕ → V → ℕ) (lo hi : ℕ) : Set (V → ℕ) := W '' Set.Icc lo hi

/-- What `x` confirms for a slot with view freeze `F`: a majority under every dynasty of its
window. -/
def Confirms (recv : Node → Blk → ℤ) (D : Set Blk → ℕ) (W : ℕ → V → ℕ) (Δ F : ℤ) (x : Node)
    (P T : Set V) : Prop :=
  Robust (window W (D (held recv x (F - Δ))) (D (held recv x (F + Δ)))) P T

/-- **The agreement holds for each honest next voter**, however many dynasties apart. With
`Weights.run_head_extends`, the voter's head extends the confirmed block. -/
theorem confirmed_follows {W : ℕ → V → ℕ} (hD : Monotone D) {Δ F : ℤ} {x y : Node}
    (h : Relay recv Δ x y) (hx : Confirms recv D W Δ F x P T) :
    Majority (W (D (held recv y F))) P T :=
  robust_follows hx ⟨_, between hD h, rfl⟩

/-- **Two confirmations of a slot share a vote.** -/
theorem confirmed_meet {W : ℕ → V → ℕ} (hD : Monotone D) {Δ F : ℤ} (hΔ : 0 ≤ Δ) {x y : Node}
    (h : Relay recv Δ x y) (hx : Confirms recv D W Δ F x P T)
    (hy : Confirms recv D W Δ F y P T') : (T ∩ T').Nonempty :=
  robust_meet hx hy ⟨_, ⟨_, between hD h, rfl⟩,
    ⟨_, between hD fun b => ⟨by omega, by omega⟩, rfl⟩⟩

/-- If the ends of the window are at most one apart, a majority under both is one under all. -/
theorem ends_suffice {W : ℕ → V → ℕ} {lo hi : ℕ} (h : hi ≤ lo + 1) (h1 : Majority (W lo) P T)
    (h2 : Majority (W hi) P T) : Robust (window W lo hi) P T := by
  rintro _ ⟨d, ⟨hl, hh⟩, rfl⟩
  obtain rfl | rfl : d = lo ∨ d = hi := by omega
  · exact h1
  · exact h2

end Network

/-- **Two ends that are two apart are not enough.** Votes can be a majority in dynasties 0 and 2 and
the other votes one in dynasty 1. Here one validator gains two seats and gives them back. -/
theorem ends_not_enough : ∃ (W : ℕ → Fin 5 → ℕ) (A : Finset (Fin 5)),
    (∑ v, W 0 v) < 2 * ∑ v ∈ A, W 0 v ∧ (∑ v, W 2 v) < 2 * ∑ v ∈ A, W 2 v ∧
      (∑ v, W 1 v) < 2 * ∑ v ∈ Aᶜ, W 1 v :=
  ⟨fun d => if d = 1 then ![1, 1, 1, 3, 1] else fun _ => 1, {0, 1, 2}, by decide, by decide,
    by decide⟩

/-! ## Checking the own dynasty and both neighbours

A simpler rule: a node reads one dynasty `d` for a slot and confirms only a majority under `d - 1`,
`d` and `d + 1`. No second reading and no delay appear in it. -/

section Neighbours
variable {V : Type*} [Finite V] {W : ℕ → V → ℕ} {P T T' : Set V} {d e : ℕ}

/-- A majority under the dynasty `d` and both its neighbours. In dynasty 0 there is only one. -/
def Neighbours (W : ℕ → V → ℕ) (d : ℕ) (P T : Set V) : Prop :=
  Robust (window W (d - 1) (d + 1)) P T

/-- **The agreement holds for a voter at most one dynasty away.** The voter may have more of the
supporting votes in time, and may have heard from fewer validators. -/
theorem neighbours_follow (h : Neighbours W d P T) (h1 : e ≤ d + 1) (h2 : d ≤ e + 1) {P' : Set V}
    (hP : P' ⊆ P) (hT : T ⊆ T') (hT' : T' ⊆ P') : Majority (W e) P' T' := by
  obtain ⟨-, hm⟩ := robust_follows h ⟨e, ⟨by omega, h1⟩, rfl⟩
  have := wt_mono (W e) hP
  have := wt_mono (W e) hT
  exact ⟨hT', by omega⟩

/-- **Two confirmations of a slot share a vote, even two dynasties apart**: both nodes check the
dynasty between them. -/
theorem neighbours_meet (h : Neighbours W d P T) (h' : Neighbours W e P T') (h1 : e ≤ d + 2)
    (h2 : d ≤ e + 2) : (T ∩ T').Nonempty :=
  robust_meet h h' ⟨W ((d + e) / 2), ⟨_, ⟨by omega, by omega⟩, rfl⟩, ⟨_, ⟨by omega, by omega⟩, rfl⟩⟩

end Neighbours

/-- Seats of two validators: 2 and 1 up to dynasty `c`, then 1 and 2. -/
def swap (c d : ℕ) : Bool → ℕ := fun v => if (v = true) = (d ≤ c) then 2 else 1

/-- **For a voter two dynasties away it fails.** Two validators vote for conflicting blocks. A node
at dynasty 1 finds a majority for `true` under 0, 1 and 2. For a voter at dynasty 3 the majority is
for `false`. -/
theorem two_apart_fails : (∀ d ≤ 2, ∑ v, swap 2 d v < 2 * swap 2 d true) ∧
    ∑ v, swap 2 3 v < 2 * swap 2 3 false := by decide

/-- No smaller example exists in which both validators always have a seat: each needs two seats when
it wins. -/
theorem two_apart_smallest {a b a' b' : ℕ} (hb : 0 < b) (ha' : 0 < a') (h : a + b < 2 * a)
    (h' : a' + b' < 2 * b') : 3 ≤ a + b ∧ 3 ≤ a' + b' := by omega

/-- **Three dynasties apart, two nodes confirm conflicting blocks of one slot**: one at dynasty 1
checks 0 to 2, one at dynasty 4 checks 3 to 5. -/
theorem three_apart_conflict : (∀ d ≤ 2, ∑ v, swap 2 d v < 2 * swap 2 d true) ∧
    ∀ d ≤ 5, 3 ≤ d → ∑ v, swap 2 d v < 2 * swap 2 d false := by decide

end Consensus.Goldilocks.Test.ViewFreeze
end
