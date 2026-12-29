module
public import ConsensusLeanLayers.Framed.Backed

public section

/-! # The frame of the reset only moves up, and stays in one of four stretches

Not part of the design and not measured.

The *level* of a node is one number for its frame: twice the greatest height that it knows, and one
more if a chain that it knows has justified a pair right below that height. `Level x s` says that
every node that is up in slot `s` is at level `x` or more.

* A level only moves up, since a node keeps its blocks and whoever is up was up before
  (`Level.later`).
* If one node that is up at the end of a stretch is not above level `x`, no node was above it one
  hop earlier: it would have passed on the block that shows it (`Passing.none_above`). The node's
  root is not against that block, because the block is above every height that the node knows a
  chain to have left (`Record.Binds`).
* So between a slot where all are at level `x` and a slot where one is not above it, every node that
  is up knows the greatest height `x / 2` and no other, and a justified pair right below it exactly
  if `x` is odd (`Lev.greatest`, `reached`, `paired`, `unpaired`).

With `Check/ResetCount.stays_in_one` this gives the stretch in which the frame stays. Nothing here
speaks of locks or of votes of the chain: the file is the same for every level, and the level gives
`Passing` from its good slots.

**For which nodes.** The lower bound holds for a node that is up 4 delays into a slot of the
stretch. The upper bound holds for a node `v` at a time `t` if `v` is up 3 delays into a slot that
starts at `t - 3` or later: then the relay of that slot says that the node at the end has got the
block (`none_above`). For other nodes and times a level gives its own hop to `none_of_hop`: a voter
at its vote needs that who is up later was up for the count of the slot before. A node that learns
of a higher chain and falls asleep at once is covered by no hop. Its vote is: the block of a vote
reaches all (`Run.Good.earlier`). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Today
open Chain Finality

variable {V B : Type} [PartialOrder B] [OrderBot B] {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {root : V → Nat → B} {g n x s s' : Nat}

/-- **A set of blocks is at level `x` or more.** For `x = 2 m`: one of them is at height `m` or more. For `x = 2 m + 1`: one is at height `m + 1` or more, or
the chain of one has justified a pair at height `m - 1`. -/
@[expose] def Lev (f : Record V B) (justified : B → Option (Nat × B)) (x : Nat) (S : Set B) : Prop :=
  (∃ b ∈ S, (x + 1) / 2 ≤ f.height b) ∨ x % 2 = 1 ∧ ∃ b ∈ S, ∃ h J, h + 1 = x / 2 ∧ justified b = some (h, J)

theorem Lev.mono {S S' : Set B} (h : S ⊆ S') : Lev f justified x S → Lev f justified x S' :=
  Or.imp (fun ⟨b, hb, h1⟩ => ⟨b, h hb, h1⟩) fun ⟨h0, b, hb, h1⟩ => ⟨h0, b, h hb, h1⟩

/-- **Every node that is up in slot `s` is at level `x` or more**, 4 delays into the slot. -/
@[expose] def Level (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B)) (x s : Nat) : Prop :=
  ∀ v ∈ r.up s 4, Lev f justified x (r.has v (4 * s + 4))

/-- **What the frame needs of a level**, from slot `g` to slot `n`: nodes keep their blocks and pass them on, who is up was up before, and a root is a
block that a known chain finalized. `root w t` is the root by which node `w` takes blocks at time `t`. -/
structure Passing (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B)) (root : V → Nat → B) (g n : Nat) : Prop where
  stores : ∀ v t t', t ≤ t' → r.has v t ⊆ r.has v t'
  before : ∀ s d d', d ≤ d' → r.up s d' ⊆ r.up s d
  stayed : ∀ s s', g ≤ s → s < s' → s' ≤ n → r.up s' 4 ⊆ r.up s 5
  /-- One hop: what a node has 3 delays into a slot, a node that is up has a delay later, unless its root is against the block. -/
  relay : ∀ s, g ≤ s → s ≤ n → ∀ v ∈ r.up s 3, ∀ w ∈ r.up s 4, ∀ b ∈ r.has v (4 * s + 3), root w (4 * s + 4) ≤ b → b ∈ r.has w (4 * s + 4)
  rooted : ∀ w t, root w t = ⊥ ∨ ∃ b ∈ r.has w t, ∃ h, f.final b = some (h, root w t)
  /-- A chain has left the height at which it finalized a block, and the height of the block that it justified. -/
  ended : ∀ b h T, f.final b = some (h, T) → h < f.height b
  left : ∀ b h J, justified b = some (h, J) → h < f.height b
  binds : f.Binds

namespace Passing
variable (P : Passing r f justified root g n)
include P

/-- **A level only moves up**: who is up later was up before, and has kept its blocks. -/
theorem held (hg : g ≤ s) (h : Level r f justified x s) {j : Nat} (hj : s ≤ j) (hn : j ≤ n) {v : V} (hv : v ∈ r.up j 4) {t : Nat} (ht : 4 * s + 4 ≤ t) : Lev f justified x (r.has v t) :=
  (h v (hj.eq_or_lt.elim (fun e => e ▸ hv) fun h1 => P.before s 4 5 (by omega) (P.stayed s j hg h1 hn hv))).mono (P.stores v _ _ ht)
theorem later (hg : g ≤ s) (h : Level r f justified x s) (hs : s ≤ s') (hn : s' ≤ n) : Level r f justified x s' := fun _ hv => P.held hg h hs hn hv (by omega)

/-- **A node is not above the level if its blocks reach a node that is not above it.** `hop` says that they do, by the time `t'`. The root of the
second node is not against a block that shows the higher level: that block is above every height that the node knows a chain to have left. -/
theorem none_of {v w : V} {t t' : Nat} (hl : ¬ Lev f justified (x + 1) (r.has w t')) (hop : ∀ b ∈ r.has v t, root w t' ≤ b → b ∈ r.has w t') :
    ¬ Lev f justified (x + 1) (r.has v t) := by
  intro hL
  have low : ∀ c ∈ r.has w t', f.height c < (x + 2) / 2 := fun c hc => by
    by_contra h
    exact hl (Or.inl ⟨c, hc, by omega⟩)
  have pass : ∀ b ∈ r.has v t, (∀ e, e + 2 ≤ (x + 2) / 2 → e < f.height b) → b ∈ r.has w t' := fun b hb hh => by
    refine hop b hb ?_
    rcases P.rooted w t' with h0 | ⟨c, hc, e, he⟩
    · exact h0 ▸ bot_le
    · have := low c hc
      have := P.ended c e _ he
      exact (P.binds c b e _ he (hh e (by omega))).1
  rcases hL with ⟨b, hb, h1⟩ | ⟨h0, b, hb, h, J, h1, h2⟩
  · exact hl (Or.inl ⟨b, pass b hb fun e he => by omega, h1⟩)
  · have := P.left b h J h2
    exact hl (Or.inr ⟨h0, b, pass b hb fun e he => by omega, h, J, h1, h2⟩)

/-- So it is if its blocks reach every node that is up at the end, by a time `t'`, and one of these is not above the level. A level gives `hop` from its
relay, for the nodes and times that its relay covers. -/
theorem none_of_hop (hn : ¬ Level r f justified (x + 1) s') {v : V} {t t' : Nat} (ht' : t' ≤ 4 * s' + 4)
    (hop : ∀ w ∈ r.up s' 4, ∀ b ∈ r.has v t, root w t' ≤ b → b ∈ r.has w t') : ¬ Lev f justified (x + 1) (r.has v t) := by
  unfold Level at hn
  push Not at hn
  obtain ⟨w, hw, hl⟩ := hn
  exact P.none_of (fun h => hl (h.mono (P.stores w _ _ ht'))) (hop w hw)

/-- **Nobody was above the level one hop before the end**, if one node that is up at the end is not above it. -/
theorem none_above (hn : ¬ Level r f justified (x + 1) s') (hs : s' ≤ n) {j : Nat} (hg : g ≤ j) (hj : j ≤ s') {v : V} (hv : v ∈ r.up j 3) {t : Nat} (ht : t ≤ 4 * j + 3) : ¬ Lev f justified (x + 1) (r.has v t) :=
  P.none_of_hop hn (t' := 4 * j + 4) (by omega) fun w hw b hb hr =>
    P.relay j hg (hj.trans hs) v hv w (hj.eq_or_lt.elim (fun e => e ▸ hw) fun h1 => P.before j 4 5 (by omega) (P.stayed j s' hg h1 hs hw)) b (P.stores v _ _ ht hb) hr

end Passing

/-! ## The frame of a node that is at level `x` and not above it -/

section Stays
variable {S : Set B} (left : ∀ b h J, justified b = some (h, J) → h < f.height b)

/-- No chain that the node knows is above height `x / 2`. -/
theorem Lev.greatest (hi : ¬ Lev f justified (x + 1) S) : ∀ b ∈ S, f.height b ≤ x / 2 := fun b hb => by
  by_contra h
  exact hi (Or.inl ⟨b, hb, by omega⟩)

include left in
/-- It knows one of this height. -/
theorem Lev.reached (lo : Lev f justified x S) (hi : ¬ Lev f justified (x + 1) S) : ∃ b ∈ S, f.height b = x / 2 := by
  rcases lo with ⟨b, hb, h⟩ | ⟨-, b, hb, h, J, h3, h4⟩
  · exact ⟨b, hb, le_antisymm (Lev.greatest hi b hb) (by omega)⟩
  · have := left b h J h4
    exact ⟨b, hb, le_antisymm (Lev.greatest hi b hb) (by omega)⟩

/-- If `x` is odd, it knows a chain that has justified a pair right below this height. -/
theorem Lev.paired (lo : Lev f justified x S) (hi : ¬ Lev f justified (x + 1) S) (hx : x % 2 = 1) : ∃ b ∈ S, ∃ h J, h + 1 = x / 2 ∧ justified b = some (h, J) := by
  rcases lo with ⟨b, hb, h⟩ | ⟨-, h⟩
  · have := Lev.greatest hi b hb
    omega
  · exact h

/-- If `x` is even, it knows none. -/
theorem Lev.unpaired (hi : ¬ Lev f justified (x + 1) S) (hx : x % 2 = 0) : ∀ b ∈ S, ∀ h J, justified b = some (h, J) → h + 1 ≠ x / 2 := fun b hb h J hJ e =>
  hi (Or.inr ⟨by omega, b, hb, h, J, by omega, hJ⟩)
end Stays

/-- **A node's root is at or below every block of the greatest height or one behind**, unless the chain that finalized it has justified a pair right below
the greatest height. With `Settling.finalized` that pair is the root, so the root is `top`. -/
theorem Passing.root_below (P : Passing r f justified root g n) {v : V} {t : Nat} (hi : ¬ Lev f justified (x + 1) (r.has v t)) {D : B} (hD : x / 2 ≤ f.height D + 1) :
    root v t ≤ D ∨ ∃ b ∈ r.has v t, ∃ h, h + 1 = x / 2 ∧ f.final b = some (h, root v t) := by
  rcases P.rooted v t with h0 | ⟨b, hb, e, he⟩
  · exact Or.inl (h0 ▸ bot_le)
  · have := Lev.greatest hi b hb
    have := P.ended b e _ he
    by_cases h : e < f.height D
    · exact Or.inl (P.binds b D e _ he h).1
    · exact Or.inr ⟨b, hb, e, by omega, he⟩

end Consensus.Layers.Today
end
