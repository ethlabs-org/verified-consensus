module
public import ConsensusLeanLayers.Check.Fast
public import ConsensusLeanLayers.Check.Framed
public import ConsensusLeanLayers.Check.GiveUp
public import ConsensusLeanLayers.Check.Rest
public import ConsensusLeanLayers.Combined.TodayLocksGlue
public import ConsensusLeanLayers.Combined.TodayBacked

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Preorder.Finite

public section

/-! # A proof that today's Goldilocks on paper recovers

Not part of the design and not measured.

A block is *firm* after a slot if a lock on it could be written there. A firm block above height `H`
is from a good slot (`age`), since a node has a block that it finds. The core is `fol`: all votes of
good slots extend every earlier firm block above height `H`. Two slow locks meet in a good slot, a
lock with half support makes a node give up all locks against it, and finality cannot rule the
block out, because the votes above height `H` are for firm blocks too. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Today

open Chain Finality Framed Relation

/-! ## Counting -/

/-- What more than half of those heard from support is on one chain with all that everybody voted for. The node need not have a block of the other votes. -/
theorem maj_meets {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B} (hc : Counts P.size) (h : r.Follows P) {s w d v C X} {E S : Votes V B}
    (hs : r.OnTime P.toCount s) (hv : v ∈ r.up s 2) (hES : E ⊆ S) (h2 : r.seen v s 2 ⊆ S) (h6 : Backed S (r.seen w s d))
    (hC : (r.outcome P).AllVoteFor s C) (hX : Majority P.size s E S X) : OneChain C X := by
  obtain ⟨x, hx, ⟨Y, hY, hXY⟩, -⟩ : (r.voters s ∩ support E S X).Nonempty := by
    by_contra hn
    have a1 := hc.union s (r.voters s) (support E S X)
    have a2 := hc.mono s (r.voters s ∪ support E S X) (heard S) (by
      rintro x (hx | ⟨⟨Y, hY, _⟩, _⟩)
      exacts [⟨_, h2 (hs.arrive x hx v hv)⟩, ⟨Y, hES hY⟩])
    have a3 := hc.mono s (heard S) (r.voters s ∪ r.others s) fun x ⟨Y, hY⟩ => (genuine_of h h6 hY).1
    have a4 := size_union_le hc s (r.voters s) (r.others s)
    have a5 : P.size s (r.others s) < P.size s (r.voters s) := hs.majority
    rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at a1
    unfold Majority at hX
    omega
  exact h.tree _ _ _ (hC x hx) (hXY.trans ((genuine_of h h6 (hES hY)).2 hx).le)

/-! ## Finality on one chain -/

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {f : Record V B} {enough : B → Set V → Prop} (hf : f.Rules enough)
include hf

/-- **Finality lets a node cross** a block that extends its root, also among the blocks of `D` only, if each block with which a chain that the
node knows left a height as great as that of `C` is on one chain with `C`, and in `D`. `N` is what the node knows. -/
theorem crosses_if {justified : B → Option (Nat × B)} (grows : ∀ a b, a ≤ b → f.height a ≤ f.height b)
    (justifies : ∀ b h J, justified b = some (h, J) → J ≤ b ∧ f.height J = h ∧ Record.Passed enough (f.leaving b) (h, J)) {C : B} {D : Set B} {N : Known B} (fin : N.chains.Finite)
    (below : ∀ b ∈ N.chains, ∀ a ≤ b, a ∈ N.chains) (pair : ∀ p, N.justified = some p → ∃ b ∈ N.chains, justified b = some p) (hr : N.root ≤ C) (hk : C ∈ N.chains) (hD : C ∈ D)
    (up : ∀ {b T}, b ∈ N.chains → f.height C ≤ f.height T → f.Decided justified enough b (f.height T, T) → ¬ T ≤ C → T ∈ D ∧ C ≤ T) : C ∈ ((N.limits f).inside D).cross := by
  suffices h : ∃ W ∈ (N.limits f).stop, W ∈ D ∧ C ≤ W from ⟨hr, let ⟨W, h1, h2, h3⟩ := h; ⟨W, ⟨h1, fun _ => h2⟩, h3⟩⟩
  obtain ⟨d, hd, hmax⟩ := Set.exists_max_image _ f.height fin ⟨_, hk⟩
  -- such a block is a place to stop, or the justified one is
  have stop : ∀ T ∈ N.chains, C ≤ T → T ∈ D → f.height d ≤ f.height T + 1 → ∃ W ∈ (N.limits f).stop, W ∈ D ∧ C ≤ W := by
    intro T hT hCT hTD hh
    have all : ∀ c' ∈ N.chains, f.height c' ≤ f.height T + 1 := fun c' hc' => (hmax c' hc').trans hh
    by_cases hJ : ∀ J, N.justified = some (f.height T, J) → J ≤ T
    · exact ⟨T, ⟨hT, hr.trans hCT, Or.inr ⟨all, hJ⟩⟩, hTD, hCT⟩
    · push Not at hJ
      obtain ⟨J, hJ, hn⟩ := hJ
      obtain ⟨b, hb, hbJ⟩ := pair _ hJ
      obtain ⟨hJb, hhJ, hq⟩ := justifies b _ J hbJ
      have := grows _ _ hCT
      obtain ⟨hJD, hCJ⟩ := up hb (by omega) ⟨hJb, hhJ ▸ hq, .inr (.inl (hhJ ▸ hbJ))⟩ fun h3 => hn (h3.trans hCT)
      refine ⟨J, ⟨below b hb J hJb, hr.trans hCJ, Or.inr ⟨fun c' hc' => hhJ ▸ all c' hc', fun J' hJ' => ?_⟩⟩, hJD, hCJ⟩
      rw [hhJ, hJ] at hJ'
      exact (Prod.mk.inj (Option.some.inj hJ')).2.ge
  by_cases hh : f.height d ≤ f.height C + 1
  · exact stop C hk le_rfl hD hh
  · -- the block with which the highest chain left the height before
    obtain ⟨T, hT, hhT, hq⟩ := hf.leave d (f.height d - 1) (by omega) (by omega)
    obtain ⟨hTD, hCT⟩ := up hd (by omega) ⟨hT, hhT.symm ▸ hq, .inl ⟨rfl, by dsimp only; omega⟩⟩ fun h3 => by have := grows _ _ h3; omega
    exact stop T (below d hd T hT) hCT hTD (by omega)
end

/-! ## Firm blocks -/

section Core
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat} {committee : Nat → Set V} {rank : B → Nat}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {enough : B → Set V → Prop}

/-- A lock on `X` could be written after slot `j`. -/
def Firm (k : Nat) (committee : Nat → Set V) (r : Run V B) (j : Nat) (X : B) : Prop := ∃ u R, r.result u j = some R ∧ X ≤ R ∧
  ((committee j).ncard ≤ 2 * (support (r.look u j 2 (4 * j + 6)).resolved (r.seen u j 6) X).ncard ∨ ∀ i ≤ j, j < i + k → r.Found i X)

theorem Firm.found {j : Nat} {X : B} (h : Firm k committee r j X) : r.Found j X := let ⟨u, R, h1, h2, _⟩ := h; ⟨u, R, h1, h2⟩
theorem Firm.down {j : Nat} {X Y : B} (hXY : X ≤ Y) (h : Firm k committee r j Y) : Firm k committee r j X := by
  obtain ⟨u, R, h1, h2, h3⟩ := h
  refine ⟨u, R, h1, hXY.trans h2, h3.imp (fun h => h.trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_ (Set.toFinite _))))
    fun h i a b => let ⟨u, R, h4, h5⟩ := h i a b; ⟨u, R, h4, hXY.trans h5⟩⟩
  exact fun x ⟨⟨Z, hZ, hz⟩, ho⟩ => ⟨⟨Z, hZ, hXY.trans hz⟩, ho⟩

/-- Every lock that may bind was written not long ago. -/
theorem written_of {v t X} (hX : X ∈ r.mayBind (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)) v t) : ∃ j < t, t < j + k ∧ Firm k committee r j X := by
  have lowers : ((locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within (fun (v : V) (t : Nat) => (K v t).limits f)).Lowers := (limitsMove V B (fun (_ : Nat) (A : Set V) => A.ncard) rank (locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c) (fun (v : V) (t : Nat) => (K v t).limits f) r.domain twoProposals r (Paper.numbersCount V)).lowers
    (GiveUp.givingUpLowers V B _ _ _)
  obtain ⟨L, rfl, h0, j, h1, H', M, h2, h3, h4⟩ : ∃ L : Lock B, L.block = X ∧ t < L.last ∧ ∃ j < t, ∃ H', ∃ M ∈
      (locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).writes j (fun i _ => r.notes v i) H', L.block ≤ M.block ∧ L.last = M.last :=
    hX.elim (fun ⟨L, hL, h⟩ => ⟨L, h, held_from lowers t L hL⟩) fun h => h.elim (fun ⟨_, L, hL, h⟩ => ⟨L, h, moved_from lowers L hL⟩)
      fun ⟨L, hL, h⟩ => ⟨L, h, left_from lowers L hL⟩
  rcases h2 with ⟨-, h5, h6⟩ | ⟨-, -, h6, h7⟩
  · obtain ⟨R, hR, hM⟩ := h5.2 j le_rfl (by omega)
    exact ⟨j, h1, by omega, Firm.down h3 ⟨v, R, hR, hM, Or.inr fun i a b => let ⟨R, hR, hM⟩ := h5.2 i a b; ⟨v, R, hR, hM⟩⟩⟩
  · obtain ⟨⟨R, hR, hM⟩, h8⟩ := h7.1.1
    have := FastLocks.addsUpWithin B k c j H'
    exact ⟨j, h1, by omega, Firm.down h3 ⟨v, R, hR, hM, Or.inl h8⟩⟩

/-- Before slot `i` some block above height `H` was firm. From then on a node may sleep. -/
@[expose] def Later (H k : Nat) (committee : Nat → Set V) (r : Run V B) (f : Record V B) (i : Nat) : Prop := ∃ j < i, ∃ N, H < f.height N ∧ Firm k committee r j N

/-- After a renewal in slot `a` this is so for every later slot. -/
theorem Renewed.later {a : Nat} (hren : Renewed f (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) r.domain) r g H a) {i : Nat} (hi : a < i) : Later H k committee r f i :=
  let ⟨_, T, hT₀, hT⟩ := hren.raised
  let ⟨j, hj, _, fT⟩ := written_of (Or.inl hT₀)
  ⟨j, by omega, T, hT, fT⟩

/-- What is given. -/
structure Setting (k c g H : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (enough : B → Set V → Prop) : Prop where
  runs : BackedRuns k c committee rank r f justified K enough
  members : ∀ s, r.voters s ∪ r.others s ⊆ committee s
  few : f.Binds
  stayed : ∀ s, (∀ i, g ≤ i → i < s → r.Good (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain).toCount i) →
    ∀ v ∈ r.up s 4, ∀ i, g ≤ i → i < s → v ∈ r.up i 5 ∨ Later H k committee r f i
  old : ∀ v, ∀ b ∈ r.has v (4 * g + 2), f.height b ≤ H

namespace Setting
variable (S : Setting k c g H committee rank r f justified K enough)
include S

theorem counts : Counts (fun (_ : Nat) (A : Set V) => A.ncard) := Paper.numbersCount V
theorem chain : r.Follows (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)) := S.runs.chain
theorem tree : Tree B := S.runs.finality.tree
theorem counted : r.Counted (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)) := countingWorks V B (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)) r S.counts S.chain
theorem law : Lawful (fun (v : V) (t : Nat) => (K v t).limits f) (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)) r := fromEnough V B f justified K (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)) r enough S.runs.finality S.runs.tied S.chain.stores (by rintro v _ ⟨L, hL, -⟩; exact hL.elim)
theorem cross : ∀ v t, ((fun (v : V) (t : Nat) => (K v t).limits f) v t).cross.Finite := fun v t => (S.runs.tied.knows.finite v t).subset
  fun _ ⟨_, _, hW, hC⟩ => S.runs.tied.knows.below v t _ (S.runs.tied.same v t ▸ hW.1) _ hC
theorem dom : Domain r r.domain := (domains V B (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)) r S.chain S.runs.tied.knows).1
theorem lowers : ((locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within (fun (v : V) (t : Nat) => (K v t).limits f)).Lowers := (limitsMove V B (fun (_ : Nat) (A : Set V) => A.ncard) rank (locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c) (fun (v : V) (t : Nat) => (K v t).limits f) r.domain twoProposals r S.counts).lowers
  (GiveUp.givingUpLowers V B _ _ _)

theorem written {v t X} (hX : X ∈ r.mayBind (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)) v t) : ∃ j < t, t < j + k ∧ Firm k committee r j X := written_of hX

/-- A finalized block is on every chain that has left its height. -/
theorem final_on {b h F d} (hb : f.final b = some (h, F)) (hd : h < f.height d) : F ≤ d ∧ f.height F = h :=
  S.few _ _ _ _ hb hd

/-- What a result extends has a majority at this node. -/
theorem found_has {i y X R} (hR : r.result y i = some R) (hX : X ≤ R) :
    Majority (fun (_ : Nat) (A : Set V) => A.ncard) i (r.look y i 2 (4 * i + 6)).resolved (r.seen y i 6) X :=
  let ⟨_, h1, _, h2⟩ := (S.chain.results i y (awake_of S.chain hR) X).2 ⟨R, hR, hX⟩
  majority_mono S.counts h1 h2

/-- **A node finds a block above height `H` only from slot `g` on**, because it has the block then. -/
theorem age {j X} (hX : H < f.height X) (h : r.Found j X) : g ≤ j := by
  obtain ⟨y, R, hR, hXR⟩ := h
  have hk := S.runs.tied.knows
  obtain ⟨x, Y, hY, hXY⟩ := voter S.counts (S.found_has hR hXR)
  by_contra hg
  have := S.old y X (S.chain.stores y _ _ (by omega) (hk.below _ _ Y hY.2.1 X hXY))
  omega

/-- **A height is left only with firm blocks.** -/
theorem passed_firm : ∀ t w b h T, b ∈ r.has w t → f.Decided justified enough b (h, T) →
    T = ⊥ ∨ ∃ j, 4 * (j + 1) + 2 < t ∧ Firm k committee r j T := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro w b h T hb hq
  obtain ⟨t', h2, y, ⟨h0, X, hX, h3⟩ | h3⟩ := S.runs.tied.backed w t b hb _ hq
  · obtain ⟨j, h4, -, h6⟩ := S.written (Or.inl hX)
    exact Or.inr ⟨j, by omega, h6.down h3⟩
  · rcases S.runs.tied.root y t' with h0 | ⟨b', hb', e, he⟩
    · exact Or.inl (le_bot_iff.1 (h0 ▸ h3))
    rcases ih t' h2 y b' e _ hb' (S.runs.finality.decided he) with h0 | ⟨j, h8, h9⟩
    · exact Or.inl (le_bot_iff.1 (h0 ▸ h3))
    · exact Or.inr ⟨j, by omega, h9.down h3⟩

/-- In the same words for what all voted for. -/
theorem passed_all {i w t b h T} (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (ht : t ≤ 4 * (i + 1) + 2) (hb : b ∈ r.has w t) (hh : H < h) (hT : f.height T = h)
    (hq : f.Decided justified enough b (h, T)) : (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i T := by
  rcases S.passed_firm t w b h T hb hq with rfl | ⟨j, h1, h2⟩
  · exact fun _ _ => bot_le
  · exact hF j (by omega) T (hT ▸ hh) h2

/-- A root is followed, or it is so low that every chain above height `H` has it. -/
theorem root_cases {i w t} (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (ht : t ≤ 4 * (i + 1) + 2) :
    (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i (K w t).root ∨ f.height (K w t).root ≤ H ∧ ∀ C, H < f.height C → (K w t).root ≤ C := by
  rcases S.runs.tied.root w t with h0 | ⟨b, hb, e, he⟩
  · exact Or.inl (h0 ▸ fun _ _ => bot_le)
  have h4 := (S.runs.finality.finalize b e _ he).2.1
  have h6 := (S.final_on he h4).2
  rcases Nat.lt_or_ge H e with h | h
  · exact Or.inl (S.passed_all hF ht hb h h6 (S.runs.finality.decided he))
  · exact Or.inr ⟨h6 ▸ h, fun C hC => (S.final_on he (by omega)).1⟩

theorem root_one {i w t C} (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (ht : t ≤ 4 * (i + 1) + 2) (hC : H < f.height C) (h1 : ∀ X, (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i X → OneChain C X) : OneChain C (K w t).root :=
  (S.root_cases hF ht).elim (h1 _) fun h => Or.inr (h.2 C hC)

/-- With a block above height `H`, all roots are followed. -/
theorem roots {i C} (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (hC : H < f.height C) (h1 : (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i C) : r.RootsFollowed (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)) i := fun _ =>
  (S.root_cases hF le_rfl).elim id fun h x hx => (h.2 C hC).trans (h1 x hx)

/-- **Finality lets a node cross** a block above height `H` that extends its root and is on one chain with all that everybody voted for, also among
the blocks of `D` only, if `C` is one of them and so is all that everybody voted for. `N` is what a node knows, also between two of its times. -/
theorem crosses {i w t C} {D : Set B} {N : Known B} (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (ht : t ≤ 4 * (i + 1) + 2) (sub : N.chains ⊆ r.has w t) (below : ∀ b ∈ N.chains, ∀ a ≤ b, a ∈ N.chains)
    (pair : ∀ p, N.justified = some p → ∃ b ∈ N.chains, justified b = some p) (hr : N.root ≤ C) (hk : C ∈ N.chains) (hC : H < f.height C) (h1 : ∀ X, (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i X → OneChain C X)
    (hD : C ∈ D) (hall : ∀ T, H < f.height T → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i T → T ∈ D) : C ∈ ((N.limits f).inside D).cross := by
  refine crosses_if S.runs.finality S.runs.tied.grows S.runs.tied.justifies ((S.runs.tied.knows.finite w t).subset sub) below pair hr hk hD fun hb hh hq hn => ?_
  have a := S.passed_all hF ht (sub hb) (by omega) rfl hq
  exact ⟨hall _ (by omega) a, (h1 _ a).resolve_right hn⟩

/-- **Finality does not rule out** such a block at the times at which a node acts for the chain. -/
theorem fits {i v t C} {D : Set B} (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (ht : t ≤ 4 * (i + 1) + 2) (hk : C ∈ r.has v t) (hC : H < f.height C) (h1 : ∀ X, (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i X → OneChain C X)
    (hD : C ∈ D) (hall : ∀ T, H < f.height T → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i T → T ∈ D) : (((K v t).limits f).inside D).Fits C :=
  have same := S.runs.tied.same v t
  (S.root_one hF ht hC h1).symm.imp (fun hr => S.crosses hF ht same.le (same ▸ S.runs.tied.knows.below v t) (same ▸ S.runs.tied.pair v t) hr (same ▸ hk) hC h1 hD hall) id

theorem fits_all {i v t C} (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (ht : t ≤ 4 * (i + 1) + 2) (hk : C ∈ r.has v t) (hC : H < f.height C) (h1 : ∀ X, (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i X → OneChain C X) :
    ((K v t).limits f).Fits C := by
  have := S.fits hF ht hk hC h1 (D := Set.univ) trivial fun _ _ _ => trivial
  rwa [inside_univ] at this

/-- A block above height `H` that everybody voted for, a node has in time. -/
theorem in_time {i v C} (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (hs : (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) i) (hv : v ∈ r.up i 2) (hC : H < f.height C) (h1 : (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i C) : InTime r v i C :=
  let ⟨x, hx⟩ := S.counted.someone i hs.toOnTime
  ⟨_, S.chain.stores v _ _ (by omega) (hs.blocks x hx v hv (followed_at S.chain (S.roots hF hC h1) (by omega) x hx)), h1 x hx⟩

/-- **A voter can go to** a block above height `H` that it has in time. -/
theorem goes {i v C} (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (hs : (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) i) (hv : v ∈ r.up i 2) (hC : H < f.height C) (h1 : ∀ X, (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i X → OneChain C X) (hW : InTime r v i C) :
    Goes (fun (v : V) (t : Nat) => (K v t).limits f) r.domain v i C := by
  have inD : ∀ {C}, InTime r v i C → C ∈ r.domain v i := fun ⟨W, hW, hCW⟩ => S.dom.below v i W (S.dom.frozen v i hW) _ hCW
  exact S.fits hF (by omega) (inD hW).1 hC h1 (inD hW) fun T hT hTa => inD (S.in_time hF hs hv hT hTa)

theorem clear {i C} (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (hs : (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) i) (hC : H < f.height C) (h1 : ∀ X, (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i X → OneChain C X) : Clear (fun (v : V) (t : Nat) => (K v t).limits f) r.domain (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)) r (i + 1) C := by
  refine ⟨fun v => S.root_one hF le_rfl hC h1, fun v i' e hv => ?_⟩
  obtain rfl : i' = i := by omega
  exact ⟨fun hX => S.fits_all hF (by omega) hX hC h1, fun _ _ hW => S.goes hF hs (S.chain.before _ 2 4 (by omega) hv) hC h1 hW⟩

/-! ## Results -/

theorem maj_one {i w X Y} (hX : (fun (t : Nat) (w : V) (X : B) => Majority (fun (_ : Nat) (A : Set V) => A.ncard) t (r.view twoProposals w t).resolved (r.view twoProposals w t).all X) i w X) (hY : (fun (t : Nat) (w : V) (X : B) => Majority (fun (_ : Nat) (A : Set V) => A.ncard) t (r.view twoProposals w t).resolved (r.view twoProposals w t).all X) i w Y) : OneChain X Y := S.counted.one i _ X Y view_sub hX hY

/-- A block with a majority in a view is on one chain with all that everybody voted for. -/
theorem maj_all {i w X} (hs : (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) i) (hw : w ∈ r.up i 5) (hX : (fun (t : Nat) (w : V) (X : B) => Majority (fun (_ : Nat) (A : Set V) => A.ncard) t (r.view twoProposals w t).resolved (r.view twoProposals w t).all X) i w X) : ∀ Z, (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i Z → OneChain X Z := fun _ hZ =>
  (maj_meets S.counts S.chain hs.toOnTime (S.chain.before i 2 5 (by omega) hw) view_sub ((S.chain.keeps i 3 (by omega) w (S.chain.before i 3 5 (by omega) hw) 2 (by omega)).trans Set.subset_union_left) (view_le S.chain hw) hZ hX).symm

theorem all_maj {i w X} (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (hs : (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) i) (hh : H < f.height X) (hX : (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i X) (hw : w ∈ r.up i 5) : (fun (t : Nat) (w : V) (X : B) => Majority (fun (_ : Nat) (A : Set V) => A.ncard) t (r.view twoProposals w t).resolved (r.view twoProposals w t).all X) i w X :=
  maj_next S.chain S.counted hs.toOnTime (S.roots hF hh hX) hX hw

theorem found_maj {i X w} (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (hs : (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) i) (hX : H < f.height X) (h : r.Found i X) (hw : w ∈ r.up i 5) : (fun (t : Nat) (w : V) (X : B) => Majority (fun (_ : Nat) (A : Set V) => A.ncard) t (r.view twoProposals w t).resolved (r.view twoProposals w t).all X) i w X ∧ InTime r w i X := by
  obtain ⟨y, R, hR, hXR⟩ := h
  have hy := awake_of S.chain hR
  have all : (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) i X → (fun (t : Nat) (w : V) (X : B) => Majority (fun (_ : Nat) (A : Set V) => A.ncard) t (r.view twoProposals w t).resolved (r.view twoProposals w t).all X) i w X ∧ InTime r w i X := fun h => ⟨S.all_maj hF hs hX h hw, S.in_time hF hs (S.chain.before i 2 5 (by omega) hw) hX h⟩
  have h := S.found_has hR hXR
  · have hsub := S.chain.keeps i 6 le_rfl y hy 2 (by omega)
    rcases S.root_one (w := w) (t := 4 * i + 5) hF (by omega) hX fun Z hZ =>
      (maj_meets S.counts S.chain hs.toOnTime (S.chain.before i 2 6 (by omega) hy) (fun _ hx => hsub hx.1) hsub (backed_of le_rfl) hZ h).symm with h1 | h1
    · rcases S.root_cases (w := w) (t := 4 * i + 5) hF (by omega) with h2 | ⟨h2, -⟩
      · exact all fun x hx => h1.trans (h2 x hx)
      · have := S.runs.tied.grows _ _ h1
        omega
    · exact S.counted.passed i X hs y hy h w hw h1

theorem found_one {i X Y} (hm : ∀ w ∈ r.up i 5, (fun (t : Nat) (w : V) (X : B) => Majority (fun (_ : Nat) (A : Set V) => A.ncard) t (r.view twoProposals w t).resolved (r.view twoProposals w t).all X) i w X) (h : r.Found i Y) : OneChain X Y := by
  obtain ⟨y, R, hR, hYR⟩ := h
  have hy := awake_of S.chain hR
  exact S.maj_one (hm y (S.chain.before i 5 6 (by omega) hy)) (S.counted.own i Y y hy (S.found_has hR hYR))

/-! ## Locks against a block with half support are given up -/

theorem give_one {j u w X L} (hs : (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) j) (hu : u ∈ r.awake j) (hw : w ∈ r.up j 5) (hr : (K w (4 * j + 5)).root ≤ X)
    (hh : (committee j).ncard ≤ 2 * (support (r.look u j 2 (4 * j + 6)).resolved (r.seen u j 6) X).ncard) :
    OneChain X (givingUp (fun (_ : Nat) (A : Set V) => A.ncard) committee j (r.used twoProposals w j) L).block := by
  change OneChain X (highestUpTo _ L.block)
  unfold highestUpTo
  split
  swap; · exact Or.inr bot_le
  rename_i hex
  obtain ⟨-, hz⟩ := hex.choose_spec.1
  set Z := hex.choose
  by_contra hn
  obtain ⟨b1, b2⟩ := hs.relay 2 le_rfl (by omega) u (S.chain.before j 2 6 (by omega) hu) w (S.chain.before j 3 5 (by omega) hw) (by omega)
  have hrt : (K w (4 * j + 3)).root ≤ X := (S.chain.climbs w (4 * j + 3) (4 * j + 5) (by omega)).trans hr
  have hsub : support (r.look u j 2 (4 * j + 6)).resolved (r.seen u j 6) X ⊆ opponents (r.used twoProposals w j) Z ∩ committee j := by
    rintro x ⟨⟨Y, hY, hXY⟩, -⟩
    refine ⟨?_, S.members j (S.chain.genuine u j 2 x Y hY.1).1⟩
    rcases b1 x Y hY.1 with h | ⟨Y1, Y2, h1, h2, h3⟩
    · refine Or.inl ⟨Y, ⟨Or.inl ⟨h, b2 Y hY.2.1 (hrt.trans hXY), (S.chain.roots w _).le.trans (hr.trans hXY)⟩, hw⟩, fun h => hn ?_⟩
      exact h.elim (fun h => Or.inl (hXY.trans h)) fun h => S.tree _ _ _ hXY h
    · exact Or.inr ⟨Y1, Y2, ⟨Or.inl h1, hw⟩, ⟨Or.inl h2, hw⟩, h3⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hz : 2 * (opponents (r.used twoProposals w j) Z ∩ committee j).ncard < (committee j).ncard := hz
  omega

theorem sound : (locks (B := B) (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).writes.Sound k :=
  (locks_laws (V := V) (B := B) chainWorks FastLocks.fastWorks FastLocks.addsUpWithin Paper.slowLocks_ok Paper.slowFair GiveUp.givingUpLowers
    GiveUp.givingUpKeeps (fun (_ : Nat) (A : Set V) => A.ncard) committee k c S.counts).1

/-- If no lock that a node votes with is against `X`, none that it holds after the next count is. A node that sleeps through the vote keeps its locks. -/
theorem held_one {m v X} (maj : ∀ w ∈ r.up m 5, (fun (t : Nat) (w : V) (X : B) => Majority (fun (_ : Nat) (A : Set V) => A.ncard) t (r.view twoProposals w t).resolved (r.view twoProposals w t).all X) m w X)
    (h : v ∈ r.up m 5 → ∀ L ∈ ((locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within (fun (v : V) (t : Nat) => (K v t).limits f)).moved v m (r.used twoProposals v m)
      (((locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within (fun (v : V) (t : Nat) => (K v t).limits f)).held v (r.diary twoProposals v) m), OneChain X L.block)
    (h' : v ∉ r.up m 5 → ∀ L ∈ ((locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within (fun (v : V) (t : Nat) => (K v t).limits f)).held v (r.diary twoProposals v) m, OneChain X L.block) :
    ∀ L ∈ ((locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within (fun (v : V) (t : Nat) => (K v t).limits f)).held v (r.diary twoProposals v) (m + 1), OneChain X L.block := by
  rintro M' ⟨hM', hl⟩
  obtain ⟨M, hM, hle, hla⟩ := stored_from S.lowers M' hM'
  refine one_down S.tree (?_ : OneChain X M.block) le_rfl hle
  rw [hla] at hl
  rcases hM with hM | hM
  · by_cases hv : v ∈ r.up m 5
    · rw [Locks.next, ite_eq_left (show (r.diary twoProposals v).settles m from hv)] at hM
      exact h hv M hM
    · rw [Locks.next, ite_eq_right (show ¬ (r.diary twoProposals v).settles m from hv)] at hM
      exact h' hv M hM
  · obtain ⟨R', hR', hM'⟩ := S.sound.rests _ _ _ M hM hl
    exact S.found_one maj ⟨v, R', hR', hM'⟩

theorem firm_maj {j i X} (hji : j ≤ i) (hX : H < f.height X) (hf : Firm k committee r j X) (hs : (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) i) (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) : ∀ w ∈ r.up i 5, (fun (t : Nat) (w : V) (X : B) => Majority (fun (_ : Nat) (A : Set V) => A.ncard) t (r.view twoProposals w t).resolved (r.view twoProposals w t).all X) i w X ∧ InTime r w i X := by
  intro w hw
  rcases hji.eq_or_lt with rfl | h
  · exact S.found_maj hF hs hX hf.found hw
  · exact ⟨S.all_maj hF hs hX (hF j h X hX hf) hw, S.in_time hF hs (S.chain.before i 2 5 (by omega) hw) hX (hF j h X hX hf)⟩

/-- **No lock with which a node votes right after slot `j` is against a block above height `H` that is firm there.** -/
theorem moved_awake {v j X} (hX : H < f.height X) (hf : Firm k committee r j X) (hs : ∀ i, g ≤ i → i ≤ j → (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) i)
    (hF : ∀ i, g ≤ i → i ≤ j → (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (hv : v ∈ r.up j 5) :
    ∀ L ∈ ((locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within (fun (v : V) (t : Nat) => (K v t).limits f)).moved v j (r.used twoProposals v j)
      (((locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within (fun (v : V) (t : Nat) => (K v t).limits f)).held v (r.diary twoProposals v) j), OneChain X L.block := by
  have hg := S.age hX hf.found
  have maj : ∀ w ∈ r.up j 5, (fun (t : Nat) (w : V) (X : B) => Majority (fun (_ : Nat) (A : Set V) => A.ncard) t (r.view twoProposals w t).resolved (r.view twoProposals w t).all X) j w X := fun w hw => (S.firm_maj le_rfl hX hf (hs j hg le_rfl) (hF j hg le_rfl) w hw).1
  obtain ⟨u, R, hR, hXR, hh | hr⟩ := hf
  · -- half of the committee supports it: the node gives up what is against it
    rintro _ ⟨M, -, rfl⟩
    have hro : OneChain X (K v (4 * j + 5)).root := S.root_one (hF j hg le_rfl) (by omega) hX (S.maj_all (hs j hg le_rfl) hv (maj v hv))
    rcases highestUpTo_stays (stays := fun C => C ∈ ((fun (v : V) (t : Nat) => (K v t).limits f) v (4 * j + 5)).cross ∧ C ≤ ((locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).moves v j (r.used twoProposals v j) M).block ∨
      C ≤ ((fun (v : V) (t : Nat) => (K v t).limits f) v (4 * j + 5)).root) (Or.inr bot_le) M.block with ⟨h1, h⟩ | h
    · rcases hro with h2 | h2
      · exact Or.inl (h2.trans h1.1)
      · exact one_down S.tree (S.give_one (hs j hg le_rfl) (awake_of S.chain hR) hv h2 hh) le_rfl h
    · exact one_down S.tree hro le_rfl h
  · -- it rests on `k` slots, and meets the other lock in one of them
    intro L hL
    obtain ⟨i, h1, h2, h3⟩ := S.written (Or.inr (Or.inl ⟨_, L, hL, rfl⟩))
    have hi := hr i h1.le (by omega)
    have h6 := S.age hX hi
    exact S.found_one (fun w hw => (S.found_maj (hF i h6 h1.le) (hs i h6 h1.le) hX hi hw).1) h3.found

/-- **Nor is one that it holds later**, also if it sleeps then. -/
theorem lock_awake {t v j X} (hjt : j ≤ t) (hX : H < f.height X) (hf : Firm k committee r j X) (hs : ∀ i, g ≤ i → i ≤ t → (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) i)
    (hF : ∀ i, g ≤ i → i ≤ t → (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (hv : v ∈ r.up j 5) :
    ∀ m, j ≤ m → m ≤ t → ∀ L ∈ ((locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within (fun (v : V) (t : Nat) => (K v t).limits f)).held v (r.diary twoProposals v) (m + 1), OneChain X L.block := by
  have hg := S.age hX hf.found
  have maj : ∀ i, j ≤ i → i ≤ t → ∀ w ∈ r.up i 5, (fun (t : Nat) (w : V) (X : B) => Majority (fun (_ : Nat) (A : Set V) => A.ncard) t (r.view twoProposals w t).resolved (r.view twoProposals w t).all X) i w X := fun i h1 h2 w hw => (S.firm_maj h1 hX hf (hs i (by omega) h2) (hF i (by omega) h2) w hw).1
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun _ => S.held_one (maj j le_rfl hjt) (fun _ => S.moved_awake hX hf (fun i h1 h2 => hs i h1 (h2.trans hjt)) (fun i h1 h2 => hF i h1 (h2.trans hjt)) hv) (absurd hv)
  | succ m hm ih =>
    intro hmt
    refine S.held_one (maj (m + 1) (by omega) hmt) (fun _ => ?_) fun _ => ih (by omega)
    rintro _ ⟨M, hM, rfl⟩
    exact one_down S.tree (ih (by omega) M hM) le_rfl (S.lowers.1 v (m + 1) _ M).1

/-- Two firm blocks above height `H` are on one chain. -/
theorem firm_one {i j X Y} (hij : i ≤ j) (hX : H < f.height X) (h1 : Firm k committee r i X) (h2 : Firm k committee r j Y) (hs : (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) j)
    (hF : (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) j) : OneChain X Y :=
  S.found_one (fun w hw => (S.firm_maj hij hX h1 hs hF w hw).1) h2.found

/-- **No lock is against a firm block above height `H`**, also at a node that slept, if it slept only after some such block was firm. It gave up the old locks
that are against the first of these blocks, and later ones are on its chain. -/
theorem lock_one {t v j X} (hjt : j ≤ t) (hX : H < f.height X) (hf : Firm k committee r j X) (hs : ∀ i, g ≤ i → i ≤ t → (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) i)
    (hF : ∀ i, g ≤ i → i ≤ t → (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i) (aw : ∀ i, g ≤ i → i ≤ t → v ∈ r.up i 5 ∨ Later H k committee r f i) :
    (∀ L ∈ ((locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within (fun (v : V) (t : Nat) => (K v t).limits f)).moved v t (r.used twoProposals v t)
      (((locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within (fun (v : V) (t : Nat) => (K v t).limits f)).held v (r.diary twoProposals v) t), v ∈ r.up t 5 → OneChain X L.block) ∧
    ∀ L ∈ ((locks (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within (fun (v : V) (t : Nat) => (K v t).limits f)).held v (r.diary twoProposals v) (t + 1), OneChain X L.block := by
  classical
  have hex : ∃ j N, H < f.height N ∧ Firm k committee r j N := ⟨j, X, hX, hf⟩
  obtain ⟨N, hN, fN⟩ := Nat.find_spec hex
  have hmin := fun i (h : i < Nat.find hex) => Nat.find_min hex h
  have hj₀ : Nat.find hex ≤ j := Nat.find_min' hex ⟨X, hX, hf⟩
  generalize Nat.find hex = j₀ at fN hmin hj₀
  have hg := S.age hN fN.found
  have hv : v ∈ r.up j₀ 5 := (aw j₀ hg (by omega)).resolve_right fun ⟨i, h1, N', h2⟩ => hmin i h1 ⟨N', h2⟩
  have grows := S.runs.tied.grows
  -- whatever is firm and not against `N` is not against `X`
  have key : ∀ {i Y}, i ≤ t → Firm k committee r i Y → OneChain N Y → OneChain X Y := fun {i Y} hi hY one => by
    by_cases hh : H < f.height Y
    · rcases le_total i j with h | h
      · exact (S.firm_one h hh hY hf (hs j (by omega) hjt) (hF j (by omega) hjt)).symm
      · exact S.firm_one h hX hf hY (hs i (by omega) hi) (hF i (by omega) hi)
    · have hle : Y ≤ N := one.resolve_left fun h => by have := grows _ _ h; omega
      exact (S.firm_one hj₀ hN fN hf (hs j (by omega) hjt) (hF j (by omega) hjt)).elim (fun h => Or.inr (hle.trans h)) fun h => S.tree _ _ _ h hle
  have held := S.lock_awake (hj₀.trans hjt) hN fN hs hF hv
  refine ⟨fun L hL hvt => ?_, fun L hL => ?_⟩
  · obtain ⟨i, h1, -, h2⟩ := S.written (Or.inr (Or.inl ⟨_, L, hL, rfl⟩))
    refine key h1.le h2 ?_
    rcases (hj₀.trans hjt).eq_or_lt with rfl | h
    · exact S.moved_awake hN fN hs hF hvt L hL
    · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
      obtain ⟨M, hM, rfl⟩ := hL
      exact one_down S.tree (held m (by omega) (by omega) M hM) le_rfl (S.lowers.1 v (m + 1) _ M).1
  · obtain ⟨i, h1, -, h2⟩ := S.written (Or.inl ⟨L, hL, rfl⟩)
    exact key (by omega) h2 (held t (hj₀.trans hjt) le_rfl L hL)

/-- **All votes extend every firm block above height `H`**, as long as the slots stay good. -/
theorem fol : ∀ s, (∀ i, g ≤ i → i < s → (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) i) → (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs j hj X hX hf v hv
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hg := S.age hX hf.found
  have hF : ∀ i, g ≤ i → i ≤ t → (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r j X → (Outcome.AllVoteFor (Run.outcome r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)))) s X) i := fun i h1 h2 => ih i (by omega) fun i' h3 h4 => hs i' h3 (by omega)
  have hs' : ∀ i, g ≤ i → i ≤ t → (Run.Good r (goldilocks k c committee rank (fun (v : V) (t : Nat) => (K v t).limits f) (Run.domain r)).toCount) i := fun i h1 h2 => hs i h1 (by omega)
  have hvt := S.chain.joined t hv
  have aw : ∀ i, g ≤ i → i ≤ t → v ∈ r.up i 5 ∨ Later H k committee r f i := fun i h1 h2 => h2.lt_or_eq.elim (S.stayed t (fun i h3 h4 => hs i h3 (by omega)) v (S.chain.before t 4 5 (by omega) hvt) i h1) fun h => Or.inl (h ▸ hvt)
  obtain ⟨hm, hW⟩ := S.firm_maj (by omega) hX hf (hs' t (by omega) le_rfl) (hF t (by omega) le_rfl) v hvt
  obtain ⟨q, q2, q3⟩ := clearReads S.counts S.dom S.runs.tied.knows S.cross S.chain S.law.untilVote
  have one := S.maj_all (hs' t (by omega) le_rfl) hvt hm
  refine vote_majority S.chain q (TwoProposers.twoProposalsOk V B).1 hv hm (fun Y ⟨L, hL, e⟩ => e ▸ (S.lock_one (by omega) hX hf hs' hF aw).1 L hL hvt) ?_
    (q3 v t X (S.goes (hF t (by omega) le_rfl) (hs' t (by omega) le_rfl) (S.chain.before t 2 5 (by omega) hvt) hX one hW))
  rw [q2]
  exact S.clear (hF t (by omega) le_rfl) (hs' t (by omega) le_rfl) hX one

end Setting
end Core

/-- What else holds in a slot `s` after the renewal. The output needs it. -/
structure After {V B : Type} [PartialOrder B] [OrderBot B] (P : Parts V B) (r : Run V B) (f : Record V B) (K : V → Nat → Known B) (g a s : Nat) : Prop where
  roots : r.RootsFollowed P s
  fits : ∀ v ∈ r.up s 2, ∀ C, (∀ X, (r.outcome P).AllVoteFor s X → OneChain C X) → ∀ t, 4 * s + 2 ≤ t → t ≤ 4 * (s + 1) + 2 → C ∈ r.has v t → ((K v t).limits f).Fits C
  confirms : ∀ C, (r.outcome P).AllVoteFor s C → ∀ v ∈ r.awake s, r.Confirms P v s C
  carries : ∀ C, (r.outcome P).AllVoteFor s C → (r.outcome P).AllVoteFor (s + 1) C
  /-- An honest leader builds on what everybody voted for, and if it is the only one, everybody votes for its block. -/
  leads : ∀ p Q, (p, Q) ∈ r.leaders (s + 1) → ∀ C, (r.outcome P).AllVoteFor s C → C ≤ Q.parent
  exact : ∀ p Q, r.OnlyLeader s p Q → (r.outcome P).AllVoteFor (s + 1) Q.block
  /-- Also the locks that expired with the last count, if the node voted before it. -/
  locks : ∀ v, (∀ i, g ≤ i → i < s → v ∈ r.up i 5 ∨ a < i) → (∀ X ∈ r.mayBind P v s, (r.outcome P).AllVoteFor s X) ∧
    ∀ m, s = m + 1 → v ∈ r.up m 5 → ∀ X, X ∈ r.locks P v s ∨ X ∈ P.vetoes r v m → (r.outcome P).AllVoteFor s X

theorem recovers_after {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (enough : B → Set V → Prop) (g H a : Nat) :
    let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
    BackedRuns k c committee rank r f justified K enough → (∀ s, r.voters s ∪ r.others s ⊆ committee s) →
      f.Binds → Renewed f P r g H a →
        Recovered f P r a ∧ 0 < a ∧ ∀ s, (r.outcome P).Settled 1 a s → After P r f K g a s := by
  intro P hruns hmem hfew hren
  have later : ∀ {i}, a < i → Later H k committee r f i := hren.later
  have S : Setting k c g H committee rank r f justified K enough := ⟨hruns, hmem, hfew, fun s hs v hv i h1 h2 => (hren.stayed s hs v hv i h1 h2).imp_right later, hren.old⟩
  have tied := S.runs.tied
  have h : r.Follows P := S.chain
  have hc : r.Counted P := S.counted
  -- the block of the renewal
  obtain ⟨v₀, T, hT₀, hT⟩ := hren.raised
  obtain ⟨j₀, hj, -, fT⟩ := S.written (Or.inl hT₀)
  have hgj := S.age hT fT.found
  obtain ⟨q, q2, q3⟩ := clearReads S.counts S.dom tied.knows S.cross S.chain S.law.untilVote
  have hb := (TwoProposers.twoProposalsOk V B).1
  -- good slots since the end of the disturbance
  have gd : ∀ {n}, (r.outcome P).GoodFrom a n → ∀ i, g ≤ i → i ≤ n → r.Good P.toCount i := fun hn i h1 h2 =>
    (Nat.le_total i a).elim (fun h => hren.good i h1 h) fun h => hn i h h2
  have fol : ∀ {t}, (r.outcome P).GoodFrom a t → ∀ j < t, ∀ X, H < f.height X → Firm k committee r j X → (r.outcome P).AllVoteFor t X :=
    fun ht => S.fol _ fun i h1 h2 => gd ht i h1 h2.le
  have aT : ∀ {t}, a ≤ t → (r.outcome P).GoodFrom a t → (r.outcome P).AllVoteFor t T := fun h1 ht => fol ht j₀ (by omega) T hT fT
  -- roots are followed
  have fl : ∀ {t}, a ≤ t → (r.outcome P).GoodFrom a t → r.RootsFollowed P t := fun h1 ht => S.roots (fol ht) hT (aT h1 ht)
  -- a block that is not above `H` lies below `T`
  have low : ∀ {t}, a ≤ t → (r.outcome P).GoodFrom a t → ∀ {C}, (∀ X, (r.outcome P).AllVoteFor t X → OneChain C X) → ¬ H < f.height C → C ≤ T :=
    fun h1 ht _ hC hh => (hC T (aT h1 ht)).resolve_right fun h => by have := tied.grows _ _ h; omega
  have hroot : ∀ {t}, a ≤ t → (r.outcome P).GoodFrom a t → ∀ {C}, (∀ X, (r.outcome P).AllVoteFor t X → OneChain C X) → ∀ w, ∀ t' ≤ 4 * (t + 1) + 2, OneChain C (K w t').root :=
    fun h1 ht _ hC w t' h2 => hC _ (followed_at h (fl h1 ht) h2)
  have fit : ∀ {l : Limits B} {C}, C ≤ T → OneChain C l.root → l.Fits T → l.Fits C := fun hCT h2 h3 =>
    h3.elim (fun ⟨_, W, hW, h3⟩ => h2.symm.imp (fun h2 => ⟨h2, W, hW, hCT.trans h3⟩) id) fun h3 => Or.inr (hCT.trans h3)
  -- finality rules out nothing that fits what everybody voted for
  have go : ∀ {t}, a ≤ t → (r.outcome P).GoodFrom a t → ∀ v ∈ r.up t 2, ∀ C, (∀ X, (r.outcome P).AllVoteFor t X → OneChain C X) → InTime r v t C →
      Goes (fun v t => (K v t).limits f) r.domain v t C := by
    intro t h1 ht v hv C hC hW
    have hg := ht t h1 le_rfl
    by_cases hh : H < f.height C
    · exact S.goes (fol ht) hg hv hh hC hW
    · exact fit (low h1 ht hC hh) (hroot h1 ht hC v (4 * t + 5) (by omega))
        (S.goes (fol ht) hg hv hT (fun X hX => both h hc hg.toOnTime (aT h1 ht) hX) (S.in_time (fol ht) hg hv hT (aT h1 ht)))
  have fi : ∀ {t}, a ≤ t → (r.outcome P).GoodFrom a t → ∀ v ∈ r.up t 2, ∀ C, (∀ X, (r.outcome P).AllVoteFor t X → OneChain C X) → ∀ t', 4 * t + 2 ≤ t' → t' ≤ 4 * (t + 1) + 2 → C ∈ r.has v t' →
      ((K v t').limits f).Fits C := by
    intro t h1 ht v hv C hC t' h2 h3 hCv
    have hg := ht t h1 le_rfl
    by_cases hh : H < f.height C
    · exact S.fits_all (fol ht) h3 hCv hh hC
    · obtain ⟨x, hx⟩ := hc.someone t hg.toOnTime
      have hW := h.stores v _ _ h2 (hg.blocks x hx v hv (followed_at h (fl h1 ht) (by omega) x hx))
      exact fit (low h1 ht hC hh) (hroot h1 ht hC v t' h3) (S.fits_all (fol ht) h3 (tied.knows.below v _ _ hW T (aT h1 ht x hx)) hT fun X hX => both h hc hg.toOnTime (aT h1 ht) hX)
  have cl : ∀ {t}, a ≤ t → (r.outcome P).GoodFrom a t → ∀ C, (∀ X, (r.outcome P).AllVoteFor t X → OneChain C X) → q.clear (t + 1) C := by
    intro t h1 ht C hC
    rw [q2]
    refine ⟨fun v => hroot h1 ht hC v _ le_rfl, fun v i e hv => ?_⟩
    obtain rfl : i = t := by omega
    exact ⟨fun hCv => fi h1 ht v (h.before i 2 4 (by omega) hv) C hC _ (by omega) (by omega) hCv, fun _ _ hW => go h1 ht v (h.before i 2 4 (by omega) hv) C hC hW⟩
  -- locks are followed, by whoever is awake: a low one is not against `T`
  have lg : ∀ s, (r.outcome P).Settled 1 a s → ∀ v, (∀ i, g ≤ i → i < s → v ∈ r.up i 5 ∨ a < i) → (∀ X ∈ r.mayBind P v s, (r.outcome P).AllVoteFor s X) ∧
      ∀ m, s = m + 1 → v ∈ r.up m 5 → ∀ X, X ∈ r.locks P v s ∨ X ∈ P.vetoes r v m → (r.outcome P).AllVoteFor s X := by
    intro s ⟨hs, h1, _⟩ v aw'
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    have gs : ∀ i, g ≤ i → i ≤ m → r.Good P.toCount i := fun i h6 h7 => gd hs i h6 (by omega)
    have hF := fun i (h6 : g ≤ i) (h7 : i ≤ m) => S.fol i fun i' h8 h9 => gs i' h8 (by omega)
    obtain ⟨moved, held⟩ := S.lock_one (v := v) (t := m) (by omega) hT fT gs hF fun i h6 h7 => (aw' i h6 (by omega)).imp_right later
    -- a lock that is not against `T` is followed
    have on : ∀ {X j}, j < m + 1 → Firm k committee r j X → OneChain T X → (r.outcome P).AllVoteFor (m + 1) X := by
      intro X j h3 h5 one
      by_cases hh : H < f.height X
      · exact fol hs j h3 X hh h5
      · have hXT : X ≤ T := one.resolve_left fun h => by have := tied.grows _ _ h; omega
        exact fun x hx => hXT.trans (aT h1 hs x hx)
    refine ⟨fun X hX => ?_, fun m' e hv X hX => ?_⟩
    · obtain ⟨j, h3, -, h5⟩ := S.written hX
      refine on h3 h5 ?_
      rcases hX with ⟨L, hL, rfl⟩ | ⟨_, _, ⟨L, hL, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨L, hL, rfl⟩, rfl⟩, rfl⟩
      · exact held L hL
      · exact one_down S.tree (held L hL) le_rfl (S.lowers.1 v _ _ L).1
      · exact one_down S.tree (held L hL) le_rfl ((S.lowers.2 v _ _).1.trans (S.lowers.1 v _ _ L).1)
    · obtain rfl : m' = m := by omega
      obtain ⟨j, h3, -, h5⟩ := S.written (v := v) (t := m') (X := X) (hX.elim (fun h => Or.inr (Or.inl ⟨_, h⟩)) fun h => Or.inr (Or.inr h))
      refine on (by omega) h5 ?_
      rcases hX with ⟨L, hL, rfl⟩ | ⟨_, ⟨L, hL, rfl⟩, rfl⟩
      · exact moved L hL hv
      · exact one_down S.tree (moved L hL hv) le_rfl (S.lowers.2 v _ _).1
  have lf : ∀ s, (r.outcome P).Settled 1 a s → ∀ v ∈ r.up s 4, ∀ X ∈ r.mayBind P v s, (r.outcome P).AllVoteFor s X := fun s hs v hv =>
    (lg s hs v fun i h6 h7 => hren.stayed s (fun i h8 h9 => gd hs.1 i h8 h9.le) v hv i h6 h7).1
  -- results and votes are followed
  have res : ∀ s, (r.outcome P).Settled 1 a s → ∀ X, r.Found s X ∨ (r.outcome P).AllVoteFor s X → (r.outcome P).AllVoteFor (s + 1) X := by
    intro s hs X hX v hv
    have hg : r.Good P.toCount s := hs.1 s hs.2.1 le_rfl
    have hvt := h.joined s hv
    obtain ⟨hm, hW⟩ : Majority P.size s (r.view P.ballot v s).resolved (r.view P.ballot v s).all X ∧ InTime r v s X := hX.elim (fun hX => found_view h hc q hg (fl hs.2.1 hs.1) hX hvt)
      fun hX => ⟨maj_next h hc hg.toOnTime (fl hs.2.1 hs.1) hX hvt, vote_there h hc hg.toOnTime hX hvt (followed_at h (fl hs.2.1 hs.1) (by omega))⟩
    have one := S.maj_all hg hvt hm
    exact next_vote h hc q hb hg.toOnTime (fl hs.2.1 hs.1) hv (lf s hs v (h.before s 4 5 (by omega) hvt)) hm (cl hs.2.1 hs.1 X one) (q3 v s X (go hs.2.1 hs.1 v (h.before s 2 5 (by omega) hvt) X one hW))
  -- heads agree
  have ag : ∀ s, (r.outcome P).Settled 1 a s → q.HeadsAgree s := by
    intro s hs
    have hF := fol hs.1
    refine agree_core S.counts S.dom tied.knows S.cross S.chain q (hs.1 s hs.2.1 le_rfl) fun v d hd D hDv hD => ?_
    have hTD := tied.grows _ _ (hD T (aT hs.2.1 hs.1))
    have same := tied.same v (4 * (s + 1) + d)
    refine ⟨same ▸ hDv, hD _ (followed_at h (fl hs.2.1 hs.1) (by omega)), Or.inr ⟨fun d' hd' => ?_, fun J hJ => ?_⟩⟩
    · by_contra hh
      obtain ⟨T', hT', hq⟩ := S.runs.finality.left (justified := justified) (b := d') (h := f.height D + 1) (by omega) (by omega)
      have := tied.grows _ _ (hD T' (S.passed_all hF (by omega) (same ▸ hd') (by omega) hT' hq))
      omega
    · obtain ⟨b, hb, hbJ⟩ := tied.pair v _ _ hJ
      obtain ⟨-, h1, -⟩ := tied.justifies b _ J hbJ
      exact hD J (S.passed_all hF (by omega) hb (by omega) h1 (tied.decided hbJ))
  obtain ⟨safe, live⟩ := safe_live (agree := fun _ => True) h hc q hb res lf (fun s hs => fl hs.2.1 hs.1) (fun s hs => cl hs.2.1 hs.1) fun s hs _ => ag s hs
  refine ⟨⟨safe, fun s p Q h1 h2 _ => live s p Q h1 h2 ((TwoProposers.twoProposalsOk V B).2 _) trivial, ?_⟩, by omega, fun s hs =>
    ⟨fl hs.2.1 hs.1, fi hs.2.1 hs.1, fun C hC v hv => ?_, fun C hC => res s hs C (.inr hC),
      fun p Q hQ C => leader_parent h hc q hb (hs.1 s hs.2.1 le_rfl).toOnTime (lf s hs) (fl hs.2.1 hs.1) (cl hs.2.1 hs.1) hQ,
      fun p Q hQ w hw => (exact_vote h hc q hb (hs.1 s hs.2.1 le_rfl) (ag s hs) (lf s hs) (fl hs.2.1 hs.1) (cl hs.2.1 hs.1) hQ ((TwoProposers.twoProposalsOk V B).2 _) w hw).ge, lg s hs⟩⟩
  swap
  · have hg := (hs.1 s hs.2.1 le_rfl).toOnTime
    exact ⟨in_output h hc q hg hC (cl hs.2.1 hs.1 C fun X hX => both h hc hg hC hX) (both h hc hg hC (followed_at h (fl hs.2.1 hs.1) (by omega))) hv,
      fun X hX => both h hc hg hC (lf s hs v (h.before s 4 6 (by omega) hv) X (Or.inr (Or.inr hX)))⟩
  -- finality stays with what is confirmed
  intro v s C hs hC n hn u t htn b hb' ⟨e, F⟩ hF
  obtain ⟨⟨R, hR, hCR⟩, _⟩ := id hC
  have hv : v ∈ r.up s 5 := h.before s 5 6 (by omega) (hR.elim (awake_of h) fun h => h.2.1)
  have hg : r.Good P.toCount s := hs.1 s hs.2.1 le_rfl
  have mC : Majority P.size s (r.view P.ballot v s).resolved (r.view P.ballot v s).all C := (output_from q hR hCR).elim (fun hC => (found_view h hc q hg (fl hs.2.1 hs.1) hC hv).1)
    fun hC => maj_next h hc hg.toOnTime (fl hs.2.1 hs.1) (fun x hx => hC.trans (followed_at h (fl hs.2.1 hs.1) (by omega) x hx)) hv
  have h4 := (S.runs.finality.finalize b e F hF).2.1
  have h6 := (S.final_on hF h4).2
  rcases Nat.lt_or_ge H e with hh | hh
  swap
  · have hFT := (S.final_on hF (d := T) (by omega)).1
    exact (hc.one s _ _ _ view_sub mC (maj_next h hc hg.toOnTime (fl hs.2.1 hs.1) (aT hs.2.1 hs.1) hv)).elim (fun h => S.tree _ _ _ h hFT) fun h => Or.inr (hFT.trans h)
  rcases S.passed_firm t u b e F hb' (S.runs.finality.decided hF) with rfl | ⟨j, h7, h8⟩
  · exact Or.inr bot_le
  rcases Nat.lt_trichotomy j s with h9 | rfl | h9
  · exact hc.one s _ _ _ view_sub mC (maj_next h hc hg.toOnTime (fl hs.2.1 hs.1) (fol hs.1 j h9 F (h6 ▸ hh) h8) hv)
  · exact hc.one j _ _ _ view_sub mC (found_view h hc q hg (fl hs.2.1 hs.1) h8.found hv).1
  · have h1 := hs.2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hgn : (r.outcome P).GoodFrom a (i + 1) := fun i' h2 h3 => hn i' h2 (by omega)
    obtain ⟨u', R', hR', hF'⟩ := h8.found
    have hu := h.before (i + 1) 5 6 (by omega) (awake_of h hR')
    have hgj := hgn (i + 1) (by omega) le_rfl
    exact hc.one (i + 1) _ _ _ view_sub (maj_next h hc hgj.toOnTime (fl (by omega) hgn) ((safe s v C hs hC).1 i (by omega) ⟨fun i' h2 h3 => hgn i' h2 (by omega), by omega, by omega⟩) hu)
      (found_view h hc q hgj (fl (by omega) hgn) ⟨u', R', hR', hF'⟩ hu).1

theorem backedRecovers {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : BackedRecovers V B k c :=
  fun committee rank r f justified K enough g H a h1 h2 h3 h4 => (recovers_after committee rank r f justified K enough g H a h1 h2 h3 h4).1

theorem recovers {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : Recovers V B k c :=
  fun committee rank r f justified K _ g H a h1 h2 h3 h4 =>
    backedRecovers committee rank r f justified K _ g H a h1.toBacked h2 (h1.finality.binds h3) h4

end Consensus.Layers.Today
end
