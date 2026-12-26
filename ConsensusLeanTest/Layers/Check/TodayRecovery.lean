module
public import ConsensusLeanTest.Layers.Check.Fast
public import ConsensusLeanTest.Layers.Check.Framed
public import ConsensusLeanTest.Layers.Check.GiveUp
public import ConsensusLeanTest.Layers.Combined.TodayLocksGlue
public import ConsensusLeanTest.Layers.Combined.TodayRecovery

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Preorder.Finite

public section

/-! # A proof that today's Goldilocks on paper recovers

Not part of the design and not measured.

A block is *firm* after a slot if a lock on it could be written there. The core is `fol`: after a
disturbance, all votes extend every firm block above height `H`. Two slow locks meet in a good slot,
a lock with half support makes a node give up all locks against it, and finality cannot rule the
block out, because the votes above height `H` are for firm blocks too. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Today

open Chain Finality Framed Relation

/-! ## Limits at any time -/

/-- What a node knows a vote for fits its limits, and is on one chain with every root. -/
def Clear {V B : Type} [PartialOrder B] (Φ : V → Nat → Limits B) (b : Ballot V B) (r : Run V B) (s : Nat) (C : B) : Prop :=
  (∀ v, OneChain C (Φ v s).root) ∧ ∀ v i, s = i + 1 → v ∈ r.awake i → (∃ x X, (x, X) ∈ r.knownVotes b v i ∧ C ≤ X) → (Φ v s).Fits C

/-- Counting inside limits has a reading in which only these blocks are clear, whatever happened before. -/
theorem clearReads {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {rank : B → Nat} {Φ : V → Nat → Limits B}
    {Λ : Locks V B} {b : Ballot V B} {r : Run V B} (hc : Counts size) (hf : ∀ v s, (Φ v s).cross.Finite)
    (h : r.Follows ((byWalkIn size rank Φ).with Λ b)) (law : Lawful Φ ((byWalkIn size rank Φ).with Λ b) r) :
    ∃ q : r.Reading ((byWalkIn size rank Φ).with Λ b), q.floor = (fun v s => (Φ v s).root) ∧ q.clear = Clear Φ b r := by
  have ht := h.tree
  refine ⟨⟨fun v s => (Φ v s).root, Clear Φ b r, law.root, fun s C hC => ⟨fun v => ?_, ?_⟩, fun v s R C hR hC => ?_, fun s v hv C hC held => ?_,
    fun v s L S H ⟨X, hX, hw, _⟩ Y hY => (hX.2 (Or.inr hY)).trans (walk_le hw), fun s v hv L H ⟨X, hX, hw, he⟩ C hC hCL held => ?_⟩, rfl, rfl⟩
  · rcases law.root v s with h0 | ⟨u, t, h1, X, hX, h2⟩
    · exact h0 ▸ Or.inr bot_le
    · exact (hC u t h1 X hX).elim (fun h => ht _ _ _ h h2) fun h => Or.inr (h2.trans h)
  · rintro v i rfl - hv
    exact law.stays v i (i + 1) C (Nat.lt_succ_self i) (Or.inl hv) hC
  · by_cases hv : v ∈ r.awake s
    · rcases (h.results s v hv C).2 ⟨R, hR, hC⟩ with h1 | ⟨D, h1, -, h2⟩
      · exact Or.inr h1
      · exact Or.inl (majority_mono hc h1 h2)
    · exact absurd ((h.asleep s v hv).symm.trans hR).symm (Option.some_ne_none R)
  · exact (h.results s v hv C).1 ((held.1 v).imp id fun h => ⟨C, le_rfl, h, hC⟩)
  · obtain ⟨x, Y, hY, hCY⟩ := voter hc hC
    have hRX : (Φ v (s + 1)).root ≤ X := hX.2 (Or.inl rfl)
    have one : OneChain C X := hX.1.elim (fun h => h ▸ held.1 v) (hCL X)
    refine one.elim (·.trans (walk_le hw)) fun hle => ?_
    rcases held.2 v s rfl hv ⟨x, Y, Or.inr hY, hCY⟩ with hin | hin
    · exact walk_le (walkPasses V B size rank _ _ s _ X C H hc ht (hf v _) hle hC
        (fun D h1 h2 => cross_between hin (hRX.trans h1.le) h2) hw he).2
    · exact (hin.trans hRX).trans (walk_le hw)

/-- Heads agree if a node may stop at every block that it knows a vote for and that extends all that everybody voted for. -/
theorem agree_core {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {rank : B → Nat} {Φ : V → Nat → Limits B}
    {Λ : Locks V B} {b : Ballot V B} {r : Run V B} (hc : Counts size) (fin : ∀ v s x X, (x, X) ∈ r.seen v s 5 → ({Y | Y ≤ X} : Set B).Finite)
    (hf : ∀ v s, (Φ v s).cross.Finite) (h : r.Follows ((byWalkIn size rank Φ).with Λ b)) (q : r.Reading ((byWalkIn size rank Φ).with Λ b))
    (hqf : q.floor = fun v s => (Φ v s).root) (s : Nat) (hs : r.Good size s)
    (free : ∀ v D, (∀ X, (r.outcome ((byWalkIn size rank Φ).with Λ b)).AllVoteFor s X → X ≤ D) →
      (∃ x X, (x, X) ∈ r.knownVotes b v s ∧ D ≤ X) → D ∈ (Φ v (s + 1)).stop) : q.HeadsAgree s := by
  intro v hv w hw S al hall Has h0 h0' hclear L L' hL hL' H ⟨X, hX, h1, h2⟩ H' ⟨X', hX', h1', h2'⟩
  have ht := h.tree
  have hS : S ⊆ r.seen v s 5 := h.keeps s v hv 4 5 (by omega)
  change ReflTransGen (byScore _ _ _ _ _ _).Step X' H' at h1'
  change (byScore _ _ _ _ _ _).children H' = ∅ at h2'
  rw [← al.byScore] at h1' h2'
  rw [hqf] at h0 h0'
  -- what all voters vote for has a majority
  have maj : ∀ {C}, (r.outcome ((byWalkIn size rank Φ).with Λ b)).AllVoteFor s C → Has C := by
    intro C hC
    have a1 := hc.mono s (r.voters s) (support S S C) fun x hx => ⟨⟨_, hall x hx, hC x hx⟩, fun Y Z hY hZ =>
      ((h.genuine v s 5 x Y (hS hY)).2 hx).trans ((h.genuine v s 5 x Z (hS hZ)).2 hx).symm⟩
    have a2 := hc.mono s (heard S) (r.voters s ∪ r.others s) fun x ⟨Y, hY⟩ => (h.genuine v s 5 x Y (hS hY)).1
    have a3 := hc.union s (r.voters s) (r.others s)
    have a4 := hs.majority
    change size s (heard S) < 2 * size s (support S S C)
    omega
  -- the highest block with a majority
  have finMaj : {C | Has C}.Finite := by
    refine (Set.finite_iUnion (f := fun x : V => {C | x ∈ support S S C}) fun x => ?_).subset fun C hC => ?_
    · by_cases hx : ∃ Y, (x, Y) ∈ S
      · obtain ⟨Y, hY⟩ := hx
        exact (fin v s x Y (hS hY)).subset fun C ⟨⟨Z, hZ, hCZ⟩, hone⟩ => hone Z Y hZ hY ▸ hCZ
      · exact Set.finite_empty.subset fun C ⟨⟨Y, hY, _⟩, _⟩ => hx ⟨Y, hY⟩
    · obtain ⟨x, hx⟩ : (support S S C).Nonempty := by
        by_contra hn
        have hC : Majority size s S S C := hC
        rw [Majority, Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at hC; omega
      exact Set.mem_iUnion.2 ⟨x, hx⟩
  obtain ⟨M, hM, top⟩ := greatest finMaj ⟨_, h0⟩ fun C hC D hD => share hc ht hC hD
  obtain ⟨x, Y, hY, hMY, hx⟩ := supporter hc hM
  have hXM : X ≤ M := top (hX.1.elim (fun h => h ▸ h0) (hL X))
  have hXM' : X' ≤ M := top (hX'.1.elim (fun h => h ▸ h0') (hL' X'))
  -- from `M` on, each block with a vote is a place to stop
  have stop : ∀ {D}, M ≤ D → (∃ x Y, (x, Y) ∈ S ∧ D ≤ Y ∧ x ∉ votedTwice S) → D ∈ (Φ v (s + 1)).stop ∧ D ∈ (Φ w (s + 1)).stop := fun hD ⟨x, Y, hY, hDY, hx⟩ =>
    ⟨free v _ (fun Z hZ => (top (maj hZ)).trans hD) ⟨x, Y, Or.inl (hS hY), hDY⟩,
      free w _ (fun Z hZ => (top (maj hZ)).trans hD) ⟨x, Y, Or.inr ((al.2 x hx Y).1 hY), hDY⟩⟩
  have hR : (Φ v (s + 1)).root ≤ X := hX.2 (Or.inl rfl)
  have hR' : (Φ w (s + 1)).root ≤ X' := hX'.2 (Or.inl rfl)
  have hMs := stop le_rfl ⟨x, Y, hY, hMY, hx⟩
  refine walksMeet V B size rank _ _ _ _ s S X X' M H H' hc ht (hf v _) (hf w _) hXM hXM' hM
    (fun D h3 h4 => ⟨hR.trans h3.le, M, hMs.1, h4⟩) (fun D h3 h4 => ⟨hR'.trans h3.le, M, hMs.2, h4⟩) hMs.1 hMs.2 (fun D h3 hD => ?_) h1 h2 h1' h2'
  obtain ⟨x, ⟨Y, hY, hDY⟩, ho⟩ : (support S S D).Nonempty := by
    by_contra hn
    have a5 := score_eq (s := s) (votes := S) hc D
    rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at a5
    have a6 := score_eq (s := s) (votes := S) hc M
    have a7 := hc.mono s (votedTwice S ∪ support S S M) (heard S) (by rintro x (⟨X, _, hX, _⟩ | ⟨⟨X, hX, _⟩, _⟩) <;> exact ⟨X, hX⟩)
    have hD : size s (heard S) < 2 * score size s S D := hD
    have hM : size s (heard S) < 2 * size s (support S S M) := hM
    change score size s S M ≤ _ at a7
    omega
  have hDs := stop h3.le ⟨x, Y, hY, hDY, once_iff.2 ho⟩
  have c1 : D ∈ (Φ v (s + 1)).cross := ⟨(hR.trans hXM).trans h3.le, D, hDs.1, le_rfl⟩
  have c2 : D ∈ (Φ w (s + 1)).cross := ⟨(hR'.trans hXM').trans h3.le, D, hDs.2, le_rfl⟩
  exact ⟨⟨fun _ => c2, fun _ => c1⟩, fun _ => hDs.1, fun _ => hDs.2⟩


/-! ## Firm blocks -/

section Core
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat} {committee : Nat → Set V} {rank : B → Nat}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V}

/-- A lock on `X` could be written after slot `j`, and if it is a slow one, it rests on slots from `g` on only. -/
def Base (k : Nat) (committee : Nat → Set V) (r : Run V B) (g j : Nat) (X : B) : Prop := ∃ u R, r.result u j = some R ∧ X ≤ R ∧
  ((committee j).ncard ≤ 2 * (support (r.seen u j 2) (r.seen u j 6) X).ncard ∨ g + k ≤ j + 1 ∧ ∀ i ≤ j, j < i + k → r.Found i X)
def Firm (k : Nat) (committee : Nat → Set V) (r : Run V B) (g j : Nat) (X : B) : Prop := g ≤ j ∧ Base k committee r g j X

theorem Base.found {g j : Nat} {X : B} (h : Base k committee r g j X) : r.Found j X := let ⟨u, R, h1, h2, _⟩ := h; ⟨u, R, h1, h2⟩
theorem Base.down {g j : Nat} {X Y : B} (hXY : X ≤ Y) (h : Base k committee r g j Y) : Base k committee r g j X := by
  obtain ⟨u, R, h1, h2, h3⟩ := h
  refine ⟨u, R, h1, hXY.trans h2, h3.imp (fun h => h.trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_ (Set.toFinite _))))
    fun h => ⟨h.1, fun i a b => let ⟨u, R, h4, h5⟩ := h.2 i a b; ⟨u, R, h4, hXY.trans h5⟩⟩⟩
  exact fun x ⟨⟨Z, hZ, hz⟩, ho⟩ => ⟨⟨Z, hZ, hXY.trans hz⟩, ho⟩
theorem Base.lift {j : Nat} {X : B} (h : Base k committee r 0 j X) (hg : g = 0 ∨ g + k ≤ j + 1) : Base k committee r g j X :=
  let ⟨u, R, h1, h2, h3⟩ := h; ⟨u, R, h1, h2, h3.imp id fun h => ⟨by have := h.1; omega, h.2⟩⟩

/-- What is given. -/
structure Setting (k c g H : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) : Prop where
  runs : Runs k c committee rank r f justified K honest
  members : ∀ s, r.voters s ∪ r.others s ⊆ committee s
  few : 3 * {v | f.Offends v}.ncard < Nat.card V
  stayed : ∀ s, (∀ i, g ≤ i → i < s → r.Good (fun _ A => A.ncard) i) → ∀ v ∈ r.voters s, ∀ i, g ≤ i → i < s → v ∈ r.awake i
  fresh : ∀ v s, ∀ b ∈ (K v s).chains, ∀ h T, H < h → ∀ u ∈ honest, (u, h, T) ∈ f.leaving b →
    ∃ t, g + 2 * k ≤ t + 2 ∧ t < s ∧ ((∃ X ∈ (goldilocks k c committee rank fun v s => (K v s).limits f).holds r u t, T ≤ X) ∨ T ≤ (K u t).root)

namespace Setting
variable (S : Setting k c g H committee rank r f justified K honest)
include S
set_option quotPrecheck false
local notation "Φ" => (fun (v : V) (s : Nat) => (K v s).limits f)
local notation "P" => goldilocks k c committee rank (fun (v : V) (s : Nat) => (K v s).limits f)
local notation "size" => (fun (_ : Nat) (A : Set V) => A.ncard)
local notation "All" => (Outcome.AllVoteFor (Run.outcome r P))
/-- All votes of slot `s` extend the firm blocks above height `H` of earlier slots. -/
local notation "Fol" => (fun s : Nat => ∀ j < s, ∀ X, H < f.height X → Firm k committee r g j X → All s X)
local notation "Maj" => (fun (t : Nat) (w : V) (X : B) => Majority size t (r.view oneProposal w t) (r.view oneProposal w t) X)

theorem counts : Counts size := Paper.numbersCount V
theorem chain : r.Follows P := S.runs.chain
theorem tree : Tree B := S.runs.finality.tree
theorem counted : r.Counted P := countingWorks V B P r S.counts S.chain
theorem law : Lawful Φ P r := fromFinality V B f justified K P r honest S.runs.finality S.runs.tied S.runs.enough
theorem cross : ∀ v s, (Φ v s).cross.Finite := fun v s => (S.runs.tied.knows.finite v s).subset
  fun _ ⟨_, _, hW, hC⟩ => S.runs.tied.knows.below v s _ hW.1 _ hC
theorem lowers : ((locks size committee k c).within Φ).Lowers := (limitsMove V B size rank (locks size committee k c) Φ oneProposal r S.counts).lowers
  (GiveUp.givingUpLowers V B _ _ _)

/-- Every lock that may bind was written not long ago. -/
theorem written {v t X} (hX : X ∈ r.mayBind P v t) : ∃ j < t, t < j + k ∧ Base k committee r 0 j X := by
  obtain ⟨L, rfl, h0, j, h1, H', M, h2, h3, h4⟩ : ∃ L : Lock B, L.block = X ∧ t < L.last ∧ ∃ j < t, ∃ H', ∃ M ∈
      (locks size committee k c).writes j (fun i _ => r.notes v i) H', L.block ≤ M.block ∧ L.last = M.last :=
    hX.elim (fun ⟨L, hL, h⟩ => ⟨L, h, held_from S.lowers t L hL⟩) fun ⟨_, L, hL, h⟩ => ⟨L, h, moved_from S.lowers L hL⟩
  rcases h2 with ⟨-, h5, h6⟩ | ⟨-, -, h6, h7⟩
  · obtain ⟨R, hR, hM⟩ := h5.2 j le_rfl (by omega)
    exact ⟨j, h1, by omega, Base.down h3 ⟨v, R, hR, hM, Or.inr ⟨by have := h5.1; omega, fun i a b => let ⟨R, hR, hM⟩ := h5.2 i a b; ⟨v, R, hR, hM⟩⟩⟩⟩
  · obtain ⟨⟨R, hR, hM⟩, h8⟩ := h7.1.1
    have := FastLocks.addsUpWithin B k c j H'
    exact ⟨j, h1, by omega, Base.down h3 ⟨v, R, hR, hM, Or.inl h8⟩⟩

/-- A finalized block is on every chain that has left its height. -/
theorem final_on {b h F d} (hb : f.final b = some (h, F)) (hd : h < f.height d) : F ≤ d ∧ f.height F = h := by
  have hf := S.runs.finality
  obtain ⟨h3, h4, h5, -, h6⟩ := hf.finalize b h F hb
  obtain ⟨T, hT, hhT, hq⟩ := hf.leave d h h3 hd
  suffices e : F = T from e ▸ ⟨hT, hhT⟩
  by_contra hne
  have h7 := Set.ncard_union_add_ncard_inter {x | (x, h, F) ∈ f.finalizing b} {x | (x, h, T) ∈ f.leaving d}
  have h8 := Set.ncard_le_ncard (s := {x | (x, h, F) ∈ f.finalizing b} ∩ {x | (x, h, T) ∈ f.leaving d}) (t := {v | f.Offends v})
    (fun x hx => ⟨b, d, h, _, T, hne, hx.1, hx.2⟩) (Set.toFinite _)
  have h9 := Set.ncard_le_ncard (Set.subset_univ ({x | (x, h, F) ∈ f.finalizing b} ∪ {x | (x, h, T) ∈ f.leaving d})) (Set.toFinite _)
  rw [Set.ncard_univ] at h9
  have := S.few
  unfold Record.Passed twoThirds at h6 hq
  omega

/-- **Above height `H` a height is left only with firm blocks.** -/
theorem passed_firm : ∀ s w b h T, b ∈ (K w s).chains → H < h → f.height T = h → Record.Passed (twoThirds V B) (f.leaving b) (h, T) →
    T = ⊥ ∨ ∃ j, j + 2 ≤ s ∧ Firm k committee r g j T := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro w b h T hb hh hT hq
  obtain ⟨u, hu, hv⟩ := honest_in hq S.runs.enough
  obtain ⟨t, h1, h2, ⟨X, hX, h3⟩ | h3⟩ := S.fresh w s b hb h T hh u hu hv
  · obtain ⟨j, h4, h5, h6⟩ := S.written (Or.inl hX)
    exact Or.inr ⟨j, by omega, by omega, (h6.lift (Or.inr (by omega))).down h3⟩
  · rcases S.runs.tied.root u t with h0 | ⟨b', hb', e, he⟩
    · exact Or.inl (le_bot_iff.1 (h0 ▸ h3))
    obtain ⟨-, h4, -, h5, -⟩ := S.runs.finality.finalize b' e _ he
    have h6 := (S.final_on he h4).2
    have h7 := S.runs.tied.grows _ _ h3
    rcases ih t h2 u b' e _ hb' (by omega) h6 h5 with h0 | ⟨j, h8, h9, h10⟩
    · exact Or.inl (le_bot_iff.1 (h0 ▸ h3))
    · exact Or.inr ⟨j, by omega, h9, h10.down h3⟩

/-- In the same words for what all voted for. -/
theorem passed_all {t w s b h T} (hF : Fol t) (hs : s ≤ t + 1) (hb : b ∈ (K w s).chains) (hh : H < h) (hT : f.height T = h)
    (hq : Record.Passed (twoThirds V B) (f.leaving b) (h, T)) : All t T := by
  rcases S.passed_firm s w b h T hb hh hT hq with rfl | ⟨j, h1, h2⟩
  · exact fun _ _ => bot_le
  · exact hF j (by omega) T (hT ▸ hh) h2

/-- A root is followed, or it is so low that every chain above height `H` has it. -/
theorem root_cases {t w s} (hF : Fol t) (hs : s ≤ t + 1) :
    All t (K w s).root ∨ f.height (K w s).root ≤ H ∧ ∀ C, H < f.height C → (K w s).root ≤ C := by
  rcases S.runs.tied.root w s with h0 | ⟨b, hb, e, he⟩
  · exact Or.inl (h0 ▸ fun _ _ => bot_le)
  obtain ⟨-, h4, -, h5, -⟩ := S.runs.finality.finalize b e _ he
  have h6 := (S.final_on he h4).2
  rcases Nat.lt_or_ge H e with h | h
  · exact Or.inl (S.passed_all hF hs hb h h6 h5)
  · exact Or.inr ⟨h6 ▸ h, fun C hC => (S.final_on he (by omega)).1⟩

theorem root_one {t w C} (hF : Fol t) (hC : H < f.height C) (h1 : ∀ X, All t X → OneChain C X) : OneChain C (K w (t + 1)).root :=
  (S.root_cases hF le_rfl).elim (h1 _) fun h => Or.inr (h.2 C hC)

/-- **Finality does not rule out** a block above height `H` that is on one chain with all that everybody voted for. -/
theorem fits {t v C} (hF : Fol t) (hk : C ∈ (K v (t + 1)).chains) (hC : H < f.height C) (h1 : ∀ X, All t X → OneChain C X) :
    ((K v (t + 1)).limits f).Fits C := by
  have h := S.runs.tied
  have hf := S.runs.finality
  rcases S.root_one (w := v) hF hC h1 with hr | hr
  · exact Or.inr hr
  refine Or.inl ⟨hr, ?_⟩
  obtain ⟨d, hd, hmax⟩ := Set.exists_max_image _ f.height (h.knows.finite v (t + 1)) ⟨_, hk⟩
  by_cases hh : f.height d ≤ f.height C + 1
  · have all : ∀ c' ∈ (K v (t + 1)).chains, f.height c' ≤ f.height C + 1 := fun c' hc' => (hmax c' hc').trans hh
    by_cases hJ : ∀ J, (K v (t + 1)).justified = some (f.height C, J) → J ≤ C
    · exact ⟨C, ⟨hk, hr, Or.inr ⟨all, hJ⟩⟩, le_rfl⟩
    · push Not at hJ
      obtain ⟨J, hJ, hn⟩ := hJ
      obtain ⟨b, hb, hbJ⟩ := h.pair v _ _ hJ
      obtain ⟨hJb, hhJ, hq⟩ := h.justifies b _ J hbJ
      have hCJ := (h1 J (S.passed_all hF le_rfl hb hC hhJ hq)).resolve_right hn
      refine ⟨J, ⟨h.knows.below v _ b hb J hJb, hr.trans hCJ, Or.inr ⟨fun c' hc' => hhJ ▸ all c' hc', fun J' hJ' => ?_⟩⟩, hCJ⟩
      rw [hhJ, hJ] at hJ'
      exact (Prod.mk.inj (Option.some.inj hJ')).2.ge
  · obtain ⟨T, hT, hhT, hq⟩ := hf.leave d (f.height C + 1) (by omega) (by omega)
    have hCc : C ≤ d := (h1 T (S.passed_all hF le_rfl hd (by omega) hhT hq)).elim (·.trans hT) fun h3 => by
      have := h.grows _ _ h3
      omega
    exact ⟨d, ⟨hd, hr.trans hCc, Or.inl hmax⟩, hCc⟩

theorem clear {t C} (hF : Fol t) (hC : H < f.height C) (h1 : ∀ X, All t X → OneChain C X) : Clear Φ oneProposal r (t + 1) C := by
  refine ⟨fun v => S.root_one hF hC h1, fun v i e _ ⟨x, X, hX, hCX⟩ => ?_⟩
  obtain rfl : i = t := by omega
  exact S.fits hF (S.runs.tied.knows.below v _ X (S.runs.tied.knows.voted v i x X hX) C hCX) hC h1

/-! ## Results -/

theorem found_cases {i y X} (hs : r.Good size i) {R} (hR : r.result y i = some R) (hX : X ≤ R) :
    (∀ w ∈ r.awake i, Maj i w X) ∨ X ≤ (K y (i + 1)).root := by
  have hy := awake_of S.chain hR
  rcases (S.chain.results i y hy X).2 ⟨R, hR, hX⟩ with h1 | ⟨D, h1, -, h2⟩
  · exact Or.inr h1
  · exact Or.inl fun w hw => S.counted.passed i X hs y hy (majority_mono S.counts h1 h2) w hw

theorem all_maj {i w X} (hs : r.Good size i) (hX : All i X) (hw : w ∈ r.awake i) : Maj i w X := maj_next S.chain S.counted hs.toOnTime hX hw

theorem maj_one {i w X Y} (hX : Maj i w X) (hY : Maj i w Y) : OneChain X Y := S.counted.one i _ X Y hX hY

theorem found_maj {i X w} (hF : Fol i) (hs : r.Good size i) (hX : H < f.height X) (h : r.Found i X) (hw : w ∈ r.awake i) : Maj i w X := by
  obtain ⟨y, R, hR, hXR⟩ := h
  rcases S.found_cases hs hR hXR with h | h
  · exact h w hw
  · rcases S.root_cases (w := y) hF le_rfl with h1 | ⟨h1, -⟩
    · exact S.all_maj hs (fun x hx => h.trans (h1 x hx)) hw
    · have := S.runs.tied.grows _ _ h
      omega

theorem found_one {i X Y} (hF : Fol i) (hs : r.Good size i) (hX : H < f.height X) (hm : ∀ w ∈ r.awake i, Maj i w X) (h : r.Found i Y) : OneChain X Y := by
  obtain ⟨y, R, hR, hYR⟩ := h
  have hy := awake_of S.chain hR
  rcases S.found_cases hs hR hYR with h | h
  · exact S.maj_one (hm y hy) (h y hy)
  · exact one_down S.tree (S.root_one (w := y) hF hX fun Z hZ => S.maj_one (hm y hy) (S.all_maj hs hZ hy)) le_rfl h

/-! ## Locks against a block with half support are given up -/

theorem give_one {j u w X L} (hs : r.Good size j) (hu : u ∈ r.awake j) (hw : w ∈ r.awake j)
    (hh : (committee j).ncard ≤ 2 * (support (r.seen u j 2) (r.seen u j 6) X).ncard) :
    OneChain X (givingUp size committee j (r.used oneProposal w j) L).block := by
  change OneChain X (highestUpTo _ L.block)
  unfold highestUpTo
  split
  swap; · exact Or.inr bot_le
  rename_i hex
  obtain ⟨-, hz⟩ := hex.choose_spec.1
  set Z := hex.choose
  by_contra hn
  have hsub : support (r.seen u j 2) (r.seen u j 6) X ⊆ opponents (r.used oneProposal w j) Z ∩ committee j := by
    rintro x ⟨⟨Y, hY, hXY⟩, -⟩
    refine ⟨?_, S.members j (S.chain.genuine u j 2 x Y hY).1⟩
    have inn : ∀ {x}, x ∈ r.seen w j 3 → x ∈ r.used oneProposal w j := fun h => ⟨Or.inl h, hw⟩
    rcases hs.relay u hu w hw 2 le_rfl (by omega) x Y hY with h | ⟨Y1, Y2, h1, h2, h3⟩
    · refine Or.inl ⟨Y, inn h, fun h => hn ?_⟩
      exact h.elim (fun h => Or.inl (hXY.trans h)) fun h => S.tree _ _ _ hXY h
    · exact Or.inr ⟨Y1, Y2, inn h1, inn h2, h3⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hz : 2 * (opponents (r.used oneProposal w j) Z ∩ committee j).ncard < (committee j).ncard := hz
  omega

theorem sound : (locks (B := B) size committee k c).writes.Sound k :=
  (locks_laws (V := V) (B := B) chainWorks FastLocks.fastWorks FastLocks.addsUpWithin Paper.slowLocks_ok Paper.slowFair GiveUp.givingUpLowers
    GiveUp.givingUpKeeps size committee k c S.counts).1

/-- **No lock is against a firm block above height `H`** once a node has voted after it. -/
theorem lock_one {t v j X} (hjt : j ≤ t) (hX : H < f.height X) (hf : Firm k committee r g j X) (hs : ∀ i, g ≤ i → i ≤ t → r.Good size i)
    (hF : ∀ i, g ≤ i → i ≤ t → Fol i) (aw : ∀ i, g ≤ i → i ≤ t → v ∈ r.awake i) :
    ∀ L ∈ ((locks size committee k c).within Φ).moved v t (r.used oneProposal v t)
      (((locks size committee k c).within Φ).held v (r.notes v) (r.used oneProposal v) t), OneChain X L.block := by
  have maj : ∀ i, j ≤ i → i ≤ t → ∀ w ∈ r.awake i, Maj i w X := by
    intro i h1 h2 w hw
    have hg := hf.1
    rcases h1.eq_or_lt with rfl | h
    · exact S.found_maj (hF j hg h2) (hs j hg h2) hX hf.2.found hw
    · exact S.all_maj (hs i (by omega) h2) (hF i (by omega) h2 j h X hX hf) hw
  obtain ⟨hg, u, R, hR, hXR, hh | ⟨h0, hr⟩⟩ := hf
  · -- half of the committee supports it: at its next vote the node gives up what is against it
    suffices key : ∀ m, j ≤ m → m ≤ t → ∀ L ∈ ((locks size committee k c).within Φ).moved v m (r.used oneProposal v m)
        (((locks size committee k c).within Φ).held v (r.notes v) (r.used oneProposal v) m), OneChain X L.block from key t hjt le_rfl
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rintro - _ ⟨M, -, rfl⟩
      rcases highestUpTo_stays (stays := fun C => C ∈ (Φ v (j + 1)).cross ∧ C ≤ ((locks size committee k c).moves v j (r.used oneProposal v j) M).block ∨
        C ≤ (Φ v (j + 1)).root) (Or.inr bot_le) M.block with ⟨-, h⟩ | h
      · exact one_down S.tree (S.give_one (hs j hg hjt) (awake_of S.chain hR) (aw j hg hjt) hh) le_rfl h
      · exact one_down S.tree (S.root_one (w := v) (hF j hg hjt) hX fun Z hZ => S.maj_one (maj j le_rfl hjt v (aw j hg hjt))
          (S.all_maj (hs j hg hjt) hZ (aw j hg hjt))) le_rfl h
    | succ m hm ih =>
      rintro hmt _ ⟨M, ⟨hM, hl⟩, rfl⟩
      refine one_down S.tree (?_ : OneChain X M.block) le_rfl (S.lowers v (m + 1) _ M).1
      rcases hM with hM | hM
      · exact ih (by omega) M hM
      · obtain ⟨R', hR', hM'⟩ := S.sound.rests _ _ _ M hM hl
        exact S.found_one (hF m (by omega) (by omega)) (hs m (by omega) (by omega)) hX (maj m hm (by omega)) ⟨v, R', hR', hM'⟩
  · -- it rests on `k` slots, and meets the other lock in one of them
    intro L hL
    obtain ⟨i, h1, h2, h3⟩ := S.written (Or.inr ⟨_, L, hL, rfl⟩)
    have h4 := hF i (by omega) (by omega)
    have h5 := hs i (by omega) (by omega)
    rcases Nat.lt_or_ge j i with h | h
    · exact S.found_one h4 h5 hX (maj i h.le (by omega)) h3.found
    · exact S.found_one h4 h5 hX (fun w hw => S.found_maj h4 h5 hX (hr i h (by omega)) hw) h3.found

/-- **All votes extend every firm block above height `H`**, as long as the slots stay good. -/
theorem fol : ∀ s, (∀ i, g ≤ i → i < s → r.Good size i) → Fol s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs j hj X hX hf v hv
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hg := hf.1
  have hF : ∀ i, g ≤ i → i ≤ t → Fol i := fun i h1 h2 => ih i (by omega) fun i' h3 h4 => hs i' h3 (by omega)
  have hs' : ∀ i, g ≤ i → i ≤ t → r.Good size i := fun i h1 h2 => hs i h1 (by omega)
  have aw : ∀ i, g ≤ i → i ≤ t → v ∈ r.awake i := fun i h1 h2 => S.stayed (t + 1) hs v hv i h1 (by omega)
  have hvt := aw t (by omega) le_rfl
  have hm : Maj t v X := by
    rcases Nat.lt_or_ge j t with h | h
    · exact S.all_maj (hs' t (by omega) le_rfl) (hF t (by omega) le_rfl j h X hX hf) hvt
    · obtain rfl : j = t := by omega
      exact S.found_maj (hF j hg le_rfl) (hs' j hg le_rfl) hX hf.2.found hvt
  obtain ⟨q, -, q2⟩ := clearReads S.counts S.cross S.chain S.law
  refine vote_majority S.chain q (Paper.oneProposalOk V B).1 hv hm (fun Y ⟨L, hL, e⟩ => e ▸ S.lock_one (by omega) hX hf hs' hF aw L hL) ?_
  rw [q2]
  exact S.clear (hF t (by omega) le_rfl) hX fun Z hZ => S.maj_one hm (S.all_maj (hs' t (by omega) le_rfl) hZ hvt)

/-- **After the renewal**: a block above height `H` that everybody votes for from slot `a` on. -/
theorem bottom {a : Nat} (hl : g + 2 * k ≤ a + 2) (hp : ∃ v, ∃ X ∈ (P).holds r v a, H < f.height X) :
    g ≤ a ∧ ∃ T, H < f.height T ∧ ∀ t ≥ a, (∀ i, g ≤ i → i < t → r.Good size i) → All t T := by
  obtain ⟨v, X, hX, hh⟩ := hp
  obtain ⟨j, h1, h2, h3⟩ := S.written (Or.inl hX)
  exact ⟨by omega, X, hh, fun t ht hs => S.fol t hs j (by omega) X hh ⟨by omega, h3.lift (Or.inr (by omega))⟩⟩

end Setting
end Core

theorem recovers {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : Recovers V B k c := by
  intro committee rank r f justified K honest g H a P hruns hmem hfew hren
  have S : Setting k c g H committee rank r f justified K honest := ⟨hruns, hmem, hfew, hren.stayed, hren.fresh⟩
  have tied := S.runs.tied
  have h : r.Follows P := S.chain
  have hc : r.Counted P := S.counted
  obtain ⟨hga, T, hT, allT⟩ := S.bottom hren.later hren.raised
  obtain ⟨q, q1, q2⟩ := clearReads S.counts S.cross S.chain S.law
  have hb := (Paper.oneProposalOk V B).1
  -- good slots since the end of the disturbance
  have gd : ∀ {n}, (r.outcome P).GoodFrom a n → ∀ i, g ≤ i → i ≤ n → r.Good P.size i := fun hn i h1 h2 =>
    (Nat.le_total i a).elim (fun h => hren.good i h1 h) fun h => hn i h h2
  have fol : ∀ {t}, (r.outcome P).GoodFrom a t → ∀ j < t, ∀ X, H < f.height X → Firm k committee r g j X → (r.outcome P).AllVoteFor t X :=
    fun ht => S.fol _ fun i h1 h2 => gd ht i h1 h2.le
  have aT : ∀ {t}, a ≤ t → (r.outcome P).GoodFrom a t → (r.outcome P).AllVoteFor t T := fun h1 ht => allT _ h1 fun i h2 h3 => gd ht i h2 h3.le
  -- roots are followed
  have fl : ∀ {t}, a ≤ t → (r.outcome P).GoodFrom a t → ∀ w, (r.outcome P).AllVoteFor t (q.floor w (t + 1)) := by
    intro t h1 ht w
    rw [q1]
    exact (S.root_cases (w := w) (fol ht) le_rfl).elim id fun h x hx => (h.2 T hT).trans (aT h1 ht x hx)
  -- finality rules out nothing that fits what everybody voted for
  have cl : ∀ {t}, a ≤ t → (r.outcome P).GoodFrom a t → ∀ C, (∀ X, (r.outcome P).AllVoteFor t X → OneChain C X) → q.clear (t + 1) C := by
    intro t h1 ht C hC
    rw [q2]
    by_cases hh : H < f.height C
    · exact S.clear (fol ht) hh hC
    have hCT : C ≤ T := (hC T (aT h1 ht)).resolve_right fun h => by have := tied.grows _ _ h; omega
    have hroot : ∀ w, OneChain C (K w (t + 1)).root := fun w => hC _ (by have := fl h1 ht w; rwa [q1] at this)
    refine ⟨hroot, fun v i e hv _ => ?_⟩
    obtain rfl : i = t := by omega
    have hg := ht i h1 le_rfl
    obtain ⟨x, hx⟩ := hc.someone i hg.toOnTime
    have hk : T ∈ (K v (i + 1)).chains := tied.knows.below v _ _ (tied.knows.voted v i x _ (Or.inl (h.keeps i v hv 2 5 (by omega) (hg.arrive x hx v hv)))) T
      (aT h1 ht x hx)
    rcases hroot v with h2 | h2
    · exact Or.inr h2
    · rcases S.fits (fol ht) hk hT fun X hX => both h hc hg.toOnTime (aT h1 ht) hX with ⟨-, W, hW, h3⟩ | h3
      · exact Or.inl ⟨h2, W, hW, hCT.trans h3⟩
      · exact Or.inr (hCT.trans h3)
  -- locks are followed
  have lf : ∀ s, (r.outcome P).Settled k a s → ∀ v Z, ∀ X ∈ P.binds r v s Z, (r.outcome P).AllVoteFor s X := by
    intro s ⟨hs, h1, h2⟩ v Z X hX
    obtain ⟨j, h3, h4, h5⟩ := S.written (Or.inr ⟨Z, hX⟩)
    by_cases hh : H < f.height X
    · exact fol hs j h3 X hh ⟨by omega, h5.lift (by omega)⟩
    · have hj : (r.outcome P).GoodFrom a j := fun i h6 h7 => hs i h6 (by omega)
      have hg := hj j (by omega) le_rfl
      have := S.found_one (fol hj) hg hT (fun w hw => S.all_maj hg (aT (by omega) hj) hw) h5.found
      have hXT : X ≤ T := this.resolve_left fun h => by have := tied.grows _ _ h; omega
      exact fun x hx => hXT.trans (aT h1 hs x hx)
  -- results are followed
  have res : ∀ s, (r.outcome P).Settled k a s → ∀ {X}, r.Found s X → ∀ s' ≥ s, (r.outcome P).Settled k a s' → (r.outcome P).AllVoteFor (s' + 1) X := by
    intro s hs X hX t hst ht
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    have hgt : r.Good P.size t := ht.1 t ht.2.1 le_rfl
    intro v hv
    have hvt := h.joined t hv
    have hm : Majority P.size t (r.view P.ballot v t) (r.view P.ballot v t) X := by
      rcases Nat.lt_or_ge s t with h1 | h1
      · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have := hs.2
        exact maj_next h hc hgt.toOnTime (ih t (by omega) (by omega) ⟨fun i h1 h2 => ht.1 i h1 (by omega), by omega, by omega⟩) hvt
      · obtain rfl : s = t := by omega
        exact found_view h hc q hgt (fl hs.2.1 hs.1) hX hvt
    exact vote_majority h q hb hv hm (fun Y hY => hc.one t _ _ _ hm (maj_next h hc hgt.toOnTime (lf t ht v _ Y hY) hvt))
      (cl ht.2.1 ht.1 X fun Y hY => hc.one t _ _ _ hm (maj_next h hc hgt.toOnTime hY hvt))
  -- heads agree
  have ag : ∀ s, (r.outcome P).Settled k a s → q.HeadsAgree s := by
    intro s hs
    have hF := fol hs.1
    refine agree_core S.counts (fun v i x X hX => (tied.knows.finite v (i + 1)).subset fun Y hY =>
      tied.knows.below v (i + 1) X (tied.knows.voted v i x X (Or.inl hX)) Y hY) S.cross S.chain q q1 s (hs.1 s hs.2.1 le_rfl) fun v D hD ⟨x, X, hX, hDX⟩ => ?_
    have hTD := tied.grows _ _ (hD T (aT hs.2.1 hs.1))
    refine ⟨tied.knows.below v _ X (tied.knows.voted v s x X hX) D hDX, hD _ (by have := fl hs.2.1 hs.1 v; rwa [q1] at this), Or.inr ⟨fun d hd => ?_, fun J hJ => ?_⟩⟩
    · by_contra hh
      obtain ⟨T', -, hT', hq⟩ := S.runs.finality.leave d (f.height D + 1) (by omega) (by omega)
      have := tied.grows _ _ (hD T' (S.passed_all hF le_rfl hd (by omega) hT' hq))
      omega
    · obtain ⟨b, hb, hbJ⟩ := tied.pair v (s + 1) _ hJ
      obtain ⟨-, h1, h2⟩ := tied.justifies b _ J hbJ
      exact hD J (S.passed_all hF le_rfl hb (by omega) h1 h2)
  obtain ⟨safe, live⟩ := safe_live (agree := fun _ => True) h hc q hb res lf (fun s hs => fl hs.2.1 hs.1) (fun s hs => cl hs.2.1 hs.1) fun s hs _ => ag s hs
  refine ⟨safe, fun s p Q h1 h2 h3 _ => live s p Q h1 h2 h3 ((Paper.oneProposalOk V B).2 _) trivial, ?_⟩
  -- finality stays with what is confirmed
  intro v s C hs ⟨⟨R, hR, hCR⟩, _⟩ n hn u t htn b hb' ⟨e, F⟩ hF
  have hv := awake_of h hR
  have hg : r.Good P.size s := hs.1 s hs.2.1 le_rfl
  have mC := found_view h hc q hg (fl hs.2.1 hs.1) ⟨v, R, hR, hCR⟩ hv
  obtain ⟨-, h4, -, h5, -⟩ := S.runs.finality.finalize b e F hF
  have h6 := (S.final_on hF h4).2
  rcases Nat.lt_or_ge H e with hh | hh
  swap
  · have hFT := (S.final_on hF (d := T) (by omega)).1
    exact (hc.one s _ _ _ mC (maj_next h hc hg.toOnTime (aT hs.2.1 hs.1) hv)).elim (fun h => S.tree _ _ _ h hFT) fun h => Or.inr (hFT.trans h)
  rcases S.passed_firm t u b e F hb' hh h6 h5 with rfl | ⟨j, h7, h8⟩
  · exact Or.inr bot_le
  rcases Nat.lt_trichotomy j s with h9 | rfl | h9
  · exact hc.one s _ _ _ mC (maj_next h hc hg.toOnTime (fol hs.1 j h9 F (h6 ▸ hh) h8) hv)
  · exact hc.one j _ _ _ mC (found_view h hc q hg (fl hs.2.1 hs.1) h8.2.found hv)
  · have h1 := hs.2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hgn : (r.outcome P).GoodFrom a (i + 1) := fun i' h2 h3 => hn i' h2 (by omega)
    obtain ⟨u', R', hR', hF'⟩ := h8.2.found
    have hu := awake_of h hR'
    have hgj := hgn (i + 1) (by omega) le_rfl
    exact hc.one (i + 1) _ _ _ (maj_next h hc hgj.toOnTime (res s hs ⟨v, R, hR, hCR⟩ i (by omega) ⟨fun i' h2 h3 => hgn i' h2 (by omega), by omega, by omega⟩) hu)
      (found_view h hc q hgj (fl (by omega) hgn) ⟨u', R', hR', hF'⟩ hu)

end Consensus.Layers.Today
end
