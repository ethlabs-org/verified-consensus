module
public import ConsensusLeanLayers.Check.Walk
public import ConsensusLeanLayers.Check.Move
public import ConsensusLeanLayers.Framed.Glue
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Preorder.Finite

public section

/-! # A check of the obligations when finality limits the chain

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Framed

open Chain Finality Relation

theorem honest_in {V B : Type} [Finite V] {honest : Set V} {S : Set V} {T : B} (hq : twoThirds V B T S) (he : 3 * honestᶜ.ncard < 2 * Nat.card V) :
    ∃ x ∈ honest, x ∈ S :=
  let ⟨x, h1, h2⟩ := honest_votes he T S hq
  ⟨x, h2, h1⟩

/-- Some node held a lock on `T`, or on a block above it, before time `t`. -/
@[expose] def Old {V B : Type} (locked : V → Nat → B → Prop) (t : Nat) (T : B) : Prop := ∃ t' < t, ∃ w, locked w t' T

/-- **What a node knows does not rule out `C`**, also among the blocks of `D` only, if `C` is on one chain with all that enough validators signed for on
the chains that it knows. `S` are blocks among which these lie. -/
theorem fitsKnown {V B : Type} [PartialOrder B] [OrderBot B] {f : Record V B} {justified : B → Option (Nat × B)} {N : Known B} {S : B → Prop} {enough : B → Set V → Prop} (hf : f.Rules enough)
    (grows : ∀ a b, a ≤ b → f.height a ≤ f.height b) (justifies : ∀ b h J, justified b = some (h, J) → J ≤ b ∧ f.height J = h ∧ Record.Passed enough (f.leaving b) (h, J))
    (fin : N.chains.Finite) (below : ∀ b ∈ N.chains, ∀ a ≤ b, a ∈ N.chains) (root : N.root = ⊥ ∨ S N.root) (pair : ∀ p, N.justified = some p → ∃ b ∈ N.chains, justified b = some p)
    (signed : ∀ b ∈ N.chains, ∀ p, f.Decided justified enough b p → p.2 = ⊥ ∨ S p.2) {C : B} (hCs : C ∈ N.chains) (hC : ∀ T, S T → OneChain C T) {D : Set B} (hCD : C ∈ D)
    (hD : ∀ T, S T → N.root ≤ T → T ∈ D) : ((N.limits f).inside D).Fits C := by
  have one : ∀ {T}, (T = ⊥ ∨ S T) → OneChain C T := by
    rintro T (rfl | hT)
    · exact Or.inr bot_le
    · exact hC T hT
  -- a block of `D` where the head may stop
  suffices h : (N.limits f).root ≤ C → ∃ W ∈ (N.limits f).stop, W ∈ D ∧ C ≤ W from
    (one root).symm.imp (fun hr => ⟨hr, let ⟨W, h1, h2, h3⟩ := h hr; ⟨W, ⟨h1, fun _ => h2⟩, h3⟩⟩) id
  intro hr
  have inD : ∀ {T}, C ≤ T → (T = ⊥ ∨ S T) → T ∈ D := by
    rintro T hCT (rfl | hT)
    · exact le_bot_iff.1 hCT ▸ hCD
    · exact hD T hT (hr.trans hCT)
  obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ f.height (fin) ⟨_, hCs⟩
  by_cases hh : f.height c ≤ f.height C + 1
  · have all : ∀ c' ∈ N.chains, f.height c' ≤ f.height C + 1 := fun c' hc' => (hmax c' hc').trans hh
    by_cases hJ : ∀ J, N.justified = some (f.height C, J) → J ≤ C
    · exact ⟨C, ⟨hCs, hr, Or.inr ⟨all, hJ⟩⟩, hCD, le_rfl⟩
    · push Not at hJ
      obtain ⟨J, hJ, hn⟩ := hJ
      obtain ⟨b, hb, hbJ⟩ := pair _ hJ
      obtain ⟨hJb, hhJ, hq⟩ := justifies b _ J hbJ
      have hsJ : J = ⊥ ∨ S J := signed _ hb _ ⟨hJb, hq, .inr (.inl hbJ)⟩
      have hCJ := (one hsJ).resolve_right hn
      refine ⟨J, ⟨below _ hb _ hJb, hr.trans hCJ, Or.inr ⟨fun c' hc' => hhJ ▸ all c' hc', fun J' hJ' => ?_⟩⟩, inD hCJ hsJ, hCJ⟩
      rw [hhJ, hJ] at hJ'
      exact (Prod.mk.inj (Option.some.inj hJ')).2.ge
  · -- the block with which the highest chain left the height before
    obtain ⟨T, hT, hhT, hq⟩ := hf.leave c (f.height c - 1) (by omega) (by omega)
    have hsT : T = ⊥ ∨ S T := signed _ hc _ ⟨hT, hq, .inl ⟨hhT, by dsimp only; omega⟩⟩
    have hCT := (one hsT).resolve_right fun h3 => by
      have := grows _ _ h3
      omega
    by_cases hJ : ∀ J, N.justified = some (f.height T, J) → J ≤ T
    · exact ⟨T, ⟨below _ hc _ hT, hr.trans hCT, Or.inr ⟨fun c' hc' => (hmax c' hc').trans (by omega), hJ⟩⟩, inD hCT hsT, hCT⟩
    · push Not at hJ
      obtain ⟨J, hJ, -⟩ := hJ
      obtain ⟨b, hb, hbJ⟩ := pair _ hJ
      obtain ⟨hJb, hhJ, hq⟩ := justifies b _ J hbJ
      have hsJ : J = ⊥ ∨ S J := signed _ hb _ ⟨hJb, hq, .inr (.inl hbJ)⟩
      have hCJ := (one hsJ).resolve_right fun h3 => by
        have := grows _ _ h3
        omega
      refine ⟨J, ⟨below _ hb _ hJb, hr.trans hCJ, Or.inr ⟨fun c' hc' => (hmax c' hc').trans (by omega), fun J' hJ' => ?_⟩⟩, inD hCJ hsJ, hCJ⟩
      rw [hhJ, hJ] at hJ'
      exact (Prod.mk.inj (Option.some.inj hJ')).2.ge

/-- **A node may stop at a block that it has** and that extends all that enough validators signed for on the chains that it knows. -/
theorem stopKnown {V B : Type} [PartialOrder B] [OrderBot B] {f : Record V B} {justified : B → Option (Nat × B)} {N : Known B} {S : B → Prop} {enough : B → Set V → Prop} (hf : f.Rules enough)
    (grows : ∀ a b, a ≤ b → f.height a ≤ f.height b) (justifies : ∀ b h J, justified b = some (h, J) → J ≤ b ∧ f.height J = h ∧ Record.Passed enough (f.leaving b) (h, J))
    (root : N.root = ⊥ ∨ S N.root) (pair : ∀ p, N.justified = some p → ∃ b ∈ N.chains, justified b = some p)
    (signed : ∀ b ∈ N.chains, ∀ p, f.Decided justified enough b p → p.2 = ⊥ ∨ S p.2) {C : B} (hCs : C ∈ N.chains) (hC : ∀ T, S T → T ≤ C) : C ∈ (N.limits f).stop := by
  have below : ∀ {T}, (T = ⊥ ∨ S T) → T ≤ C := by
    rintro T (rfl | hT)
    · exact bot_le
    · exact hC T hT
  refine ⟨hCs, below root, Or.inr ⟨fun c hc => ?_, fun J hJ => ?_⟩⟩
  · by_contra hh
    obtain ⟨T, hT, hhT, hq⟩ := hf.leave c (f.height C + 1) (by omega) (by omega)
    have := grows _ _ (show T ≤ C from below (signed _ hc _ ⟨hT, hq, .inl ⟨hhT, by dsimp only; omega⟩⟩))
    omega
  · obtain ⟨b, hb, hbJ⟩ := pair _ hJ
    obtain ⟨h1, -, h2⟩ := justifies b _ J hbJ
    exact below (signed _ hb _ ⟨h1, h2, .inr (.inl hbJ)⟩)

/-- A node still knows a block that it had, or that was at or below its root. -/
theorem known_low {V B : Type} [PartialOrder B] [OrderBot B] {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {locked : V → Nat → B → Prop} {r : Run V B}
    {honest : Set V} {enough : B → Set V → Prop} (hf : f.Rules enough) (h : Tied f justified K locked r honest enough) (grow : ∀ v t t', t ≤ t' → r.has v t ⊆ r.has v t')
    {v : V} {i t : Nat} (hi : i ≤ t) {C : B} (hC : C ∈ r.has v i ∨ C ≤ (K v i).root) : C ∈ (K v t).chains := by
  rw [h.same]
  refine grow v i t hi ?_
  rcases hC with hC | hC
  · exact hC
  · refine h.knows.below v i (K v i).root ?_ C hC
    rcases h.root v i with h2 | ⟨b, h2, e, h3⟩
    · rw [h2]; exact h.genesis v _
    · exact h.knows.below v _ b h2 _ (hf.finalize b e _ h3).2.2.1

/-- **What finality gives, at any time and for any way to hold locks**, whatever is `enough`. -/
theorem lawEnough {V B : Type} [PartialOrder B] [OrderBot B] {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {locked : V → Nat → B → Prop} {r : Run V B}
    {enough : B → Set V → Prop} (hf : f.Rules enough) (h : Backed f justified K locked r enough) (down : ∀ w t T T', T ≤ T' → locked w t T' → locked w t T)
    (grow : ∀ v t t', t ≤ t' → r.has v t ⊆ r.has v t') :
    (∀ v t b p, b ∈ r.has v t → f.Decided justified enough b p → p.2 = ⊥ ∨ Old locked t p.2) ∧
    (∀ v t, (K v t).root = ⊥ ∨ Old locked t (K v t).root) ∧
      (∀ v t, ∀ i ≤ t, ∀ C, C ∈ r.has v i ∨ C ≤ (K v i).root → (∀ T, Old locked t T → OneChain C T) → ∀ D : Set B, (∀ b ∈ D, ∀ a ≤ b, a ∈ D) → C ∈ D →
        (∀ T, Old locked t T → (K v t).root ≤ T → T ∈ D) → (((K v t).limits f).inside D).Fits C) ∧
      ∀ v t, ∀ C ∈ r.has v t, (∀ T, Old locked t T → T ≤ C) → C ∈ ((K v t).limits f).stop := by
  -- what an honest validator signed is part of an earlier lock, if its earlier roots are
  have held : ∀ {v t b p}, b ∈ r.has v t → f.Decided justified enough b p →
      (∀ t' < t, ∀ u, (K u t').root = ⊥ ∨ Old locked t' (K u t').root) → p.2 = ⊥ ∨ Old locked t p.2 := by
    intro v t b p hb hq ih
    obtain ⟨t', ht', w, hT | hT⟩ := h.backed v t b hb p hq
    · exact Or.inr ⟨t', ht', w, hT⟩
    · rcases ih t' ht' w with h0 | ⟨i, hi, u', hX⟩
      · exact Or.inl (le_bot_iff.1 (h0 ▸ hT))
      · exact Or.inr ⟨i, by omega, u', down _ _ _ _ hT hX⟩
  -- a root is part of an earlier lock
  have root : ∀ t v, (K v t).root = ⊥ ∨ Old locked t (K v t).root := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    intro v
    rcases h.root v t with h0 | ⟨b, hb, e, hr⟩
    · exact Or.inl h0
    · exact held hb (hf.decided hr) fun t' ht' => ih t' ht'
  -- a block with two thirds on a known chain is part of an earlier lock
  have signed : ∀ {v t b p}, b ∈ (K v t).chains → f.Decided justified enough b p → p.2 = ⊥ ∨ Old locked t p.2 := fun {v t b p} hb hq =>
    held (h.same v t ▸ hb) hq fun t' _ => root t'
  have one : ∀ {t C T}, (∀ T, Old locked t T → OneChain C T) → (T = ⊥ ∨ Old locked t T) → OneChain C T := by
    rintro t C T hC (rfl | hT)
    · exact Or.inr bot_le
    · exact hC T hT
  have hbelow : ∀ {v t b a}, b ∈ (K v t).chains → a ≤ b → a ∈ (K v t).chains := fun {v t b a} hb hab => by
    rw [h.same] at hb ⊢; exact h.knows.below v t b hb a hab
  have hpair : ∀ {v t p}, (K v t).justified = some p → ∃ b ∈ (K v t).chains, justified b = some p := fun {v t p} hp => by
    rw [h.same]; exact h.pair v t p hp
  have hfin : ∀ v t, (K v t).chains.Finite := fun v t => h.same v t ▸ h.knows.finite v t
  refine ⟨fun v t b p hb hq => held hb hq fun t' _ => root t', fun v t => root t v, fun v t i his C hC held D hD hCD hlocks => ?_, fun v t C hC hv => ?_⟩
  · exact fitsKnown hf h.grows h.justifies (hfin v t) (fun b hb a ha => hbelow hb ha) (root t v) (fun p => hpair) (fun b hb p => signed hb) (known_low hf h.toTied grow his hC) held hCD hlocks
  · exact stopKnown hf h.grows h.justifies (root t v) (fun p => hpair) (fun b hb p => signed hb) (h.same v t ▸ hC : C ∈ (K v t).chains) hv

/-- The same with two thirds by number. -/
theorem lawAt {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {locked : V → Nat → B → Prop} {r : Run V B}
    {honest : Set V} (hf : f.Rules (twoThirds V B)) (h : Tied f justified K locked r honest) (he : 3 * honestᶜ.ncard < 2 * Nat.card V) (down : ∀ w t T T', T ≤ T' → locked w t T' → locked w t T)
    (grow : ∀ v t t', t ≤ t' → r.has v t ⊆ r.has v t') :
    (∀ v t b p, b ∈ r.has v t → f.Decided justified (twoThirds V B) b p → p.2 = ⊥ ∨ Old locked t p.2) ∧
    (∀ v t, (K v t).root = ⊥ ∨ Old locked t (K v t).root) ∧
      (∀ v t, ∀ i ≤ t, ∀ C, C ∈ r.has v i ∨ C ≤ (K v i).root → (∀ T, Old locked t T → OneChain C T) → ∀ D : Set B, (∀ b ∈ D, ∀ a ≤ b, a ∈ D) → C ∈ D →
        (∀ T, Old locked t T → (K v t).root ≤ T → T ∈ D) → (((K v t).limits f).inside D).Fits C) ∧
      ∀ v t, ∀ C ∈ r.has v t, (∀ T, Old locked t T → T ≤ C) → C ∈ ((K v t).limits f).stop :=
  lawEnough hf (h.toBacked (honest_votes he)) down grow

/-- A chain that holds its locks from 2 delays into a slot. -/
theorem locked_old {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B} {s t : Nat} (ht : t ≤ 4 * s + 2) {T : B} (hT : Old (P.locked r) t T) : ∃ u, ∃ i < s, ∃ X ∈ P.holds r u i, T ≤ X :=
  let ⟨_, h1, w, h2, X, hX, h3⟩ := hT
  ⟨w, _, by omega, X, hX, h3⟩

theorem fromEnough : FromEnough := by
  intro V B _ _ f justified K P r enough hf h grow _
  obtain ⟨-, l1, l2, l3⟩ := lawEnough hf h (fun _ _ _ _ hT ⟨h2, X, hX, h3⟩ => ⟨h2, X, hX, hT.trans h3⟩) grow
  refine ⟨fun v s => (l1 v _).imp_right (locked_old le_rfl), fun v s t hts i hi C hC hu D hD hCD hlocks => ?_, fun v s t hts C hC hv => ?_⟩
  · refine l2 v t i hi C hC (fun T hT => ?_) D hD hCD fun T hT hr => ?_
    · obtain ⟨u, i, hi, X, hX, h1⟩ := locked_old hts hT
      exact (hu u i hi X hX).elim (fun h => hf.tree _ _ _ h h1) fun h => Or.inr (h1.trans h)
    · obtain ⟨u, i, hi, X, hX, h1⟩ := locked_old hts hT
      exact hD X (hlocks u i hi X hX (hr.trans h1)) T h1
  · refine l3 v t C hC fun T hT => ?_
    obtain ⟨u, i, hi, X, hX, h1⟩ := locked_old hts hT
    exact h1.trans (hv u i hi X hX)

theorem fromFinality : FromFinality := fun V B _ _ _ f justified K P r _ hf h he =>
  fromEnough V B f justified K P r _ hf (h.toBacked (honest_votes he))

theorem rootStays : RootStays := by
  intro V B _ _ f justified K _ r honest enough hf h hd v s
  obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ f.height (h.knows.finite v s) ⟨_, h.genesis v s⟩
  have hc' : c ∈ (K v s).chains := h.same v s ▸ hc
  refine ⟨le_rfl, ?_⟩
  suffices hle : (K v s).root ≤ c from ⟨c, ⟨hc', hle, Or.inl fun b hb => hmax b (h.same v s ▸ hb)⟩, hle⟩
  rcases h.root v s with h0 | ⟨b, hb, e, hr⟩
  · exact h0 ▸ bot_le
  exact (hd b c e _ hr ((hf.finalize b e _ hr).2.1.trans_le (hmax b hb))).1

theorem rootInReach : RootInReach := fun V B _ _ _ f justified K locked r _ hf h few =>
  rootStays V B f justified K locked r _ _ hf h (hf.binds few)

section
variable {V B : Type} [PartialOrder B] {L : Limits B}

theorem cross_between {C D : B} (hC : C ∈ L.cross) (h : L.root ≤ D) (hD : D ≤ C) : D ∈ L.cross :=
  ⟨h, hC.2.imp fun _ hW => ⟨hW.1, hD.trans hW.2⟩⟩
end

section
variable {V B : Type} [PartialOrder B] {L : Limits B} {D : Set B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B}
theorem inside_univ : L.inside Set.univ = L :=
  congrArg (Limits.mk L.root) (Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ => trivial⟩⟩)
theorem inside_sub : (L.inside D).cross ⊆ L.cross := fun _ ⟨h1, W, h2, h3⟩ => ⟨h1, W, h2.1, h3⟩
theorem forHead_root {v s t} : (forHead Φ dom v s t).root = (Φ v t).root := by unfold forHead; split <;> rfl
theorem forHead_sub {v s t} : (forHead Φ dom v s t).cross ⊆ (Φ v t).cross := by
  unfold forHead; split
  · exact inside_sub
  · exact le_rfl
theorem forHead_vote {v s} : forHead Φ dom v s (4 * s + 5) = (Φ v (4 * s + 5)).inside (dom v s) := ite_eq_left rfl
theorem forHead_propose {v s} : forHead Φ dom v s (4 * s + 4) = Φ v (4 * s + 4) := ite_eq_right (by omega)
end

theorem domains : Domains := by
  intro V B _ _ P r h hk
  refine ⟨⟨fun v s C hC => ⟨h.stores v _ _ (by omega) hC, Or.inl hC⟩, fun v s Q hQ C hC => ⟨hk.below v _ _ (h.onParent _ _ Q hQ).2 C hC, Or.inr ⟨Q, hQ, hC⟩⟩,
    fun v s b hb a ha => ⟨hk.below v _ b hb.1 a ha, hb.2.imp (fun h => hk.below v _ b h a ha) fun ⟨Q, hQ, h⟩ => ⟨Q, hQ, ha.trans h⟩⟩⟩,
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩⟩

/-! ## What opens the definition of results and heads

Only the three theorems `clearReads`, `agree_core` and `framedHeads` do so. -/

/-- A node had `C`, or a later block, before the freeze. -/
@[expose] def InTime {V B : Type} [PartialOrder B] (r : Run V B) (v : V) (s : Nat) (C : B) : Prop := ∃ W ∈ r.has v (4 * s + 3), C ≤ W
/-- `C` fits the limits of a voter among the blocks of its domain. -/
@[expose] def Goes {V B : Type} [PartialOrder B] (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (v : V) (s : Nat) (C : B) : Prop :=
  ((Φ v (4 * s + 5)).inside (dom v s)).Fits C
/-- A block is on one chain with every root until a node has counted the slot before, and fits the
limits of each proposer that has it. A voter that is ready can go there, if it had the block in time. -/
@[expose] def Clear {V B : Type} [PartialOrder B] [OrderBot B] (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (P : Parts V B) (r : Run V B) (s : Nat) (C : B) : Prop :=
  (∀ v, OneChain C (Φ v (4 * s + 2)).root) ∧ ∀ v i, s = i + 1 → v ∈ r.up i 4 →
    (C ∈ r.has v (4 * s) → (Φ v (4 * s)).Fits C) ∧ (v ∈ r.voters s → r.Ready P v i → InTime r v i C → Goes Φ dom v i C)

/-- Time `t` is not after the start of slot `s`, or, for a voter of this slot, not after its vote. -/
@[expose] def ToVote {V B : Type} (r : Run V B) (v : V) (s t : Nat) : Prop := t ≤ 4 * s ∨ t ≤ 4 * s + 1 ∧ v ∈ r.voters s
theorem ToVote.le {V B : Type} {r : Run V B} {v : V} {s t : Nat} (h : ToVote r v s t) : t ≤ 4 * s + 1 := h.elim (fun h => by omega) And.left

/-- What the readings need of the laws of limits: they hold until the vote of the next slot, and for roots until the count. -/
structure UntilVote {V B : Type} [PartialOrder B] [OrderBot B] (Φ : V → Nat → Limits B) (P : Parts V B) (r : Run V B) : Prop where
  root : ∀ v s, (Φ v (4 * s + 2)).root = ⊥ ∨ ∃ u, ∃ t < s, ∃ X ∈ P.holds r u t, (Φ v (4 * s + 2)).root ≤ X
  stays : ∀ v s, ∀ t', ToVote r v s t' → ∀ t ≤ t', ∀ C, C ∈ r.has v t ∨ C ≤ (Φ v t).root → r.Uncontested P s C → ∀ D : Set B, (∀ b ∈ D, ∀ a ≤ b, a ∈ D) → C ∈ D →
    (∀ u, ∀ t < s, ∀ X ∈ P.holds r u t, (Φ v t').root ≤ X → X ∈ D) → ((Φ v t').inside D).Fits C
  free : ∀ v s, ∀ t, ToVote r v s t → ∀ C ∈ r.has v t, (∀ u, ∀ i < s, ∀ X ∈ P.holds r u i, X ≤ C) → C ∈ (Φ v t).stop
theorem Lawful.untilVote {V B : Type} [PartialOrder B] [OrderBot B] {Φ : V → Nat → Limits B} {P : Parts V B} {r : Run V B} (l : Lawful Φ P r) : UntilVote Φ P r :=
  ⟨l.root, fun v s t' h => l.stays v s t' (by have := h.le; omega), fun v s t h => l.free v s t (by have := h.le; omega)⟩

/-- **What finality allows from a block `Z` on**, to the proposer `p` of slot `s + 1` and to a voter `w` of this slot. `Z` need not be a block where a head may stop yet, but the two agree about which blocks are. -/
structure Ahead {V B : Type} [PartialOrder B] (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (r : Run V B) (s : Nat) (p w : V) (Z : B) : Prop where
  leads : ∃ U ∈ (Φ p (4 * s + 4)).stop, Z ≤ U
  alike : ∀ C, Z ≤ C → C ∈ (Φ p (4 * s + 4)).stop → C ∈ r.has w (4 * s + 5) → C ∈ (Φ w (4 * s + 5)).stop
  alike' : ∀ C, Z ≤ C → C ∈ (Φ w (4 * s + 5)).stop → C ∈ r.has p (4 * s + 4) → C ∈ (Φ p (4 * s + 4)).stop
  /-- After a stop there are only stops. -/
  after : ∀ C, Z ≤ C → C ∈ (Φ p (4 * s + 4)).stop → ∀ D ∈ r.has p (4 * s + 4), C ≤ D → D ∈ (Φ p (4 * s + 4)).stop
  after' : ∀ C, Z ≤ C → C ∈ (Φ w (4 * s + 5)).stop → ∀ D ∈ r.has w (4 * s + 5), C ≤ D → D ∈ (Φ w (4 * s + 5)).stop
  /-- If `Z` itself is no stop, the proposer has its stops, proposals lie right above their parents, and what the voter looks among came before the freeze or belongs to a proposal. -/
  early : Z ∉ (Φ p (4 * s + 4)).stop → (Φ p (4 * s + 4)).stop ⊆ r.has p (4 * s + 4) ∧ (∀ Q ∈ r.received (s + 1) w, Q.parent ⋖ Q.block) ∧
    ∀ D ∈ dom w s, D ∈ r.has w (4 * s + 3) ∨ ∃ Q ∈ r.received (s + 1) w, D ≤ Q.block ∨ Q.block ≤ D ∨ ∀ u t, Q.parent ∈ r.has u t → D ∈ r.has u t
/-- So it is if both may stop at each block from `Z` on. -/
theorem Ahead.of_free {V B : Type} [PartialOrder B] {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {r : Run V B} {s : Nat} {p w : V} {Z : B} (hZ : Z ∈ r.has p (4 * s + 4))
    (h : ∀ D, Z ≤ D → (D ∈ r.has p (4 * s + 4) → D ∈ (Φ p (4 * s + 4)).stop) ∧ (D ∈ r.has w (4 * s + 5) → D ∈ (Φ w (4 * s + 5)).stop)) : Ahead Φ dom r s p w Z where
  leads := ⟨Z, (h Z le_rfl).1 hZ, le_rfl⟩
  alike C hC _ := (h C hC).2
  alike' C hC _ := (h C hC).1
  after _ hC _ D hD hCD := (h D (hC.trans hCD)).1 hD
  after' _ hC _ D hD hCD := (h D (hC.trans hCD)).2 hD
  early hn := absurd ((h Z le_rfl).1 hZ) hn

/-- **The reading with the fewest blocks set apart.** It says nothing of locks, so it is of use
after a disturbance too. Heads may be found in any way, if they extend root and locks, and each block with a majority that fits them. -/
theorem clearReads_of {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B}
    {b : Ballot V B} {binds : Run V B → V → Nat → Look V B → Set B} {vetoes holds : Run V B → V → Nat → Set B} {r : Run V B} (hc : Counts size) (hd : Domain r dom) (hk : Knows r.has) {hds : V → Nat → Set B → Look V B → Set B}
    (h : r.Follows ⟨{ byWalkIn size (fun _ => 0) Φ dom with heads := hds }, b, binds, vetoes, holds⟩) (law : UntilVote Φ ⟨{ byWalkIn size (fun _ => 0) Φ dom with heads := hds }, b, binds, vetoes, holds⟩ r)
    (above : ∀ v s L S, ∀ H ∈ hds v s L S, (Φ v S.time).root ≤ H ∧ ∀ X ∈ L, X ≤ H)
    (through : ∀ v s L S, S = r.look v s 4 (4 * s + 4) ∨ S = r.view b v s → ∀ H ∈ hds v s L S, ∀ C, Majority size s S.resolved S.all C → (∀ X ∈ L, OneChain C X) → OneChain C (Φ v S.time).root → (forHead Φ dom v s S.time).Fits C → C ≤ H) :
    ∃ q : r.Reading ⟨{ byWalkIn size (fun _ => 0) Φ dom with heads := hds }, b, binds, vetoes, holds⟩, q.clear = Clear Φ dom ⟨{ byWalkIn size (fun _ => 0) Φ dom with heads := hds }, b, binds, vetoes, holds⟩ r ∧
      ∀ v s C, Goes Φ dom v s C → q.able v s C := by
  set P : Parts V B := ⟨{ byWalkIn size (fun _ => 0) Φ dom with heads := hds }, b, binds, vetoes, holds⟩
  have ht := h.tree
  have rootOne : ∀ {v s t C}, t ≤ 4 * s + 2 → r.Uncontested P s C → OneChain C (Φ v t).root := by
    intro v s t C hts hC
    refine one_down (X := C) ht ?_ le_rfl (h.climbs v t _ hts)
    rcases law.root v s with h0 | ⟨u, t, h1, X, hX, h2⟩
    · exact Or.inr (h0.le.trans bot_le)
    · exact (hC u t h1 X hX).elim (fun h => ht _ _ _ h h2) fun h => Or.inr (h2.trans h)
  have all : ∀ {l : Limits B} {C}, (l.inside Set.univ).Fits C → l.Fits C := fun h => by rwa [inside_univ] at h
  refine ⟨⟨Clear Φ dom P r, fun v s C => Goes Φ dom v s C ∨ v ∈ r.voters (s + 1) ∧ r.Ready P v s ∧ InTime r v s C, law.root,
    fun s C hu => ⟨fun v => rootOne le_rfl hu, ?_⟩, fun s v hv hr C hW => Or.inr ⟨hv, hr, hW⟩,
    fun v s R C hR hC => ?_, fun s v hv C hC held hl => (h.results s v hv C).1 ⟨C, le_rfl, hl, hC⟩, fun v s R hR => ?_, fun v s => Or.inl rfl,
    above, fun s v C S hS L H hH hC hCL held => ?_⟩, rfl, fun _ _ _ => Or.inl⟩
  · rintro v s rfl hv
    refine ⟨fun hCv => all (law.stays v (s + 1) _ (Or.inl le_rfl) _ le_rfl C (Or.inl hCv) hu _ (fun _ _ _ _ => trivial) trivial fun _ _ _ _ _ _ => trivial), fun hvs hr ⟨W, hW, hCW⟩ => ?_⟩
    exact law.stays v (s + 1) (4 * s + 5) (Or.inr ⟨by omega, hvs⟩) _ le_rfl C (Or.inl (hk.below v _ W (h.stores v _ _ (by omega) hW) C hCW)) hu _ (hd.below v s)
      (hd.below v s W (hd.frozen v s hW) C hCW) fun u t ht X hX hR => let ⟨W, hW, hXW⟩ := hr u t (by omega) X hX hR; hd.below v s W (hd.frozen v s hW) X hXW
  · obtain ⟨D, h1, -, h2⟩ := (h.results s v (awake_of h hR) C).2 ⟨R, hR, hC⟩
    exact majority_mono hc h1 h2
  · obtain ⟨D, h1, h2, h3⟩ := (h.results s v (awake_of h hR) R).2 ⟨R, hR, le_rfl⟩
    obtain ⟨R', hR', h4⟩ := (h.results s v (awake_of h hR) D).1 ⟨D, le_rfl, h2, h3⟩
    exact h2.trans (Option.some.inj (hR.symm.trans hR') ▸ h4)
  · obtain ⟨x, Y, hY, hCY⟩ := voter hc hC
    have hS5 : S.time ≤ 4 * s + 5 := by rcases hS with ⟨-, rfl⟩ | ⟨-, rfl, -⟩; exacts [Nat.le_succ _, le_rfl]
    refine through v s L S (hS.imp And.right fun h => h.2.1) H hH C hC hCL (one_down ht (held.1 v) le_rfl (h.climbs v _ _ (by omega))) ?_
    rcases hS with ⟨hv, rfl⟩ | ⟨hv, rfl, ha⟩
    · change (forHead Φ dom v s (4 * s + 4)).Fits C
      rw [forHead_propose]
      exact (held.2 v s rfl hv).1 (Walk.sees h hk (Or.inl rfl) hY hCY)
    · change (forHead Φ dom v s (4 * s + 5)).Fits C
      rw [forHead_vote]
      exact ha.elim id fun ⟨h0, h1, h2⟩ => (held.2 v s rfl (h.before s 4 5 (by omega) hv)).2 h0 h1 h2

/-- This for the walk over blocks. -/
theorem clearReads {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B}
    {b : Ballot V B} {binds : Run V B → V → Nat → Look V B → Set B} {vetoes holds : Run V B → V → Nat → Set B} {r : Run V B} (hc : Counts size) (hd : Domain r dom) (hk : Knows r.has) (hf : ∀ v t, (Φ v t).cross.Finite)
    (h : r.Follows ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩) (law : UntilVote Φ ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩ r) :
    ∃ q : r.Reading ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩, q.clear = Clear Φ dom ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩ r ∧
      ∀ v s C, Goes Φ dom v s C → q.able v s C := by
  have ht := h.tree
  refine clearReads_of hc hd hk h law (fun v s L S H ⟨X, hX, hw, _⟩ => ⟨forHead_root.symm.le.trans ((hX.2 (Or.inl rfl)).trans (walk_le hw)), fun Y hY => (hX.2 (Or.inr hY)).trans (walk_le hw)⟩) ?_
  rintro v s L S hS H ⟨X, hX, hw, he⟩ C hC hCL hr hin
  have hsub : S.resolved ⊆ S.all := by rcases hS with rfl | rfl; exacts [look_sub, view_sub]
  have hRX : (forHead Φ dom v s S.time).root ≤ X := hX.2 (Or.inl rfl)
  have one : OneChain C X := hX.1.elim (fun e => by rw [e, forHead_root]; exact hr) (hCL X)
  refine one.elim (·.trans (walk_le hw)) fun hle => ?_
  rcases hin with hin | hin
  · exact walk_le (walkPasses V B size rank _ _ s _ X C H hsub hc ht ((hf v _).subset forHead_sub) hle hC
      (fun D h1 h2 => cross_between hin (hRX.trans h1.le) h2) hw he).2
  · exact (hin.trans hRX).trans (walk_le hw)

/-- **A proposer and a voter find the same head** by a walk with one size, if a node may stop at every block that it has and that extends all that
everybody voted for. The level `P` can count by other sizes elsewhere. -/
theorem agree_walk {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B}
    {P : Parts V B} {r : Run V B} (hc : Counts size) (hd : Domain r dom) (hk : Knows r.has) (hf : ∀ v t, (Φ v t).cross.Finite)
    (h : r.Follows P) {s : Nat} (hs : size s (r.others s) < size s (r.voters s))
    (free : ∀ v, ∀ d ≤ 1, ∀ D ∈ r.has v (4 * (s + 1) + d), (∀ X, (r.outcome P).AllVoteFor s X → X ≤ D) → D ∈ (Φ v (4 * (s + 1) + d)).stop) (v w : V) :
    let S := r.look v s 4 (4 * s + 4)
    let root := (Φ v (4 * s + 4)).root
    let root' := (Φ w (4 * s + 5)).root
    Alike {X | root ≤ X ∧ root' ≤ X} S (r.view P.ballot w s) → (∀ x ∈ r.voters s, (x, r.vote s x) ∈ S.resolved) →
    let Has := Majority size s S.resolved S.all
    Has root → Has root' → ∀ L L' : Set B, (∀ X ∈ L, Has X) → (∀ X ∈ L', Has X) →
      ∀ H ∈ (byWalkIn size rank Φ dom).heads v s L S, ∀ Q ∈ r.received (s + 1) w, H ≤ Q.block →
        Q.block ∈ (byWalkIn size rank Φ dom).enters w s ∧ ∀ H' ∈ (byWalkIn size rank Φ dom).heads w s L' (r.view P.ballot w s), H = H' := by
  intro S root root' al hall Has h0 h0' L L' hL hL' H ⟨X, hX, h1, h2⟩ Q hQ hHQ
  rw [show forHead Φ dom v s S.time = Φ v (4 * s + 4) from forHead_propose] at hX h1 h2
  have ht := h.tree
  have hS : S.all ⊆ r.seen v s 4 := le_rfl
  -- what all voters vote for has a majority
  have maj : ∀ {C}, (r.outcome P).AllVoteFor s C → Has C := by
    intro C hC
    have a1 := hc.mono s (r.voters s) (support S.resolved S.all C) fun x hx => ⟨⟨_, hall x hx, hC x hx⟩, fun Y Z hY hZ =>
      ((h.genuine v s 4 x Y (hS hY)).2 hx).trans ((h.genuine v s 4 x Z (hS hZ)).2 hx).symm⟩
    have a2 := hc.mono s (heard S.all) (r.voters s ∪ r.others s) fun x ⟨Y, hY⟩ => (h.genuine v s 4 x Y (hS hY)).1
    have a3 := hc.union s (r.voters s) (r.others s)
    have a4 := hs
    change size s (heard S.all) < 2 * size s (support S.resolved S.all C)
    omega
  -- the highest block with a majority
  have finMaj : {C | Has C}.Finite := (hk.finite v S.time).subset fun C hC =>
    have ⟨_, _, hY, hCY⟩ := voter hc hC
    Walk.sees h hk (Or.inl rfl) hY hCY
  obtain ⟨M, hM, top⟩ := greatest finMaj ⟨_, h0⟩ fun C hC D hD => hC.wins.one look_sub hc ht hD.wins
  obtain ⟨x, Y, hY, hMY, hx⟩ := hM.wins.supporter hc
  have hXM : X ≤ M := top (hX.1.elim (fun h => h ▸ h0) (hL X))
  have hT : ∀ {D}, M ≤ D → root ≤ D ∧ root' ≤ D := fun h3 => ⟨(top h0).trans h3, (top h0').trans h3⟩
  -- from `M` on, each block with a vote is a place to stop
  have stop : ∀ {D}, M ≤ D → (∃ x Y, (x, Y) ∈ S.resolved ∧ D ≤ Y ∧ x ∉ votedTwice S.all) → D ∈ (Φ v S.time).stop ∧ D ∈ (Φ w (r.view P.ballot w s).time).stop := fun hD ⟨x, Y, hY, hDY, hx⟩ =>
    ⟨free v 0 (by omega) _ (Walk.sees h hk (Or.inl rfl) hY hDY) fun Z hZ => (top (maj hZ)).trans hD,
      free w 1 le_rfl _ (Walk.sees h hk (Or.inr rfl) (((al.2 x hx Y).2 (hT (hD.trans hDY))).1 hY) hDY) fun Z hZ => (top (maj hZ)).trans hD⟩
  have hR : root ≤ X := hX.2 (Or.inl rfl)
  have hMs := stop le_rfl ⟨x, Y, hY, hMY, hx⟩
  -- the voter may go wherever the proposer went, since its proposal is there
  have hMH : M ≤ H := walk_le (walkPasses V B size rank _ _ s S X M H look_sub hc ht (hf v _) hXM hM
    (fun D h3 h4 => ⟨hR.trans h3.le, M, hMs.1, h4⟩) h1 h2).2
  have near : ∀ {D : B}, D ≤ H → D ∈ dom w s := fun h3 => hd.proposed w s Q hQ _ (h3.trans hHQ)
  have hMd : M ∈ ((Φ w (4 * s + 5)).inside (dom w s)).stop := ⟨hMs.2, fun _ => near hMH⟩
  refine ⟨?_, fun H' ⟨X', hX', h1', h2'⟩ => ?_⟩
  · -- the proposal extends all that everybody voted for, so the voter may stop there
    have hq : Q.block ∈ (Φ w (4 * s + 5)).stop := free w 1 le_rfl _ (h.onParent (s + 1) w Q hQ).2 fun Z hZ => (top (maj hZ)).trans (hMH.trans hHQ)
    change Q.block ∈ (forHead Φ dom w s (4 * s + 5)).cross
    rw [show forHead Φ dom w s (4 * s + 5) = (Φ w (4 * s + 5)).inside (dom w s) from forHead_vote]
    exact ⟨(hT (hMH.trans hHQ)).2, _, ⟨hq, fun _ => hd.proposed w s Q hQ _ le_rfl⟩, le_rfl⟩
  rw [show forHead Φ dom w s (r.view P.ballot w s).time = (Φ w (4 * s + 5)).inside (dom w s) from forHead_vote] at hX' h1' h2'
  have hXM' : X' ≤ M := top (hX'.1.elim (fun h => h ▸ h0') (hL' X'))
  have hR' : root' ≤ X' := hX'.2 (Or.inl rfl)
  refine walksMeet V B size rank _ _ _ _ s S _ X X' M H H' look_sub view_sub ⟨al.1, fun x hx X => ⟨(al.2 x hx X).1, fun h3 => (al.2 x hx X).2 (hT h3)⟩⟩ hc ht (hf v _) ((hf w _).subset inside_sub) hXM hXM' hM
    (fun D h3 h4 => ⟨hR.trans h3.le, M, hMs.1, h4⟩) (fun D h3 h4 => ⟨hR'.trans h3.le, M, hMd, h4⟩) hMs.1 hMd (fun D h3 hD => ?_) h1 h2 h1' h2'
  have hDs := stop h3.le (Walk.counted_vote look_sub hc hM hD)
  have hDd : D ∈ dom w s → D ∈ ((Φ w (4 * s + 5)).inside (dom w s)).stop := fun h => ⟨hDs.2, fun _ => h⟩
  exact ⟨fun _ => ⟨(hT h3.le).1, D, hDs.1, le_rfl⟩, fun _ h4 => ⟨(hT h3.le).2, D, hDd (near h4), le_rfl⟩, fun _ => hDs.1,
    fun ⟨_, W, ⟨_, h4⟩, h5⟩ => hDd (hd.below w s W (h4 ⟨M, hMs.2, near hMH⟩) D h5)⟩

/-- **Heads agree** in a level with one size. -/
theorem agree_core {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B}
    {b : Ballot V B} {binds : Run V B → V → Nat → Look V B → Set B} {vetoes holds : Run V B → V → Nat → Set B} {r : Run V B} (hc : Counts size) (hd : Domain r dom) (hk : Knows r.has) (hf : ∀ v t, (Φ v t).cross.Finite)
    (h : r.Follows ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩) (q : r.Reading ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩) {s : Nat} (hs : r.Good (byWalkIn size rank Φ dom) s)
    (free : ∀ v, ∀ d ≤ 1, ∀ D ∈ r.has v (4 * (s + 1) + d), (∀ X, (r.outcome ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩).AllVoteFor s X → X ≤ D) →
      D ∈ (Φ v (4 * (s + 1) + d)).stop) : q.HeadsAgree s := fun v _ w _ al hall h0 h0' _ =>
  agree_walk hc hd hk hf h hs.majority free v w al hall h0 h0'

/-- **There is a head, and it is a block where it may stop, or a lock**, for any guide that tells children apart. -/
theorem heads_of {B : Type} [PartialOrder B] {L : Limits B} {D locks : Set B} {g : Guide B} (hc : g.cross = (L.inside D).cross) (hs : g.stop = (L.inside D).stop) (hr : g.Tells) (hf : L.cross.Finite)
    (hroot : L.root ∈ L.cross) (hup : ∀ W ∈ L.stop, L.root ≤ W) (hfit : ∀ X ∈ locks, L.Fits X) :
    (locks.Finite → (∀ X ∈ locks, ∀ Y ∈ locks, OneChain X Y) → ∃ H, g.IsEnd (insert L.root locks) H) ∧ ∀ H, g.IsEnd (insert L.root locks) H → H ∈ L.stop ∨ D ≠ Set.univ ∧ H ∈ locks := by
  set L' := L.inside D
  have hf' : L'.cross.Finite := hf.subset inside_sub
  have way : ∀ D ∈ L'.cross, ∃ W ∈ L'.stop, D ≤ W ∧ ∀ E, D ≤ E → E ≤ W → E ∈ L'.cross := fun D ⟨h1, W, h2, h3⟩ =>
    ⟨W, h2, h3, fun E h4 h5 => ⟨h1.trans h4, W, h2, h5⟩⟩
  have hroot' : L.root ∈ L'.cross := by
    obtain ⟨-, W, hW, h1⟩ := hroot
    refine ⟨le_rfl, ?_⟩
    by_cases h : ∃ W' ∈ L.stop, W' ∈ D
    · obtain ⟨W', h2, h3⟩ := h
      exact ⟨W', ⟨h2, fun _ => h3⟩, hup W' h2⟩
    · exact ⟨W, ⟨hW, fun h' => absurd h' h⟩, h1⟩
  refine ⟨fun hl ho => ?_, fun H ⟨X, hX, hw, he⟩ => ?_⟩
  · obtain ⟨X, hX⟩ := greatest (hl.insert L.root) ⟨_, Or.inl rfl⟩ (by
      have key : ∀ X ∈ locks, OneChain L.root X := fun X hX => (hfit X hX).elim (fun h => Or.inl h.1) Or.inr
      rintro X (rfl | hX) Y (rfl | hY)
      exacts [Or.inl le_rfl, key Y hY, (key X hX).symm, ho X hX Y hY])
    obtain ⟨H, h1, h2⟩ := ends (g := g) (hc ▸ hf') hr X
    exact ⟨H, X, hX, h1, h2⟩
  by_cases hX' : X ∈ L'.cross
  · obtain ⟨H', h1, h2, h3, -⟩ := walkEnds_of (w := g) (hc ▸ hf') hr (hc ▸ hX') (by rw [hc, hs]; exact way)
    exact Or.inl (ends_unique hw h1 he h2 (fun _ _ => rfl) (fun _ _ _ => Iff.rfl) ▸ (hs ▸ h3) : H ∈ L'.stop).1
  -- the walk starts at a lock above which nothing is in time
  · have hRX : L.root ≤ X := hX.2 (Or.inl rfl)
    obtain rfl : X = H := by
      rcases hw.cases_head with h | ⟨D', hD', -⟩
      · exact h
      · obtain ⟨-, W, hW, h3⟩ := (hc ▸ hD'.1.2.1 : D' ∈ L'.cross)
        exact absurd ⟨hRX, W, hW, hD'.1.1.1.le.trans h3⟩ hX'
    have hXl : X ∈ locks := hX.1.resolve_left fun h => hX' (h ▸ hroot')
    refine Or.inr ⟨fun hD => ?_, hXl⟩
    have e : L' = L := by change L.inside D = L; rw [hD]; exact inside_univ
    rw [e] at hX' hroot'
    exact (hfit X hXl).elim hX' fun h => hX' (le_antisymm h hRX ▸ hroot')

theorem framedHeads : FramedHeads := fun _ _ _ _ _ _ _ _ _ _ _ hr => heads_of rfl rfl (Guide.tells hr)

/-! ## What rests on them -/

/-- The reading in which a block is clear if no earlier lock is against it, for locks held in any way. -/
theorem uncontestedReads {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B}
    {b : Ballot V B} {binds : Run V B → V → Nat → Look V B → Set B} {vetoes holds : Run V B → V → Nat → Set B} {r : Run V B} (hc : Counts size) (hd : Domain r dom) (hk : Knows r.has)
    (hf : ∀ v t, (Φ v t).cross.Finite) (h : r.Follows ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩) (law : UntilVote Φ ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩ r) :
    ∃ q : r.Reading ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩, q.clear = r.Uncontested ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩ := by
  obtain ⟨q, -⟩ := clearReads hc hd hk hf h law
  exact ⟨{ q with
    clear := r.Uncontested _
    isClear := fun _ _ h => h
    complete := fun s v hv C hC h => q.complete s v hv C hC (q.isClear _ _ h)
    reaches := fun s v C S hS L H hH hC hX h => q.reaches s v C S hS L H hH hC hX (q.isClear _ _ h) }, rfl⟩

theorem framedReads : FramedReads := fun _ _ _ _ _ _ _ _ _ _ _ hc hd hk hf h law => uncontestedReads hc hd hk hf h law.untilVote

theorem framedAgree : FramedAgree := fun V B _ _ _ size rank Φ dom Λ b r hc hd hk hf h law q _ s hs hl =>
  agree_core hc hd hk hf h q hs fun v d hd D hD hall => law.free v (s + 1) _ (by omega) D hD fun u t ht X hX => hall X (hl u t (by omega) X hX)

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {l : Limits B} {L L' : Lock B}
theorem pull_le : (l.pull L L').block ≤ L.block ∧ (l.pull L L').last = L'.last := ⟨highestUpTo_le _ _, rfl⟩
theorem pull_fits : l.Fits (l.pull L L').block :=
  (highestUpTo_stays (stays := fun C => C ∈ l.cross ∧ C ≤ L'.block ∨ C ≤ l.root) (Or.inr bot_le) L.block).imp (·.1) id
theorem pull_eq (h : l.Fits L.block) (h' : L.block ≤ L'.block) : (l.pull L L').block = L.block :=
  highestUpTo_eq (h.imp (⟨·, h'⟩) id)
end

/-- A node has a block that its result extends. -/
theorem found_has {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B}
    {b : Ballot V B} {binds : Run V B → V → Nat → Look V B → Set B} {vetoes holds : Run V B → V → Nat → Set B} {r : Run V B} (hc : Counts size)
    (hr : r.Follows ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩) (hk : Knows r.has) {v i R C} (hR : r.result v i = some R) (hCR : C ≤ R) : C ∈ r.has v (4 * i + 2) := by
  obtain ⟨D, hD, -, hm⟩ := (hr.results i v (awake_of hr hR) C).2 ⟨R, hR, hCR⟩
  obtain ⟨x, Y, hY, hDY⟩ := voter hc hm
  exact hk.below _ _ Y hY.2.1 C (hD.trans hDY)

/-- Limits leave a lock where it is, if the locks do so without them and nobody was locked against it. The locks of the level may be held in any way.
At a count this needs that the block fits the limits of that time. -/
theorem within_keeps {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {Λ : Locks V B}
    {b : Ballot V B} {binds : Run V B → V → Nat → Look V B → Set B} {vetoes holds : Run V B → V → Nat → Set B} {r : Run V B} (hc : Counts size)
    (hr : r.Follows ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩) (hk : Knows r.has) (law : Lawful Φ ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩ r)
    (hK : Λ.Keeps r ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩) {v s C} (hu : r.Uncontested ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩ (s + 1) C) {L : Lock B} (hL : L.block = C) :
    ((∃ i < s, ∃ R, r.result v i = some R ∧ C ≤ R) → (r.outcome ⟨byWalkIn size rank Φ dom, b, binds, vetoes, holds⟩).AllVoteFor s C → ((Λ.within Φ).moves v s (r.used b v s) L).block = C) ∧
      ((∃ i ≤ s, C ∈ r.has v (4 * i + 2) ∧ ∃ R, r.result v i = some R ∧ C ≤ R) → (Φ v (4 * s + 6)).Fits C → ((Λ.within Φ).trims v s L).block = C) := by
  obtain ⟨k1, k2⟩ := hK v s C hu L hL
  subst hL
  refine ⟨fun hR hall => ?_, fun ⟨i, h1, _, h2⟩ hf => pull_eq hf (k2 ⟨i, h1, h2⟩).ge⟩
  unfold Locks.within Run.used
  refine pull_eq ?_ (k1 hR hall).ge
  obtain ⟨i, hi, R, hR, hCR⟩ := hR
  exact inside_univ (L := Φ v (4 * s + 5)) ▸ law.stays v (s + 1) _ (by omega) (4 * i + 2) (by omega) L.block (Or.inl (found_has hc hr hk hR hCR)) hu _ (fun _ _ _ _ => trivial) trivial fun _ _ _ _ _ _ => trivial

theorem limitsMove : LimitsMove := by
  intro V B _ _ size rank Λ Φ dom b r hc
  refine ⟨fun h => ⟨fun v s S L => ⟨pull_le.1, (h.1 v s S L).2⟩, fun v s L => ⟨pull_le.1, (h.2 v s L).2⟩⟩, ?_, ?_⟩
  · rintro v s S _ ⟨_, ⟨L, _, rfl⟩, rfl⟩
    exact pull_fits
  · refine fun hr hk law hK v s C hu L hL => ⟨(within_keeps hc hr hk law hK hu hL).1, fun ⟨i, hi, R, hR, hCR⟩ => ?_⟩
    have hC := found_has hc hr hk hR hCR
    exact (within_keeps hc hr hk law hK hu hL).2 ⟨i, hi, hC, R, hR, hCR⟩ (inside_univ (L := Φ v (4 * s + 6)) ▸
      law.stays v (s + 1) _ (by omega) (4 * i + 2) (by omega) C (Or.inl hC) hu _ (fun _ _ _ _ => trivial) trivial fun _ _ _ _ _ _ => trivial)

theorem limitsWork : LimitsWork := ⟨domains, fromEnough, rootStays, framedReads, framedAgree, framedHeads, limitsMove⟩

end Consensus.Layers.Framed
end
