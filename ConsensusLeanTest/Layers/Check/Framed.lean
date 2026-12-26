module
public import ConsensusLeanTest.Layers.Check.Walk
public import ConsensusLeanTest.Layers.Check.Move
public import ConsensusLeanTest.Layers.Framed.Glue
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
    ∃ x ∈ honest, x ∈ S := by
  by_contra hn
  push Not at hn
  have h1 := Set.ncard_le_ncard (s := S) (t := honestᶜ) (fun x hx hh => hn x hh hx) (Set.toFinite _)
  unfold twoThirds at hq
  omega

theorem fromFinality : FromFinality := by
  intro V B _ _ _ f justified K P r honest hf h he grow h0
  -- what an honest validator signed is part of an earlier lock, if its earlier roots are
  have held : ∀ {v t s b e T}, t ≤ 4 * s + 2 → b ∈ r.has v t → Record.Passed (twoThirds V B) (f.leaving b) (e, T) →
      (∀ t' < t, ∀ u, (K u t').root = ⊥ ∨ ∃ u', ∃ i < s, ∃ X ∈ P.holds r u' i, (K u t').root ≤ X) → T = ⊥ ∨ ∃ u, ∃ i < s, ∃ X ∈ P.holds r u i, T ≤ X := by
    intro v t s b e T hts hb hq ih
    obtain ⟨u, hu, hv⟩ := honest_in hq he
    obtain ⟨t', ht', w, ⟨h2, X, hX, hT⟩ | hT⟩ := h.signed v t b hb e _ u hu hv
    · exact Or.inr ⟨w, _, by omega, X, hX, hT⟩
    · rcases ih t' ht' w with h0 | ⟨u', i, hi, X, hX, hX'⟩
      · exact Or.inl (le_bot_iff.1 (h0 ▸ hT))
      · exact Or.inr ⟨u', i, hi, X, hX, hT.trans hX'⟩
  -- a root is part of an earlier lock
  have root : ∀ t s, t ≤ 4 * s + 2 → ∀ v, (K v t).root = ⊥ ∨ ∃ u, ∃ i < s, ∃ X ∈ P.holds r u i, (K v t).root ≤ X := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    intro s hts v
    rcases h.root v t with h0 | ⟨b, hb, e, hr⟩
    · exact Or.inl h0
    · exact held hts hb (hf.finalize b e _ hr).2.2.2.1 fun t' ht' => ih t' ht' s (by omega)
  -- a block with two thirds on a known chain is part of an earlier lock
  have signed : ∀ {v t s b e T}, t ≤ 4 * s + 2 → b ∈ (K v t).chains → Record.Passed (twoThirds V B) (f.leaving b) (e, T) →
      T = ⊥ ∨ ∃ u, ∃ i < s, ∃ X ∈ P.holds r u i, T ≤ X := fun {v t s b e T} hts hb hq =>
    held hts (h.same v t ▸ hb) hq fun t' ht' => root t' s (by omega)
  have one : ∀ {s C T}, r.Uncontested P s C → (T = ⊥ ∨ ∃ u, ∃ t < s, ∃ X ∈ P.holds r u t, T ≤ X) → OneChain C T := by
    rintro s C T hC (rfl | ⟨u, t, ht, X, hX, hT⟩)
    · exact Or.inr bot_le
    · exact (hC u t ht X hX).elim (fun h => hf.tree _ _ _ h hT) fun h => Or.inr (hT.trans h)
  have hbelow : ∀ {v t b a}, b ∈ (K v t).chains → a ≤ b → a ∈ (K v t).chains := fun {v t b a} hb hab => by
    rw [h.same] at hb ⊢; exact h.knows.below v t b hb a hab
  have hpair : ∀ {v t p}, (K v t).justified = some p → ∃ b ∈ (K v t).chains, justified b = some p := fun {v t p} hp => by
    rw [h.same]; exact h.pair v t p hp
  have hfin : ∀ v t, (K v t).chains.Finite := fun v t => h.same v t ▸ h.knows.finite v t
  refine ⟨fun v s => root _ s le_rfl v, fun v s t hts i his C hC held D hD hCD hlocks => ?_, fun v s t hts C hC hv => ?_⟩
  · -- a block of `D` where the head may stop
    suffices h : ((K v t).limits f).root ≤ C → ∃ W ∈ ((K v t).limits f).stop, W ∈ D ∧ C ≤ W from
      (one held (root t s (by omega) v)).symm.imp (fun hr => ⟨hr, let ⟨W, h1, h2, h3⟩ := h hr; ⟨W, ⟨h1, fun _ => h2⟩, h3⟩⟩) id
    intro hr
    have inD : ∀ {T}, C ≤ T → (T = ⊥ ∨ ∃ u, ∃ i < s, ∃ X ∈ P.holds r u i, T ≤ X) → T ∈ D := by
      rintro T hCT (rfl | ⟨u, i, hi, X, hX, hT⟩)
      · exact le_bot_iff.1 hCT ▸ hCD
      · exact hD X (hlocks u i hi X hX ((hr.trans hCT).trans hT)) T hT
    have hCs : C ∈ (K v t).chains := by
      rw [h.same]
      refine grow v i t his ?_
      rcases hC with hC | hC
      · exact hC
      · refine h.knows.below v i (K v i).root ?_ C hC
        rcases h.root v i with h2 | ⟨b, h2, e, h3⟩
        · rw [h2]; exact h.genesis v _
        · exact h.knows.below v _ b h2 _ (hf.finalize b e _ h3).2.2.1
    obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ f.height (hfin v t) ⟨_, hCs⟩
    by_cases hh : f.height c ≤ f.height C + 1
    · have all : ∀ c' ∈ (K v t).chains, f.height c' ≤ f.height C + 1 := fun c' hc' => (hmax c' hc').trans hh
      by_cases hJ : ∀ J, (K v t).justified = some (f.height C, J) → J ≤ C
      · exact ⟨C, ⟨hCs, hr, Or.inr ⟨all, hJ⟩⟩, hCD, le_rfl⟩
      · push Not at hJ
        obtain ⟨J, hJ, hn⟩ := hJ
        obtain ⟨b, hb, hbJ⟩ := hpair hJ
        obtain ⟨hJb, hhJ, hq⟩ := h.justifies b _ J hbJ
        have hCJ := (one held (signed hts hb hq)).resolve_right hn
        refine ⟨J, ⟨hbelow hb hJb, hr.trans hCJ, Or.inr ⟨fun c' hc' => hhJ ▸ all c' hc', fun J' hJ' => ?_⟩⟩, inD hCJ (signed hts hb hq), hCJ⟩
        rw [hhJ, hJ] at hJ'
        exact (Prod.mk.inj (Option.some.inj hJ')).2.ge
    · -- the block with which the highest chain left the height before
      obtain ⟨T, hT, hhT, hq⟩ := hf.leave c (f.height c - 1) (by omega) (by omega)
      have hsT := signed hts hc hq
      have hCT := (one held hsT).resolve_right fun h3 => by
        have := h.grows _ _ h3
        omega
      by_cases hJ : ∀ J, (K v t).justified = some (f.height T, J) → J ≤ T
      · exact ⟨T, ⟨hbelow hc hT, hr.trans hCT, Or.inr ⟨fun c' hc' => (hmax c' hc').trans (by omega), hJ⟩⟩, inD hCT hsT, hCT⟩
      · push Not at hJ
        obtain ⟨J, hJ, -⟩ := hJ
        obtain ⟨b, hb, hbJ⟩ := hpair hJ
        obtain ⟨hJb, hhJ, hq⟩ := h.justifies b _ J hbJ
        have hCJ := (one held (signed hts hb hq)).resolve_right fun h3 => by
          have := h.grows _ _ h3
          omega
        refine ⟨J, ⟨hbelow hb hJb, hr.trans hCJ, Or.inr ⟨fun c' hc' => (hmax c' hc').trans (by omega), fun J' hJ' => ?_⟩⟩, inD hCJ (signed hts hb hq), hCJ⟩
        rw [hhJ, hJ] at hJ'
        exact (Prod.mk.inj (Option.some.inj hJ')).2.ge
  · have hCs : C ∈ (K v t).chains := h.same v t ▸ hC
    have below : ∀ {T}, (T = ⊥ ∨ ∃ u, ∃ t < s, ∃ X ∈ P.holds r u t, T ≤ X) → T ≤ C := by
      rintro T (rfl | ⟨u, t, ht, X, hX, hT⟩)
      · exact bot_le
      · exact hT.trans (hv u t ht X hX)
    refine ⟨hCs, below (root t s hts v), Or.inr ⟨fun c hc => ?_, fun J hJ => ?_⟩⟩
    · by_contra hh
      obtain ⟨T, hT, hhT, hq⟩ := hf.leave c (f.height C + 1) (by omega) (by omega)
      have := h.grows _ _ (below (signed hts hc hq))
      omega
    · obtain ⟨b, hb, hbJ⟩ := hpair hJ
      exact below (signed hts hb (h.justifies b _ J hbJ).2.2)

theorem rootInReach : RootInReach := by
  intro V B _ _ _ f justified K P r honest hf h hoff v s
  obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ f.height (h.knows.finite v s) ⟨_, h.genesis v s⟩
  have hc' : c ∈ (K v s).chains := h.same v s ▸ hc
  have hmax' : ∀ b ∈ (K v s).chains, f.height b ≤ f.height c := fun b hb => hmax b (h.same v s ▸ hb)
  refine ⟨le_rfl, ?_⟩
  suffices hle : (K v s).root ≤ c from ⟨c, ⟨hc', hle, Or.inl hmax'⟩, hle⟩
  rcases h.root v s with h0 | ⟨b, hb, e, hr⟩
  · exact h0 ▸ bot_le
  obtain ⟨h3, h4, h5, -, h6⟩ := hf.finalize b e _ hr
  obtain ⟨T, hT, -, hq⟩ := hf.leave c e h3 (h4.trans_le (hmax b hb))
  by_contra hne
  have hd : (K v s).root ≠ T := fun e' => hne (e' ▸ hT)
  have h7 := Set.ncard_union_add_ncard_inter {x | (x, e, (K v s).root) ∈ f.finalizing b} {x | (x, e, T) ∈ f.leaving c}
  have h8 := Set.ncard_le_ncard (s := {x | (x, e, (K v s).root) ∈ f.finalizing b} ∩ {x | (x, e, T) ∈ f.leaving c}) (t := {v | f.Offends v})
    (fun x hx => ⟨b, c, e, _, T, hd, hx.1, hx.2⟩) (Set.toFinite _)
  have h9 := Set.ncard_le_ncard (Set.subset_univ ({x | (x, e, (K v s).root) ∈ f.finalizing b} ∪ {x | (x, e, T) ∈ f.leaving c})) (Set.toFinite _)
  rw [Set.ncard_univ] at h9
  unfold Record.Passed twoThirds at h6 hq
  omega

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
limits of each node that has it. A voter that is ready can go there, if it had the block in time. -/
@[expose] def Clear {V B : Type} [PartialOrder B] [OrderBot B] (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (P : Parts V B) (r : Run V B) (s : Nat) (C : B) : Prop :=
  (∀ v, OneChain C (Φ v (4 * s + 2)).root) ∧ ∀ v i, s = i + 1 → v ∈ r.up i 4 →
    (∀ d ≤ 2, C ∈ r.has v (4 * s + d) → (Φ v (4 * s + d)).Fits C) ∧ (r.Ready P v i → InTime r v i C → Goes Φ dom v i C)

/-- **The reading with the fewest blocks set apart.** It says nothing of locks, so it is of use
after a disturbance too. -/
theorem clearReads {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B}
    {Λ : Locks V B} {b : Ballot V B} {r : Run V B} (hc : Counts size) (hd : Domain r dom) (hk : Knows r.has) (hf : ∀ v t, (Φ v t).cross.Finite)
    (h : r.Follows ((byWalkIn size rank Φ dom).with Λ b)) (law : Lawful Φ ((byWalkIn size rank Φ dom).with Λ b) r) :
    ∃ q : r.Reading ((byWalkIn size rank Φ dom).with Λ b), q.clear = Clear Φ dom ((byWalkIn size rank Φ dom).with Λ b) r ∧
      ∀ v s C, Goes Φ dom v s C → q.able v s C := by
  set P := (byWalkIn size rank Φ dom).with Λ b
  have ht := h.tree
  have rootOne : ∀ {v s t C}, t ≤ 4 * s + 2 → r.Uncontested P s C → OneChain C (Φ v t).root := by
    intro v s t C hts hC
    refine one_down (X := C) ht ?_ le_rfl (h.climbs v t _ hts)
    rcases law.root v s with h0 | ⟨u, t, h1, X, hX, h2⟩
    · exact Or.inr (h0.le.trans bot_le)
    · exact (hC u t h1 X hX).elim (fun h => ht _ _ _ h h2) fun h => Or.inr (h2.trans h)
  have all : ∀ {l : Limits B} {C}, (l.inside Set.univ).Fits C → l.Fits C := fun h => by rwa [inside_univ] at h
  refine ⟨⟨Clear Φ dom P r, fun v s C => Goes Φ dom v s C ∨ r.Ready P v s ∧ InTime r v s C, law.root,
    fun s C hu => ⟨fun v => rootOne le_rfl hu, ?_⟩, fun s v hv hr C hW => Or.inr ⟨hr, hW⟩,
    fun v s R C hR hC => ?_, fun s v hv C hC held hl => (h.results s v hv C).1 ⟨C, le_rfl, hl, hC⟩, fun v s R hR => ?_, fun v s => Or.inl rfl,
    fun v s L S H ⟨X, hX, hw, _⟩ => ⟨forHead_root.symm.le.trans ((hX.2 (Or.inl rfl)).trans (walk_le hw)), fun Y hY => (hX.2 (Or.inr hY)).trans (walk_le hw)⟩, fun s v C S hS L H ⟨X, hX, hw, he⟩ hC hCL held => ?_⟩, rfl, fun _ _ _ => Or.inl⟩
  · rintro v s rfl hv
    refine ⟨fun d hd hCv => all (law.stays v (s + 1) _ (by omega) _ le_rfl C (Or.inl hCv) hu _ (fun _ _ _ _ => trivial) trivial fun _ _ _ _ _ _ => trivial), fun hr ⟨W, hW, hCW⟩ => ?_⟩
    exact law.stays v (s + 1) (4 * s + 5) (by omega) _ le_rfl C (Or.inl (hk.below v _ W (h.stores v _ _ (by omega) hW) C hCW)) hu _ (hd.below v s)
      (hd.below v s W (hd.frozen v s hW) C hCW) fun u t ht X hX hR => let ⟨W, hW, hXW⟩ := hr u t (by omega) X hX hR; hd.below v s W (hd.frozen v s hW) X hXW
  · obtain ⟨D, h1, -, h2⟩ := (h.results s v (awake_of h hR) C).2 ⟨R, hR, hC⟩
    exact majority_mono hc h1 h2
  · obtain ⟨D, h1, h2, h3⟩ := (h.results s v (awake_of h hR) R).2 ⟨R, hR, le_rfl⟩
    obtain ⟨R', hR', h4⟩ := (h.results s v (awake_of h hR) D).1 ⟨D, le_rfl, h2, h3⟩
    exact h2.trans (Option.some.inj (hR.symm.trans hR') ▸ h4)
  · obtain ⟨x, Y, hY, hCY⟩ := voter hc hC
    have hsub : S.resolved ⊆ S.all := by rcases hS with ⟨-, rfl⟩ | ⟨-, rfl, -⟩; exacts [look_sub, view_sub]
    have hS5 : S.time ≤ 4 * s + 5 := by rcases hS with ⟨-, rfl⟩ | ⟨-, rfl, -⟩; exacts [Nat.le_succ _, le_rfl]
    have hRX : (forHead Φ dom v s S.time).root ≤ X := hX.2 (Or.inl rfl)
    have one : OneChain C X := hX.1.elim (fun e => by rw [e, forHead_root]; exact one_down ht (held.1 v) le_rfl (h.climbs v _ _ (by omega))) (hCL X)
    refine one.elim (·.trans (walk_le hw)) fun hle => ?_
    have hin : (forHead Φ dom v s S.time).Fits C := by
      rcases hS with ⟨hv, rfl⟩ | ⟨hv, rfl, ha⟩
      · change (forHead Φ dom v s (4 * s + 4)).Fits C
        rw [forHead_propose]
        exact (held.2 v s rfl hv).1 0 (by omega) (Walk.sees h hk (Or.inl rfl) hY hCY)
      · change (forHead Φ dom v s (4 * s + 5)).Fits C
        rw [forHead_vote]
        exact ha.elim id fun ⟨h1, h2⟩ => (held.2 v s rfl (h.before s 4 5 (by omega) hv)).2 h1 h2
    rcases hin with hin | hin
    · exact walk_le (walkPasses V B size rank _ _ s _ X C H hsub hc ht ((hf v _).subset forHead_sub) hle hC
        (fun D h1 h2 => cross_between hin (hRX.trans h1.le) h2) hw he).2
    · exact (hin.trans hRX).trans (walk_le hw)

/-- **Heads agree** if a node may stop at every block that it has and that extends all that
everybody voted for. -/
theorem agree_core {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B}
    {Λ : Locks V B} {b : Ballot V B} {r : Run V B} (hc : Counts size) (hd : Domain r dom) (hk : Knows r.has) (hf : ∀ v t, (Φ v t).cross.Finite)
    (h : r.Follows ((byWalkIn size rank Φ dom).with Λ b)) (q : r.Reading ((byWalkIn size rank Φ dom).with Λ b)) {s : Nat} (hs : r.Good (byWalkIn size rank Φ dom) s)
    (free : ∀ v, ∀ d ≤ 1, ∀ D ∈ r.has v (4 * (s + 1) + d), (∀ X, (r.outcome ((byWalkIn size rank Φ dom).with Λ b)).AllVoteFor s X → X ≤ D) →
      D ∈ (Φ v (4 * (s + 1) + d)).stop) : q.HeadsAgree s := by
  set P := (byWalkIn size rank Φ dom).with Λ b
  intro v hv w hw S root root' al hall Has h0 h0' hclear L L' hL hL' H ⟨X, hX, h1, h2⟩ Q hQ hHQ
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
    have a4 : size s (r.others s) < size s (r.voters s) := hs.majority
    change size s (heard S.all) < 2 * size s (support S.resolved S.all C)
    omega
  -- the highest block with a majority
  have finMaj : {C | Has C}.Finite := (hk.finite v S.time).subset fun C hC =>
    have ⟨_, _, hY, hCY⟩ := voter hc hC
    Walk.sees h hk (Or.inl rfl) hY hCY
  obtain ⟨M, hM, top⟩ := greatest finMaj ⟨_, h0⟩ fun C hC D hD => share look_sub hc ht hC hD
  obtain ⟨x, Y, hY, hMY, hx⟩ := supporter hc hM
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

theorem framedHeads : FramedHeads := by
  intro V B _ _ size rank L D locks s S hr hf hroot hup hfit L' IsHead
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
    obtain ⟨H, h1, h2⟩ := ends (g := byScore size rank L'.cross L'.stop s S) hf' hr X
    exact ⟨H, X, hX, h1, h2⟩
  by_cases hs : X ∈ L'.cross
  · obtain ⟨H', h1, h2, h3, -⟩ := walkEnds B (byScore size rank L'.cross L'.stop s S) X hf' hr hs way
    exact Or.inl (ends_unique hw h1 he h2 (fun _ _ => rfl) (fun _ _ _ => Iff.rfl) ▸ h3 : H ∈ L'.stop).1
  -- the walk starts at a lock above which nothing is in time
  · have hRX : L.root ≤ X := hX.2 (Or.inl rfl)
    obtain rfl : X = H := by
      rcases hw.cases_head with h | ⟨D', hD', -⟩
      · exact h
      · obtain ⟨-, W, hW, h3⟩ := hD'.1.2.1
        exact absurd ⟨hRX, W, hW, hD'.1.1.1.le.trans h3⟩ hs
    have hXl : X ∈ locks := hX.1.resolve_left fun h => hs (h ▸ hroot')
    refine Or.inr ⟨fun hD => ?_, hXl⟩
    have e : L' = L := by change L.inside D = L; rw [hD]; exact inside_univ
    rw [e] at hs hroot'
    exact (hfit X hXl).elim hs fun h => hs (le_antisymm h hRX ▸ hroot')

/-! ## What rests on them -/

theorem framedReads : FramedReads := by
  intro V B _ _ size rank Φ dom Λ b r P hc hd hk hf h law
  obtain ⟨q, -⟩ := clearReads hc hd hk hf h law
  exact ⟨{ q with
    clear := r.Uncontested P
    isClear := fun _ _ h => h
    complete := fun s v hv C hC h => q.complete s v hv C hC (q.isClear _ _ h)
    reaches := fun s v C S hS L H hH hC hX h => q.reaches s v C S hS L H hH hC hX (q.isClear _ _ h) }, rfl⟩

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

theorem limitsMove : LimitsMove := by
  intro V B _ _ size rank Λ Φ dom b r hc
  refine ⟨fun h => ⟨fun v s S L => ⟨pull_le.1, (h.1 v s S L).2⟩, fun v s L => ⟨pull_le.1, (h.2 v s L).2⟩⟩, ?_, ?_⟩
  · rintro v s S _ ⟨_, ⟨L, _, rfl⟩, rfl⟩
    exact pull_fits
  · intro P hr hk law hK v s C hu L hL
    obtain ⟨k1, k2⟩ := hK v s C hu L hL
    have fits : ∀ d ≤ 2, (∃ i ≤ s, 4 * i + 2 ≤ 4 * (s + 1) + d ∧ ∃ R, r.result v i = some R ∧ C ≤ R) → (Φ v (4 * (s + 1) + d)).Fits C := by
      rintro d h2 ⟨i, hi, ht, R, hR, hCR⟩
      have hv := awake_of hr hR
      · obtain ⟨D, hD, -, hm⟩ := (hr.results i v hv C).2 ⟨R, hR, hCR⟩
        obtain ⟨x, Y, hY, hDY⟩ := voter hc hm
        exact inside_univ (L := Φ v (4 * (s + 1) + d)) ▸ law.stays v (s + 1) _ (by omega) (4 * i + 2) (by omega) C (Or.inl (hk.below _ _ Y hY.2.1 C (hD.trans hDY))) hu _ (fun _ _ _ _ => trivial) trivial fun _ _ _ _ _ _ => trivial
    subst hL
    refine ⟨fun hR hall => ?_, fun hR => pull_eq (fits 2 le_rfl (hR.imp fun i h => ⟨h.1, by omega, h.2⟩)) (k2 hR).ge⟩
    unfold Locks.within Run.used
    exact pull_eq (fits 1 (by omega) (hR.imp fun i h => ⟨h.1.le, by omega, h.2⟩)) (k1 hR hall).ge

theorem limitsWork : LimitsWork := ⟨domains, fromFinality, rootInReach, framedReads, framedAgree, framedHeads, limitsMove⟩

end Consensus.Layers.Framed
end
