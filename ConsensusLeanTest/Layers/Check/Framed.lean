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
    obtain ⟨t', ht', ⟨h2, X, hX, hT⟩ | hT⟩ := h.signed v t b hb e _ u hu hv
    · exact Or.inr ⟨u, _, by omega, X, hX, hT⟩
    · rcases ih t' ht' u with h0 | ⟨u', i, hi, X, hX, hX'⟩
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
  refine ⟨fun v s => root _ s le_rfl v, fun v s d hd i his C hC held => ?_, fun v s d hd C hC hv => ?_⟩
  · set t := 4 * s + d
    have hts : t ≤ 4 * s + 2 := by omega
    have hCs : C ∈ (K v t).chains := by
      rw [h.same]
      refine grow v i t his ?_
      rcases hC with hC | hC
      · exact hC
      · refine h.knows.below v i (K v i).root ?_ C hC
        rcases h.root v i with h2 | ⟨b, h2, e, h3⟩
        · rw [h2]; exact h.genesis v _
        · exact h.knows.below v _ b h2 _ (hf.finalize b e _ h3).2.2.1
    refine (one held (root t s hts v)).symm.imp (fun hr => ⟨hr, ?_⟩) id
    obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ f.height (hfin v t) ⟨_, hCs⟩
    by_cases hh : f.height c ≤ f.height C + 1
    · have all : ∀ c' ∈ (K v t).chains, f.height c' ≤ f.height C + 1 := fun c' hc' => (hmax c' hc').trans hh
      by_cases hJ : ∀ J, (K v t).justified = some (f.height C, J) → J ≤ C
      · exact ⟨C, ⟨hCs, hr, Or.inr ⟨all, hJ⟩⟩, le_rfl⟩
      · push Not at hJ
        obtain ⟨J, hJ, hn⟩ := hJ
        obtain ⟨b, hb, hbJ⟩ := hpair hJ
        obtain ⟨hJb, hhJ, hq⟩ := h.justifies b _ J hbJ
        have hCJ := (one held (signed hts hb hq)).resolve_right hn
        refine ⟨J, ⟨hbelow hb hJb, hr.trans hCJ, Or.inr ⟨fun c' hc' => hhJ ▸ all c' hc', fun J' hJ' => ?_⟩⟩, hCJ⟩
        rw [hhJ, hJ] at hJ'
        exact (Prod.mk.inj (Option.some.inj hJ')).2.ge
    · obtain ⟨T, hT, hhT, hq⟩ := hf.leave c (f.height C + 1) (by omega) (by omega)
      have hCc : C ≤ c := (one held (signed hts hc hq)).elim (·.trans hT) fun h3 => by
        have := h.grows _ _ h3
        omega
      exact ⟨c, ⟨hc, hr.trans hCc, Or.inl hmax⟩, hCc⟩
  · set t := 4 * s + d
    have hts : t ≤ 4 * s + 2 := by omega
    have hCs : C ∈ (K v t).chains := h.same v t ▸ hC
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

/-! ## What opens the definition of results and heads

Only the three theorems `clearReads`, `agree_core` and `framedHeads` do so. -/

/-- A block is on one chain with every root until a node has counted the slot before, and fits the limits of each node that has it. -/
@[expose] def Clear {V B : Type} [PartialOrder B] (Φ : V → Nat → Limits B) (r : Run V B) (s : Nat) (C : B) : Prop :=
  (∀ v, OneChain C (Φ v (4 * s + 2)).root) ∧ ∀ v i, s = i + 1 → v ∈ r.awake i → ∀ d ≤ 2, C ∈ r.has v (4 * s + d) → (Φ v (4 * s + d)).Fits C

/-- **The reading with the fewest blocks set apart.** It says nothing of locks, so it is of use after a disturbance too. -/
theorem clearReads {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {rank : B → Nat} {Φ : V → Nat → Limits B}
    {Λ : Locks V B} {b : Ballot V B} {r : Run V B} (hc : Counts size) (hk : Knows r.has) (hf : ∀ v t, (Φ v t).cross.Finite)
    (h : r.Follows ((byWalkIn size rank Φ).with Λ b)) (law : Lawful Φ ((byWalkIn size rank Φ).with Λ b) r) :
    ∃ q : r.Reading ((byWalkIn size rank Φ).with Λ b), q.clear = Clear Φ r := by
  set P := (byWalkIn size rank Φ).with Λ b
  have ht := h.tree
  have rootOne : ∀ {v s t C}, t ≤ 4 * s + 2 → r.Uncontested P s C → OneChain C (Φ v t).root := by
    intro v s t C hts hC
    refine one_down (X := C) ht ?_ le_rfl (h.climbs v t _ hts)
    rcases law.root v s with h0 | ⟨u, t, h1, X, hX, h2⟩
    · exact Or.inr (h0.le.trans bot_le)
    · exact (hC u t h1 X hX).elim (fun h => ht _ _ _ h h2) fun h => Or.inr (h2.trans h)
  refine ⟨⟨Clear Φ r, law.root, fun s C hC => ⟨fun v => rootOne le_rfl hC, fun v i _ _ d hd hCv => law.stays v s d hd _ le_rfl C (Or.inl hCv) hC⟩, fun v s R C hR hC => ?_, fun s v hv C hC held => ?_, fun s v hv C hC => (h.results s v hv C).1 (Or.inl hC.le),
    fun v s L S H ⟨X, hX, hw, _⟩ => ⟨(hX.2 (Or.inl rfl)).trans (walk_le hw), fun Y hY => (hX.2 (Or.inr hY)).trans (walk_le hw)⟩, fun s v hv S hS L H ⟨X, hX, hw, he⟩ C hC hCL held => ?_⟩, rfl⟩
  · rcases (h.results s v (awake_of h hR) C).2 ⟨R, hR, hC⟩ with h1 | ⟨D, h1, -, h2⟩
    · exact Or.inr h1
    · exact Or.inl (majority_mono hc h1 h2)
  · exact (h.results s v hv C).1 ((held.1 v).imp id fun h => ⟨C, le_rfl, h, hC⟩)
  · obtain ⟨x, Y, hY, hCY⟩ := voter hc hC
    have hsub : S.resolved ⊆ S.all := by rcases hS with rfl | rfl; exacts [look_sub, view_sub]
    obtain ⟨d, hd, hSt⟩ : ∃ d ≤ 2, S.time = 4 * (s + 1) + d := by
      rcases hS with rfl | rfl
      exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩]
    have hRX : (Φ v S.time).root ≤ X := hX.2 (Or.inl rfl)
    have one : OneChain C X := hX.1.elim (fun e => e ▸ one_down ht (held.1 v) le_rfl (h.climbs v _ _ (by omega))) (hCL X)
    refine one.elim (·.trans (walk_le hw)) fun hle => ?_
    have hin := held.2 v s rfl hv d hd (hSt ▸ Walk.sees h hk hS hY hCY)
    rw [← hSt] at hin
    rcases hin with hin | hin
    · exact walk_le (walkPasses V B size rank _ _ s _ X C H hsub hc ht (hf v _) hle hC
        (fun D h1 h2 => cross_between hin (hRX.trans h1.le) h2) hw he).2
    · exact (hin.trans hRX).trans (walk_le hw)

/-- **Heads agree** if a node may stop at every block that it has and that extends all that everybody voted for. -/
theorem agree_core {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {rank : B → Nat} {Φ : V → Nat → Limits B}
    {Λ : Locks V B} {b : Ballot V B} {r : Run V B} (hc : Counts size) (hk : Knows r.has) (hf : ∀ v t, (Φ v t).cross.Finite)
    (h : r.Follows ((byWalkIn size rank Φ).with Λ b)) (q : r.Reading ((byWalkIn size rank Φ).with Λ b)) {s : Nat} (hs : r.Good (byWalkIn size rank Φ) s)
    (free : ∀ v, ∀ d ≤ 1, ∀ D ∈ r.has v (4 * (s + 1) + d), (∀ X, (r.outcome ((byWalkIn size rank Φ).with Λ b)).AllVoteFor s X → X ≤ D) →
      D ∈ (Φ v (4 * (s + 1) + d)).stop) : q.HeadsAgree s := by
  set P := (byWalkIn size rank Φ).with Λ b
  intro v hv w hw S root root' al hall Has h0 h0' hclear L L' hL hL' H ⟨X, hX, h1, h2⟩ H' ⟨X', hX', h1', h2'⟩
  have ht := h.tree
  have hS : S.all ⊆ r.seen v s 5 := h.keeps s v hv 4 5 (by omega)
  -- what all voters vote for has a majority
  have maj : ∀ {C}, (r.outcome P).AllVoteFor s C → Has C := by
    intro C hC
    have a1 := hc.mono s (r.voters s) (support S.resolved S.all C) fun x hx => ⟨⟨_, hall x hx, hC x hx⟩, fun Y Z hY hZ =>
      ((h.genuine v s 5 x Y (hS hY)).2 hx).trans ((h.genuine v s 5 x Z (hS hZ)).2 hx).symm⟩
    have a2 := hc.mono s (heard S.all) (r.voters s ∪ r.others s) fun x ⟨Y, hY⟩ => (h.genuine v s 5 x Y (hS hY)).1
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
  have hXM' : X' ≤ M := top (hX'.1.elim (fun h => h ▸ h0') (hL' X'))
  have hT : ∀ {D}, M ≤ D → root ≤ D ∧ root' ≤ D := fun h3 => ⟨(top h0).trans h3, (top h0').trans h3⟩
  -- from `M` on, each block with a vote is a place to stop
  have stop : ∀ {D}, M ≤ D → (∃ x Y, (x, Y) ∈ S.resolved ∧ D ≤ Y ∧ x ∉ votedTwice S.all) → D ∈ (Φ v S.time).stop ∧ D ∈ (Φ w (r.view P.ballot w s).time).stop := fun hD ⟨x, Y, hY, hDY, hx⟩ =>
    ⟨free v 0 (by omega) _ (Walk.sees h hk (Or.inl rfl) hY hDY) fun Z hZ => (top (maj hZ)).trans hD,
      free w 1 le_rfl _ (Walk.sees h hk (Or.inr rfl) (((al.2 x hx Y).2 (hT (hD.trans hDY))).1 hY) hDY) fun Z hZ => (top (maj hZ)).trans hD⟩
  have hR : root ≤ X := hX.2 (Or.inl rfl)
  have hR' : root' ≤ X' := hX'.2 (Or.inl rfl)
  have hMs := stop le_rfl ⟨x, Y, hY, hMY, hx⟩
  refine walksMeet V B size rank _ _ _ _ s S _ X X' M H H' look_sub view_sub ⟨al.1, fun x hx X => ⟨(al.2 x hx X).1, fun h3 => (al.2 x hx X).2 (hT h3)⟩⟩ hc ht (hf v _) (hf w _) hXM hXM' hM
    (fun D h3 h4 => ⟨hR.trans h3.le, M, hMs.1, h4⟩) (fun D h3 h4 => ⟨hR'.trans h3.le, M, hMs.2, h4⟩) hMs.1 hMs.2 (fun D h3 hD => ?_) h1 h2 h1' h2'
  have hDs := stop h3.le (Walk.counted_vote look_sub hc hM hD)
  have c1 : D ∈ (Φ v S.time).cross := ⟨(hT h3.le).1, D, hDs.1, le_rfl⟩
  have c2 : D ∈ (Φ w (r.view P.ballot w s).time).cross := ⟨(hT h3.le).2, D, hDs.2, le_rfl⟩
  exact ⟨⟨fun _ => c2, fun _ => c1⟩, fun _ => hDs.1, fun _ => hDs.2⟩

theorem framedHeads : FramedHeads := by
  intro V B _ _ size rank L locks s S hr hf hroot hfit IsHead
  have way : ∀ D ∈ L.cross, ∃ W ∈ L.stop, D ≤ W ∧ ∀ E, D ≤ E → E ≤ W → E ∈ L.cross := fun D ⟨h1, W, h2, h3⟩ =>
    ⟨W, h2, h3, fun E h4 h5 => ⟨h1.trans h4, W, h2, h5⟩⟩
  have start : ∀ {X}, IsGreatest (insert L.root locks) X → X ∈ L.cross := by
    intro X hX
    rcases hX.1 with rfl | h
    · exact hroot
    · exact (hfit X h).elim id fun h' => le_antisymm h' (hX.2 (Or.inl rfl)) ▸ hroot
  refine ⟨fun hl ho => ?_, fun H ⟨X, hX, hw, he⟩ => ?_⟩
  · obtain ⟨X, hX⟩ := greatest (hl.insert L.root) ⟨_, Or.inl rfl⟩ (by
      have key : ∀ X ∈ locks, OneChain L.root X := fun X hX => (hfit X hX).elim (fun h => Or.inl h.1) Or.inr
      rintro X (rfl | hX) Y (rfl | hY)
      exacts [Or.inl le_rfl, key Y hY, (key X hX).symm, ho X hX Y hY])
    obtain ⟨H, h1, h2, -, -⟩ := walkEnds B (byScore size rank L.cross L.stop s S) X hf hr (start hX) way
    exact ⟨H, X, hX, h1, h2⟩
  · obtain ⟨H', h1, h2, h3, -⟩ := walkEnds B (byScore size rank L.cross L.stop s S) X hf hr (start hX) way
    exact ends_unique hw h1 he h2 (fun _ _ => rfl) (fun _ _ _ => Iff.rfl) ▸ h3

/-! ## What rests on them -/

theorem framedReads : FramedReads := by
  intro V B _ _ size rank Φ Λ b r P hc hk hf h law
  obtain ⟨q, -⟩ := clearReads hc hk hf h law
  exact ⟨{ q with
    clear := r.Uncontested P
    isClear := fun _ _ h => h
    complete := fun s v hv C hC h => q.complete s v hv C hC (q.isClear _ _ h)
    reaches := fun s v hv S hS L H hH C hC hX h => q.reaches s v hv S hS L H hH C hC hX (q.isClear _ _ h) }, rfl⟩

theorem framedAgree : FramedAgree := fun V B _ _ _ size rank Φ Λ b r hc hk hf h law q _ s hs hl =>
  agree_core hc hk hf h q hs fun v d hd D hD hall => law.free v (s + 1) d (by omega) D hD fun u t ht X hX => hall X (hl u t (by omega) X hX)

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {l : Limits B} {L L' : Lock B}
theorem pull_le : (l.pull L L').block ≤ L.block ∧ (l.pull L L').last = L'.last := ⟨highestUpTo_le _ _, rfl⟩
theorem pull_fits : l.Fits (l.pull L L').block :=
  (highestUpTo_stays (stays := fun C => C ∈ l.cross ∧ C ≤ L'.block ∨ C ≤ l.root) (Or.inr bot_le) L.block).imp (·.1) id
theorem pull_eq (h : l.Fits L.block) (h' : L.block ≤ L'.block) : (l.pull L L').block = L.block :=
  highestUpTo_eq (h.imp (⟨·, h'⟩) id)
end

theorem limitsMove : LimitsMove := by
  intro V B _ _ size rank Λ Φ b r hc
  refine ⟨fun h => ⟨fun v s S L => ⟨pull_le.1, (h.1 v s S L).2⟩, fun v s L => ⟨pull_le.1, (h.2 v s L).2⟩⟩, ?_, fun hr hk law hK v s C hC hall hu L hL => ?_⟩
  · rintro v s S _ ⟨_, ⟨L, _, rfl⟩, rfl⟩
    exact pull_fits
  · obtain ⟨k1, k2⟩ := hK v s C hC hall hu L hL
    have fits : ∀ d, 1 ≤ d → d ≤ 2 → (Φ v (4 * (s + 1) + d)).Fits C := by
      intro d h1 h2
      obtain ⟨i, hi, R, hR, hCR⟩ := hC
      have hv := awake_of hr hR
      rcases (hr.results i v hv C).2 ⟨R, hR, hCR⟩ with h | ⟨D, hD, -, hm⟩
      · exact law.stays v (s + 1) d h2 (4 * i + 6) (by omega) C (Or.inr h) hu
      · obtain ⟨x, Y, hY, hDY⟩ := voter hc hm
        exact law.stays v (s + 1) d h2 (4 * i + 2) (by omega) C (Or.inl (hk.below _ _ Y hY.2 C (hD.trans hDY))) hu
    subst hL
    refine ⟨?_, pull_eq (fits 2 (by omega) le_rfl) k2.ge⟩
    unfold Locks.within Run.used
    exact pull_eq (fits 1 le_rfl (by omega)) k1.ge

theorem limitsWork : LimitsWork := ⟨fromFinality, rootInReach, framedReads, framedAgree, framedHeads, limitsMove⟩

end Consensus.Layers.Framed
end
