module
public import ConsensusLeanTest.Layers.Check.Guide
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
  intro V B _ _ _ f justified K P r honest hf h he
  -- a root is part of an earlier lock
  have root : ∀ s v, (K v s).root = ⊥ ∨ ∃ u, ∃ t < s, ∃ X ∈ r.locks P u t, (K v s).root ≤ X := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
    intro v
    rcases h.root v s with h0 | ⟨b, hb, e, hr⟩
    · exact Or.inl h0
    obtain ⟨u, hu, hv⟩ := honest_in (hf.finalize b e _ hr).2.2.2.1 he
    obtain ⟨t, ht, ⟨X, hX, hT⟩ | hT⟩ := h.signed v s b hb e _ u hu hv
    · exact Or.inr ⟨u, t, ht, X, hX, hT⟩
    · rcases ih t ht u with h0 | ⟨u', t', ht', X, hX, hX'⟩
      · exact Or.inl (le_bot_iff.1 (h0 ▸ hT))
      · exact Or.inr ⟨u', t', ht'.trans ht, X, hX, hT.trans hX'⟩
  -- a block with two thirds on a known chain is part of an earlier lock
  have signed : ∀ {v s b e T}, b ∈ (K v s).chains → Record.Passed (twoThirds V B) (f.leaving b) (e, T) →
      T = ⊥ ∨ ∃ u, ∃ t < s, ∃ X ∈ r.locks P u t, T ≤ X := by
    intro v s b e T hb hq
    obtain ⟨u, hu, hv⟩ := honest_in hq he
    obtain ⟨t, ht, ⟨X, hX, hT⟩ | hT⟩ := h.signed v s b hb e _ u hu hv
    · exact Or.inr ⟨u, t, ht, X, hX, hT⟩
    · rcases root t u with h0 | ⟨u', t', ht', X, hX, hX'⟩
      · exact Or.inl (le_bot_iff.1 (h0 ▸ hT))
      · exact Or.inr ⟨u', t', ht'.trans ht, X, hX, hT.trans hX'⟩
  have one : ∀ {s C T}, r.Uncontested P s C → (T = ⊥ ∨ ∃ u, ∃ t < s, ∃ X ∈ r.locks P u t, T ≤ X) → OneChain C T := by
    rintro s C T hC (rfl | ⟨u, t, ht, X, hX, hT⟩)
    · exact Or.inr bot_le
    · exact (hC u t ht X hX).elim (fun h => hf.tree _ _ _ h hT) fun h => Or.inr (hT.trans h)
  have seen : ∀ {v i s C}, i < s → (∃ x X, (x, X) ∈ r.knownVotes P.ballot v i ∧ C ≤ X) → C ∈ (K v s).chains := fun {v i s C} his ⟨x, X, hX, hC⟩ =>
    h.knows.below v s X (h.keeps v (i + 1) s his (h.knows.voted v i x X hX)) C hC
  refine ⟨fun v s => root s v, fun v i s C his hC held => ?_, fun v s C hC hv => ?_⟩
  · have hCs : C ∈ (K v s).chains := by
      rcases hC with hC | hC
      · exact seen his hC
      · refine h.knows.below v s (K v (i + 1)).root (h.keeps v (i + 1) s his ?_) C hC
        rcases h.root v (i + 1) with h2 | ⟨b, h2, e, h3⟩
        · rw [h2]; exact h.genesis v _
        · exact h.knows.below v _ b h2 _ (hf.finalize b e _ h3).2.2.1
    refine (one held (root s v)).symm.imp (fun hr => ⟨hr, ?_⟩) id
    obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ f.height (h.knows.finite v s) ⟨_, hCs⟩
    by_cases hh : f.height c ≤ f.height C + 1
    · have all : ∀ c' ∈ (K v s).chains, f.height c' ≤ f.height C + 1 := fun c' hc' => (hmax c' hc').trans hh
      by_cases hJ : ∀ J, (K v s).justified = some (f.height C, J) → J ≤ C
      · exact ⟨C, ⟨hCs, hr, Or.inr ⟨all, hJ⟩⟩, le_rfl⟩
      · push Not at hJ
        obtain ⟨J, hJ, hn⟩ := hJ
        obtain ⟨b, hb, hbJ⟩ := h.pair v s _ hJ
        obtain ⟨hJb, hhJ, hq⟩ := h.justifies b _ J hbJ
        have hCJ := (one held (signed hb hq)).resolve_right hn
        refine ⟨J, ⟨h.knows.below v s b hb J hJb, hr.trans hCJ, Or.inr ⟨fun c' hc' => hhJ ▸ all c' hc', fun J' hJ' => ?_⟩⟩, hCJ⟩
        rw [hhJ, hJ] at hJ'
        exact (Prod.mk.inj (Option.some.inj hJ')).2.ge
    · obtain ⟨T, hT, hhT, hq⟩ := hf.leave c (f.height C + 1) (by omega) (by omega)
      have hCc : C ≤ c := (one held (signed hc hq)).elim (·.trans hT) fun h3 => by
        have := h.grows _ _ h3
        omega
      exact ⟨c, ⟨hc, hr.trans hCc, Or.inl hmax⟩, hCc⟩
  · have hCs : C ∈ (K v (s + 1)).chains := seen (Nat.lt_succ_self s) hv
    have below : ∀ {T}, (T = ⊥ ∨ ∃ u, ∃ t < s + 1, ∃ X ∈ r.locks P u t, T ≤ X) → T ≤ C := by
      rintro T (rfl | ⟨u, t, ht, X, hX, hT⟩)
      · exact bot_le
      · exact hT.trans (hC u t (by omega) X hX)
    refine ⟨hCs, below (root (s + 1) v), Or.inr ⟨fun c hc => ?_, fun J hJ => ?_⟩⟩
    · by_contra hh
      obtain ⟨T, hT, hhT, hq⟩ := hf.leave c (f.height C + 1) (by omega) (by omega)
      have := h.grows _ _ (below (signed hc hq))
      omega
    · obtain ⟨b, hb, hbJ⟩ := h.pair v (s + 1) _ hJ
      exact below (signed hb (h.justifies b _ J hbJ).2.2)

theorem rootInReach : RootInReach := by
  intro V B _ _ _ f justified K P r honest hf h hoff v s
  obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ f.height (h.knows.finite v s) ⟨_, h.genesis v s⟩
  refine ⟨le_rfl, ?_⟩
  suffices hle : (K v s).root ≤ c from ⟨c, ⟨hc, hle, Or.inl hmax⟩, hle⟩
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

theorem framedReads : FramedReads := by
  intro V B _ _ size rank Φ Λ b r P hc ht hf h law
  have rootOne : ∀ {v s C}, r.Uncontested P s C → OneChain C (Φ v s).root := by
    intro v s C hC
    rcases law.root v s with h0 | ⟨u, t, h1, X, hX, h2⟩
    · exact h0 ▸ Or.inr bot_le
    · exact (hC u t h1 X hX).elim (fun h => ht _ _ _ h h2) fun h => Or.inr (h2.trans h)
  refine ⟨⟨fun v s => (Φ v s).root, r.Uncontested P, law.root, fun _ _ h => h, fun v s R C hR hC => ?_, fun s v hv C hC held => ?_,
    fun v s L S H ⟨X, hX, hw, _⟩ Y hY => (hX.2 (Or.inr hY)).trans (walk_le hw), fun s v hv L H ⟨X, hX, hw, he⟩ C hC hCL held => ?_⟩, rfl, rfl⟩
  · by_cases hv : v ∈ r.awake s
    · rcases (h.results s v hv C).2 ⟨R, hR, hC⟩ with h1 | ⟨D, h1, -, h2⟩
      · exact Or.inr h1
      · exact Or.inl (majority_mono hc h1 h2)
    · exact absurd ((h.asleep s v hv).symm.trans hR).symm (Option.some_ne_none R)
  · exact (h.results s v hv C).1 ((rootOne held).imp id fun h => ⟨C, le_rfl, h, hC⟩)
  · obtain ⟨x, Y, hY, hCY⟩ := voter hc hC
    have hRX : (Φ v (s + 1)).root ≤ X := hX.2 (Or.inl rfl)
    have one : OneChain C X := hX.1.elim (fun h => h ▸ rootOne held) (hCL X)
    refine one.elim (·.trans (walk_le hw)) fun hle => ?_
    rcases law.stays v s (s + 1) C (Nat.lt_succ_self s) (Or.inl ⟨x, Y, Or.inr hY, hCY⟩) held with hin | hin
    · exact walk_le (walkPasses V B size rank _ _ s _ X C H hc ht (hf v _) hle hC
        (fun D h1 h2 => cross_between hin (hRX.trans h1.le) h2) hw he).2
    · exact (hin.trans hRX).trans (walk_le hw)

theorem framedAgree : FramedAgree := by
  intro V B _ _ _ size rank Φ Λ b r P hc fin hf h law q hqf hqc s hs hl v hv w hw S al hall Has h0 h0' hclear L L' hL hL' H ⟨X, hX, h1, h2⟩ H' ⟨X', hX', h1', h2'⟩
  have ht := h.tree
  have hS : S ⊆ r.seen v s 5 := h.keeps s v hv 4 5 (by omega)
  change ReflTransGen (byScore _ _ _ _ _ _).Step X' H' at h1'
  change (byScore _ _ _ _ _ _).children H' = ∅ at h2'
  rw [← al.byScore] at h1' h2'
  rw [hqf] at h0 h0'
  -- what all voters vote for has a majority
  have maj : ∀ {C}, (r.outcome P).AllVoteFor s C → Has C := by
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
  have hMl : ∀ u, ∀ t ≤ s, ∀ Y ∈ r.locks P u t, Y ≤ M := fun u t h3 Y hY => top (maj (hl u t (by omega) Y hY))
  obtain ⟨x, Y, hY, hMY, hx⟩ := supporter hc hM
  have hXM : X ≤ M := top (hX.1.elim (fun h => h ▸ h0) (hL X))
  have hXM' : X' ≤ M := top (hX'.1.elim (fun h => h ▸ h0') (hL' X'))
  -- from `M` on, each block with a vote is a place to stop
  have stop : ∀ {D}, M ≤ D → (∃ x Y, (x, Y) ∈ S ∧ D ≤ Y ∧ x ∉ votedTwice S) → D ∈ (Φ v (s + 1)).stop ∧ D ∈ (Φ w (s + 1)).stop := fun hD ⟨x, Y, hY, hDY, hx⟩ =>
    ⟨law.free v s _ (fun u t h3 Z hZ => (hMl u t h3 Z hZ).trans hD) ⟨x, Y, Or.inl (hS hY), hDY⟩,
      law.free w s _ (fun u t h3 Z hZ => (hMl u t h3 Z hZ).trans hD) ⟨x, Y, Or.inr ((al.2 x hx Y).1 hY), hDY⟩⟩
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

theorem framedHeads : FramedHeads := by
  intro V B _ _ size rank L locks s votes hr hf hroot hfit IsHead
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
    obtain ⟨H, h1, h2, -, -⟩ := walkEnds B (byScore size rank L.cross L.stop s votes) X hf hr (start hX) way
    exact ⟨H, X, hX, h1, h2⟩
  · obtain ⟨H', h1, h2, h3, -⟩ := walkEnds B (byScore size rank L.cross L.stop s votes) X hf hr (start hX) way
    exact ends_unique hw h1 he h2 (fun _ _ => rfl) (fun _ _ _ => Iff.rfl) ▸ h3

theorem limitsMove : LimitsMove := by
  intro V B _ _ size rank Λ Φ b r hc
  refine ⟨fun h v s S L => ⟨highestUpTo_le _ _, (h v s S L).2⟩, ?_, fun hr law hK v s C hC hall hu L hL => ?_⟩
  · rintro v s S _ ⟨_, ⟨L, _, rfl⟩, rfl⟩
    exact (highestUpTo_stays (stays := fun C => C ∈ (Φ v (s + 1)).cross ∧ C ≤ (Λ.moves v s S L).block ∨ C ≤ (Φ v (s + 1)).root)
      (Or.inr bot_le) L.block).imp (·.1) id
  · refine (highestUpTo_eq ?_).trans hL
    rw [hL, hK v s C hC hall hu L hL]
    suffices h : (Φ v (s + 1)).Fits C from h.imp (⟨·, le_rfl⟩) id
    obtain ⟨i, hi, R, hR, hCR⟩ := hC
    refine law.stays v i (s + 1) C (by omega) ?_ hu
    have hv : v ∈ r.awake i := by
      by_contra hv
      exact Option.some_ne_none R (hR.symm.trans (hr.asleep i v hv))
    rcases (hr.results i v hv C).2 ⟨R, hR, hCR⟩ with h | ⟨D, hD, -, hm⟩
    · exact Or.inr h
    · obtain ⟨x, Y, hY, hDY⟩ := voter hc hm
      exact Or.inl ⟨x, Y, Or.inl (hr.keeps i v hv 2 5 (by omega) hY), hD.trans hDY⟩

theorem limitsWork : LimitsWork := ⟨fromFinality, rootInReach, framedReads, framedAgree, framedHeads, limitsMove⟩

end Consensus.Layers.Framed
end
