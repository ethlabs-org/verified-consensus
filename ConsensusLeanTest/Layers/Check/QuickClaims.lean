module
public import ConsensusLeanTest.Layers.Check.QuickOutage

public section

/-! # Optimistic confirmation: there is always a head, and all claims together

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}
set_option quotPrecheck false
local notation "P" => goldilocks k c committee rank Φ dom q
local notation "Λ" => (Locks.within Φ (Today.locks count committee k c))
local notation "Λ₀" => (Locks.within Φ (none (V := V) (B := B)))

/-- A lock that a node also moves for other reasons goes no higher than where its limits alone move it. -/
theorem pull_mono {l : Limits B} (ht : Tree B) (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) {L L' : Lock B} : (l.pull L L').block ≤ (l.pull L L).block := by
  have h1 : (l.pull L L').block ≤ L.block := pull_le.1
  have h2 := highestUpTo_stays (stays := fun C => C ∈ l.cross ∧ C ≤ L'.block ∨ C ≤ l.root) (Or.inr bot_le) L.block
  obtain ⟨X, hX⟩ := greatest (S := {C | C ≤ L.block ∧ (C ∈ l.cross ∧ C ≤ L.block ∨ C ≤ l.root)}) ((fin L.block).subset fun _ h => h.1) ⟨⊥, bot_le, Or.inr bot_le⟩ fun X hX Y hY => ht _ _ _ hX.1 hY.1
  have e : (l.pull L L).block = X := by
    change highestUpTo _ _ = X
    unfold highestUpTo
    rw [dite_eq_left ⟨X, hX⟩]
    exact IsGreatest.unique (Exists.choose_spec (⟨X, hX⟩ : ∃ C, IsGreatest {C | C ≤ L.block ∧ (C ∈ l.cross ∧ C ≤ L.block ∨ C ≤ l.root)} C)) hX
  rw [e]
  exact hX.2 ⟨h1, h2.imp (fun h => ⟨h.1, h1⟩) id⟩

namespace Given
variable (G : Given k c committee rank Φ dom q r)
include G

/-- **The locks of a node are on one chain**, in any run. -/
theorem holds_one (v : V) : ∀ s, ∀ X ∈ (P).holds r v s, ∀ Y ∈ (P).holds r v s, OneChain X Y := by
  classical
  have ht := G.chain.tree
  have low := beside_lowers (k := k) (c := c) (committee := committee) (r := r) (Φ := Φ) (q := q) v
  intro s
  induction s with
  | zero =>
    rintro _ ⟨L, hL | hL, rfl⟩
    · exact hL.elim
    · exact (G.rule.start v 2 ▸ hL : L ∈ (∅ : Set _)).elim
  | succ s ih =>
    set H₀ := (q.beside Λ Λ₀ v (q.diary v (r.diary twoProposals v))).next v (q.diary v (r.diary twoProposals v)) s (q.held Λ Λ₀ twoProposals r v s)
    set own := (q.storing Λ₀).next v (q.diary v (r.diary twoProposals v)) s (q v s 2)
    have old : ∀ {M}, M ∈ H₀ ∪ own → ∃ X ∈ (P).holds r v s, M.block ≤ X := by
      rintro M (hM | hM)
      · obtain ⟨M', hM', h, -⟩ := next_from low M hM; exact ⟨_, ⟨M', Or.inl hM', rfl⟩, h⟩
      · obtain ⟨M', hM', h, -⟩ := next_from (storing_lowers none_lowers) M hM; exact ⟨_, ⟨M', Or.inr hM', rfl⟩, h⟩
    -- a lock after the count is an old one, or a new one that comes with a result
    have cases' : ∀ L ∈ q.held Λ Λ₀ twoProposals r v (s + 1), (∃ M ∈ H₀ ∪ own, L.block ≤ M.block ∧ (r.result v s ≠ Option.none → L.block ≤ ((Λ).trims v s M).block)) ∨
        ∃ R N, r.result v s = some R ∧ L.block ≤ N ∧ N ≤ R ∧ (∀ M ∈ H₀ ∪ own, OneChain N ((Λ).trims v s M).block) ∧ ∀ E ∈ q v (s + 1) 2, OneChain N E.block := by
      rintro L ⟨hL, hl⟩
      have new : ∀ N ∈ {L ∈ Lock.backTo (fun X => ∀ E ∈ (Λ).trims v s '' H₀ ∪ (Λ₀).trims v s '' own ∪ q v (s + 1) 2, OneChain X E.block) '' (Λ).writes s (fun i _ => r.notes v i) ((Λ).trims v s '' H₀) | L.block ≠ ⊥}, s + 2 ≤ N.last → ∀ Y ≤ N.block,
          ∃ R N, r.result v s = some R ∧ Y ≤ N ∧ N ≤ R ∧ (∀ M ∈ H₀ ∪ own, OneChain N ((Λ).trims v s M).block) ∧ ∀ E ∈ q v (s + 1) 2, OneChain N E.block := by
        rintro _ ⟨⟨N, hN, rfl⟩, -⟩ h1 Y hY
        have h2 := backTo_le (B := B) (fun X => ∀ E ∈ (Λ).trims v s '' H₀ ∪ (Λ₀).trims v s '' own ∪ q v (s + 1) 2, OneChain X E.block) N
        obtain ⟨R, hR, hNR⟩ := (Today.today_sound (Φ := Φ)).rests _ _ _ N hN (by have := h2.2; omega)
        have h3 := highestUpTo_stays (stays := fun X => ∀ E ∈ (Λ).trims v s '' H₀ ∪ (Λ₀).trims v s '' own ∪ q v (s + 1) 2, OneChain X E.block) (fun _ _ => Or.inl bot_le) N.block
        exact ⟨R, _, hR, hY, h2.1.trans hNR, fun M hM => h3 _ (Or.inl (hM.imp (fun h => ⟨M, h, rfl⟩) fun h => ⟨M, h, rfl⟩)), fun E hE => h3 E (Or.inr hE)⟩
      unfold Locks.stored at hL
      split at hL
      · rename_i h0
        rcases hL with hL | hL | hL
        · exact Or.inl ⟨L, Or.inl hL, le_rfl, fun h => absurd h0 h⟩
        · exact Or.inl ⟨L, Or.inr hL, le_rfl, fun h => absurd h0 h⟩
        · exact Or.inr (new L hL hl _ le_rfl)
      · obtain ⟨M, hM, rfl⟩ := hL
        have h1 := low.2 v s M
        rcases hM with hM | hM | hM
        · exact Or.inl ⟨M, Or.inl hM, h1.1, fun _ => le_rfl⟩
        · exact Or.inl ⟨M, Or.inr hM, h1.1, fun _ => le_rfl⟩
        · exact Or.inr (new M hM (le_trans hl h1.2.le) _ h1.1)
    have h1 : ∀ L ∈ q.held Λ Λ₀ twoProposals r v (s + 1), ∀ M ∈ q.held Λ Λ₀ twoProposals r v (s + 1), OneChain L.block M.block := by
      intro L hL M hM
      rcases cases' L hL with ⟨L', hL', a, a'⟩ | ⟨R, N, hR, a, a', a'', -⟩ <;> rcases cases' M hM with ⟨M', hM', b, b'⟩ | ⟨R', N', hR', b, b', b'', -⟩
      · obtain ⟨X, hX, h1⟩ := old hL'
        obtain ⟨Y, hY, h2⟩ := old hM'
        exact one_down ht (ih X hX Y hY) (a.trans h1) (b.trans h2)
      · exact (one_down ht (b'' L' hL') b (a' (by rw [hR']; exact Option.some_ne_none _))).symm
      · exact one_down ht (a'' M' hM') a (b' (by rw [hR]; exact Option.some_ne_none _))
      · obtain rfl := Option.some.inj (hR.symm.trans hR')
        exact ht _ _ _ (a.trans a') (b.trans b')
    -- an optimistic lock of the next slot
    have h2 : ∀ E ∈ q v (s + 1) 2, ∀ L ∈ q.held Λ Λ₀ twoProposals r v (s + 1), OneChain E.block L.block := by
      intro E hE L hL
      obtain ⟨-, -, -, -, may⟩ := G.rule.may v s 2 (Or.inr rfl) E hE
      rw [ite_eq_right (by decide)] at may
      have hset : (q.diary v (r.diary twoProposals v)).settles s := Or.inr ⟨E, hE⟩
      rcases cases' L hL with ⟨M, hM, a, -⟩ | ⟨R, N, hR, a, -, -, a'⟩
      · refine one_down ht (?_ : OneChain E.block M.block) le_rfl a
        rcases hM with hM | hM
        · replace hM : M ∈ (if (q.diary v (r.diary twoProposals v)).settles s then _ else _ : Set (Lock B)) := hM
          rw [ite_eq_left hset] at hM
          obtain ⟨M', hM', rfl⟩ := hM
          refine may _ (Or.inl ?_)
          change (if (q v (s + 1) 2).Nonempty then _ else _) ∈ _
          rw [ite_eq_left ⟨E, hE⟩]
          exact ⟨_, ⟨M', hM', rfl⟩, rfl⟩
        · replace hM : M ∈ (if (q.diary v (r.diary twoProposals v)).settles s then _ else _ : Set (Lock B)) := hM
          rw [ite_eq_left hset] at hM
          obtain ⟨M', hM', rfl⟩ := hM
          refine may _ (Or.inr ?_)
          change (if (q v (s + 1) 2).Nonempty then _ else _) ∈ _
          rw [ite_eq_left ⟨E, hE⟩]
          exact ⟨_, ⟨M', hM', rfl⟩, rfl⟩
      · exact (one_down ht (a' E hE) a le_rfl).symm
    rintro _ ⟨L, hL | hL, rfl⟩ _ ⟨M, hM | hM, rfl⟩
    · exact h1 L hL M hM
    · exact (h2 M hM L hL).symm
    · exact h2 L hL M hM
    · exact (G.rule.may v s 2 (Or.inr rfl) L hL).2.2.2.1 M hM

/-- And so are those that bind a vote, whatever votes the node uses. -/
theorem binds_one (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) (v : V) (s : Nat) (S : Look V B) : ∀ X ∈ (P).binds r v s S, ∀ Y ∈ (P).binds r v s S, OneChain X Y := by
  have ht := G.chain.tree
  -- a lock from before, or an early one of the next slot
  have cases' : ∀ X ∈ (P).binds r v s S, (∃ Y ∈ (P).holds r v s, X ≤ Y) ∧ (S.time = 4 * s + 5 → ∀ E ∈ q v (s + 1) 1, OneChain E.block X) ∨ ∃ E ∈ q v (s + 1) 1, X ≤ E.block ∧ S.time = 4 * s + 5 := by
    have early : S.time = 4 * s + 5 → ∀ E ∈ q v (s + 1) 1, ∀ M ∈ q.held Λ Λ₀ twoProposals r v s ∪ q v s 2, OneChain E.block ((Λ₀).moves v s S M).block := by
      intro hS E hE M hM
      obtain ⟨-, -, -, -, may⟩ := G.rule.may v s 1 (Or.inl rfl) E hE
      rw [ite_eq_left rfl] at may
      have h := may _ ⟨M, hM, rfl⟩
      change OneChain E.block ((Φ v (4 * s + 5)).pull M M).block at h
      change OneChain E.block ((Φ v S.time).pull M M).block
      rwa [hS]
    rintro _ ⟨_, ⟨L, hL, rfl⟩ | ⟨L, hL | ⟨hL, hS⟩, rfl⟩, rfl⟩
    · refine Or.inl ⟨⟨_, ⟨L, Or.inl hL, rfl⟩, (Today.today_lowers.1 _ _ _ _).1⟩, fun hS E hE => one_down ht (early hS E hE L (Or.inl hL)) le_rfl ?_⟩
      exact pull_mono ht fin
    · exact Or.inl ⟨⟨_, ⟨L, Or.inr hL, rfl⟩, (none_lowers.1 _ _ _ _).1⟩, fun hS E hE => early hS E hE L (Or.inr hL)⟩
    · exact Or.inr ⟨L, hL, (none_lowers.1 _ _ _ _).1, hS⟩
  intro X hX Y hY
  rcases cases' X hX with ⟨⟨X', hX', a⟩, a'⟩ | ⟨E, hE, a, hS⟩ <;> rcases cases' Y hY with ⟨⟨Y', hY', b⟩, b'⟩ | ⟨F, hF, b, hS'⟩
  · exact one_down ht (G.holds_one v s X' hX' Y' hY') a b
  · exact (one_down ht (a' hS' F hF) b le_rfl).symm
  · exact one_down ht (b' hS E hE) a le_rfl
  · exact one_down ht ((G.rule.may v s 1 (Or.inl rfl) E hE).2.2.2.1 F hF) a b

theorem binds_finite (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) (v : V) (s : Nat) (S : Look V B) : ((P).binds r v s S).Finite := by
  have h1 : ∀ j, {X | Fixed q r j X}.Finite := fun j => by
    have h2 : {X | r.Found j X}.Finite := by
      refine (Set.finite_iUnion (f := fun u : V => {X | ∃ R, r.result u j = some R ∧ X ≤ R}) fun u => ?_).subset fun X ⟨u, hu⟩ => Set.mem_iUnion.2 ⟨u, hu⟩
      rcases r.result u j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    refine (h2.union (Set.finite_iUnion fun u : V => G.knows.finite u (4 * j + 2))).subset fun X hX => hX.imp id fun hX => ?_
    obtain ⟨n, rfl⟩ := G.start hX
    obtain ⟨u, L, hL, h⟩ := hX
    obtain ⟨-, -, ⟨t, -, -, h3⟩, -⟩ := G.rule.may u n 2 (Or.inr rfl) L hL
    obtain ⟨x, Y, hY, hLY⟩ : (backers (r.look u (n + 1) 2 t) L.block).Nonempty := by
      by_contra hn
      unfold ThreeQuarters at h3
      rw [Set.not_nonempty_iff_eq_empty.1 hn, Set.empty_inter] at h3
      have h4 : 3 * (committee (n + 1)).ncard ≤ 4 * (∅ : Set V).ncard := h3
      have := G.few (n + 1)
      rw [Set.ncard_empty] at h4
      omega
    exact Set.mem_iUnion.2 ⟨u, G.knows.below u _ Y hY.2.1 X (h.trans hLY)⟩
  refine ((Set.finite_Iio (s + 2)).biUnion fun j _ => h1 j).subset fun X hX => ?_
  rcases binds_from hX with ⟨Y, hY, h⟩ | ⟨-, E, hE, h⟩
  · have down : ∀ {j}, Fixed q r j Y → Fixed q r j X := fun hY => hY.imp (fun ⟨u, R, h1, h2⟩ => ⟨u, R, h1, h.trans h2⟩) fun ⟨u, L, h1, h2⟩ => ⟨u, L, h1, h.trans h2⟩
    rcases holds_fixed hY with ⟨j, hj, h1⟩ | h1
    · exact Set.mem_biUnion (Set.mem_Iio.2 (by omega)) (down h1)
    · exact Set.mem_biUnion (Set.mem_Iio.2 (by omega)) (down (Or.inr h1))
  · exact Set.mem_biUnion (Set.mem_Iio.2 (Nat.lt_succ_self (s + 1))) (Or.inr ⟨v, E, G.rule.grows v _ hE, h⟩)

/-- They fit the limits. -/
theorem binds_fit (v : V) (s : Nat) (S : Look V B) : ∀ X ∈ (P).binds r v s S, (Φ v S.time).Fits X := by
  rintro _ ⟨_, ⟨L, -, rfl⟩ | ⟨L, -, rfl⟩, rfl⟩ <;> exact pull_fits
end Given
end

/-- A lock that counted for finality before the vote of slot `s` is one of an earlier slot. At the count before it can also be an optimistic one of slot `s`. -/
theorem quick_old {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B} {s t : Nat} {T : B} :
    let P := goldilocks k c committee rank Φ dom q
    Old (q.locked P r) t T → (t ≤ 4 * s + 1 → ∃ u, ∃ i < s, ∃ X ∈ P.holds r u i, T ≤ X) ∧
      (t ≤ 4 * s + 2 → (∃ u, ∃ i < s, ∃ X ∈ P.holds r u i, T ≤ X) ∨ ∃ w, ∃ L ∈ q w s 2, T ≤ L.block) := by
  rintro P ⟨t', h1, w, ⟨h2, X, hX, h3⟩ | ⟨h2, L, hL, h3⟩⟩
  · exact ⟨fun h => ⟨w, _, by omega, X, hX, h3⟩, fun h => Or.inl ⟨w, _, by omega, X, hX, h3⟩⟩
  · refine ⟨fun h => ⟨w, _, by omega, _, ⟨L, Or.inr hL, rfl⟩, h3⟩, fun h => ?_⟩
    rcases Nat.lt_or_ge ((t' - 1) / 4) s with h4 | h4
    · exact Or.inl ⟨w, _, h4, _, ⟨L, Or.inr hL, rfl⟩, h3⟩
    · rw [show (t' - 1) / 4 = s by omega] at hL
      exact Or.inr ⟨w, L, hL, h3⟩

/-- **All claims of optimistic confirmation hold.** -/
theorem claims {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : Claims V B k c := by
  intro committee rank r f justified K honest q P hr few
  set Φ := fun v t => (K v t).limits f
  have hk := hr.tied.knows
  have ht := hr.chain.tree
  have hf : ∀ v t, (Φ v t).cross.Finite := fun v t => (hk.finite v t).subset fun _ ⟨_, _, hW, hC⟩ => hk.below v t _ (hr.tied.same v t ▸ hW.1) _ hC
  obtain ⟨l0, -, l2, l3⟩ := lawAt hr.finality hr.tied hr.enough (fun w t T T' hT h => h.imp (fun ⟨h2, X, hX, h3⟩ => ⟨h2, X, hX, hT.trans h3⟩) fun ⟨h2, L, hL, h3⟩ => ⟨h2, L, hL, hT.trans h3⟩) hr.chain.stores
  -- a finalized block rests on a lock that is older by one vote, since it was justified first
  have final : ∀ v s t, t ≤ 4 * s + 2 → ∀ b ∈ r.has v t, ∀ h T, f.final b = some (h, T) → T = ⊥ ∨ ∃ u, ∃ i < s, ∃ X ∈ P.holds r u i, T ≤ X := by
    intro v s t hts b hb h T hF
    obtain ⟨u, hu, hv⟩ := honest_in (hr.finality.finalize b h T hF).2.2.2.2 hr.enough
    obtain ⟨t', h1, w, b', hb', hq⟩ := hr.finalizes v t b hb h T u hu hv
    exact (l0 w t' b' h T hb' hq).imp_right fun h2 => (quick_old h2).1 (by omega)
  have law : UntilVote Φ P r := by
    refine ⟨fun v s => ?_, fun v s t hts i hi C hC hu D hD hCD hlocks => ?_, fun v s t hts C hC hv => ?_⟩
    · rcases hr.tied.root v (4 * s + 2) with h0 | ⟨b, hb, h, hF⟩
      · exact Or.inl h0
      · exact final v s _ le_rfl b hb h _ hF
    · refine l2 v t i hi C hC (fun T hT => ?_) D hD hCD fun T hT hrT => ?_
      · obtain ⟨u, i, hi, X, hX, h1⟩ := (quick_old hT).1 hts
        exact one_down ht (hu u i hi X hX) le_rfl h1
      · obtain ⟨u, i, hi, X, hX, h1⟩ := (quick_old hT).1 hts
        exact hD X (hlocks u i hi X hX (hrT.trans h1)) T h1
    · refine l3 v t C hC fun T hT => ?_
      obtain ⟨u, i, hi, X, hX, h1⟩ := (quick_old hT).1 hts
      exact h1.trans (hv u i hi X hX)
  have late : ∀ v s, ∀ t ≤ 4 * s + 2, ∀ i ≤ t, ∀ C, C ∈ r.has v i → r.Uncontested P s C → (∀ w, ∀ L ∈ q w s 2, OneChain C L.block) → (Φ v t).Fits C := by
    intro v s t hts i hi C hC hu hq
    have := l2 v t i hi C (Or.inl hC) (fun T hT => ?_) Set.univ (fun _ _ _ _ => trivial) trivial fun _ _ _ => trivial
    · rwa [inside_univ] at this
    · rcases (quick_old hT).2 hts with ⟨u, i, hi, X, hX, h1⟩ | ⟨w, L, hL, h1⟩
      · exact one_down ht (hu u i hi X hX) le_rfl h1
      · exact one_down ht (hq w L hL) le_rfl h1
  have G : Given k c committee rank Φ r.domain q r := ⟨hr.chain, hr.quick, few, (domains V B P r hr.chain hk).1, hk, hf, law, late, hr.reaches⟩
  obtain ⟨s1, s2⟩ := G.safe
  obtain ⟨o1, o2⟩ := G.survives
  refine ⟨⟨s1, fun _ => o1, fun _ m e v s C O hsm hX n hn u t _ b hb p => ?_, fun off => ?_⟩, s2, o2, fun _ => G.quick_live⟩
  · obtain ⟨-, thr, -⟩ := G.outage O hsm hX
    intro hF
    rcases final u (n + 2) t (by omega) b hb p.1 p.2 hF with h0 | ⟨u, i, hi, X, hX, h1⟩
    · exact Or.inr (h0.le.trans bot_le)
    · exact one_down ht ((thr (n + 2) fun i a b => hn i a (by omega)).fit i hi u X hX) le_rfl h1
  have reach := rootInReach V B f justified K _ r honest hr.finality hr.tied off
  have hh := fun v s (S : Look V B) => framedHeads V B count rank (Φ v S.time) (if S.time = 4 * s + 5 then r.domain v s else Set.univ) (P.binds r v s S) s S hr.ranks (hf v _)
    (reach v _) (fun W hW => hW.2.1) (G.binds_fit v s S)
  have hH : ∀ {v s} {S : Look V B} {H}, r.Head P v s S H ↔ let L := (Φ v S.time).inside (if S.time = 4 * s + 5 then r.domain v s else Set.univ)
      (byScore count rank L.cross L.stop s S).IsEnd (insert (Φ v S.time).root (P.binds r v s S)) H := fun {v s S H} => by
    change (let L := forHead Φ r.domain v s S.time; (byScore count rank L.cross L.stop s S).IsEnd (insert L.root (P.binds r v s S)) H) ↔ _
    have e : forHead Φ r.domain v s S.time = (Φ v S.time).inside (if S.time = 4 * s + 5 then r.domain v s else Set.univ) := by
      unfold forHead; split
      · rfl
      · exact inside_univ.symm
    rw [e]
    exact Iff.rfl
  refine ⟨⟨fun fin v s S _ => ?_, fun _ hg => hg.elim (fun h => h ▸ s1) False.elim, fun _ hg => hg.elim (fun h => h ▸ G.live) False.elim, fun _ => o1⟩, fun v s S H h1 => ?_⟩
  · obtain ⟨H, h1⟩ := (hh v s S).1 (G.binds_finite fin v s S) (G.binds_one fin v s S)
    exact ⟨H, hH.2 h1⟩
  · exact ((hh v s S).2 H (hH.1 h1)).imp_right fun ⟨_, h3⟩ => ⟨trivial, h3⟩

end Consensus.Layers.Optimistic
end
