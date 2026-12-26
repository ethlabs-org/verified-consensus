module
public import ConsensusLeanTest.Layers.Check.Fast
public import ConsensusLeanTest.Layers.Check.Small
public import ConsensusLeanTest.Layers.Combined.NodeWeightsObligations
public import ConsensusLeanTest.Layers.Restart.Obligations
public import ConsensusLeanTest.Layers.ShortLocks.Glue
public import ConsensusLeanTest.Layers.TwoProposers.Obligations
public import ConsensusLeanTest.Layers.Weights.Obligations
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Finset.Nat

public section

/-! # A check of the obligations of weights, lifetimes and two proposers

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers

open Chain

theorem Weights.weightsCount : Weights.WeightsCount := fun _ _ w =>
  ⟨fun s => weight_empty (w s), fun s _ _ h => weight_mono (w s) h, fun s A A' => weight_union (w s) A A'⟩

theorem ShortLocks.shorterWorks : ShortLocks.ShorterWorks := by
  intro V B _ ρ k l hk h
  have snd : ∀ m, m ≤ k → l ≤ m → (ρ.upTo l).Sound m := by
    intro m hm hl
    refine ⟨?_, ?_, ?_⟩
    · rintro j n H _ ⟨L, hL, rfl⟩
      exact (min_le_right _ _).trans (by omega)
    · rintro j n H _ ⟨L, hL, rfl⟩ hj
      exact h.rests j n H L hL (hj.trans (min_le_left _ _))
    · rintro ht j n H hH _ ⟨L, hL, rfl⟩ M hM hj
      exact h.fits ht j n H (fun M hM => let ⟨i, a, b, c⟩ := hH M hM; ⟨i, a, by omega, c⟩) L hL M hM hj
  refine ⟨snd l hk le_rfl, snd k le_rfl hk, ?_, ?_⟩
  · intro m hm hc j n H X hX
    obtain ⟨L, hL, hb, hl⟩ := hc j n H X hX
    exact ⟨_, ⟨L, hL, rfl⟩, hb, le_min (by omega) le_rfl⟩
  · rintro hr j n H _ ⟨L, hL, rfl⟩ hj
    obtain ⟨h1, h2⟩ := hr j n H L hL (hj.trans (min_le_left _ _))
    exact ⟨by omega, fun i a b => h2 i a (by omega)⟩

theorem TwoProposers.twoProposalsOk : TwoProposers.TwoProposals := by
  intro V B _ _
  refine ⟨⟨fun _ _ _ _ h => h.ge, fun s v S H X hS h => ?_, fun _ _ S _ hQ => hQ.superset rfl, fun s v Q => ?_⟩, fun s p v H Q X h1 h2 => ?_⟩
  · rcases h with ⟨Q, hQ, rfl, rfl⟩ | ⟨_, rfl⟩
    · exact (hS Q hQ).le
    · exact le_rfl
  · ext x; simp [twoProposals]
  · rcases h2 with ⟨Q', h, _, rfl⟩ | ⟨h, _⟩
    · rw [Set.mem_singleton_iff.1 h]
    · exact absurd h1 (h Q rfl)

namespace Node
variable {V B : Type} [SemilatticeInf B] [OrderBot B]

theorem le_common {X : B} : ∀ {L : List B}, L ≠ [] → (X ≤ common L ↔ ∀ R ∈ L, X ≤ R)
  | [], h => absurd rfl h
  | [R], _ => by simp [common]
  | R :: R' :: L, _ => by
    rw [common, le_inf_iff, le_common (L := R' :: L) (by simp)]
    · simp
    · simp

/-- What the keeper holds after the slots before `i`: each result of the last `k` slots before the
last step, and each lock that still binds. -/
structure Kept (k l : Nat) (n : Nat → Note V B) (i : Nat) (st : SlowState B) : Prop where
  sorted : (st.results.map (·.1)).Pairwise (· > ·)
  sound : ∀ x ∈ st.results, x.1 < i ∧ (n x.1).result = some x.2
  full : ∀ j R, j < i → (n j).result = some R → i ≤ j + k → (∀ j', j < j' → j' < i → (n j').result ≠ none) → (j, R) ∈ st.results
  locks : ∀ x ∈ st.locks, x.1 < i ∧ k ≤ x.1 + 1 ∧ ∀ X, X ≤ x.2 ↔ ∀ j, x.1 < j + k → j ≤ x.1 → ∃ R, (n j).result = some R ∧ X ≤ R
  held : ∀ j, j < i → i ≤ j + l → k ≤ j + 1 → (∀ j', j < j' + k → j' ≤ j → ∃ R, (n j').result = some R) →
    ∃ x ∈ st.locks, x.1 = j

/-- A strictly falling list of `k` numbers in a window of `k` numbers has them all. -/
theorem all_mem {k j : Nat} {L : List Nat} (hs : L.Pairwise (· > ·)) (hw : ∀ x ∈ L, x ≤ j ∧ j < x + k) (hl : L.length = k) :
    k ≤ j + 1 ∧ ∀ i, j < i + k → i ≤ j → i ∈ L := by
  have hn : L.Nodup := hs.imp fun h => Nat.ne_of_gt h
  have hsub : L.toFinset ⊆ Finset.Icc (j + 1 - k) j := fun x hx => by
    have := hw x (List.mem_toFinset.1 hx)
    exact Finset.mem_Icc.2 (by omega)
  have hc : L.toFinset.card = k := (List.toFinset_card_of_nodup hn).trans hl
  have hcard := Finset.card_le_card hsub
  rw [hc, Nat.card_Icc] at hcard
  have heq : L.toFinset = Finset.Icc (j + 1 - k) j := Finset.eq_of_subset_of_card_le hsub (by rw [hc, Nat.card_Icc]; omega)
  exact ⟨by omega, fun i h1 h2 => List.mem_toFinset.1 (heq ▸ Finset.mem_Icc.2 (by omega))⟩

/-- A falling list that contains a window of `k` numbers, and nothing else, has length `k`. -/
theorem length_eq {k j : Nat} {L : List Nat} (hs : L.Pairwise (· > ·)) (hw : ∀ x ∈ L, x ≤ j ∧ j < x + k)
    (hk : k ≤ j + 1) (ha : ∀ i, j < i + k → i ≤ j → i ∈ L) : L.length = k := by
  have hn : L.Nodup := hs.imp fun h => Nat.ne_of_gt h
  have heq : L.toFinset = Finset.Icc (j + 1 - k) j := by
    ext x
    rw [List.mem_toFinset, Finset.mem_Icc]
    exact ⟨fun h => by have := hw x h; omega, fun h => ha x (by omega) h.2⟩
  rw [← List.toFinset_card_of_nodup hn, heq, Nat.card_Icc]
  omega

theorem kept (k l : Nat) (D : Diary V B) (turn : Nat → Turn) (hon : ∀ i, turn i ≠ .counts → (D.notes i).result = none) (_ : l ≤ k) (hk : 1 ≤ k) :
    ∀ i, Kept k l D.notes i ((shortKeeper k l).after D turn i) := by
  intro i
  induction i with
  | zero => exact ⟨List.Pairwise.nil, by simp [Keeper.after, shortKeeper], by omega, by simp [Keeper.after, shortKeeper], by omega⟩
  | succ i ih =>
    rw [Keeper.after]
    -- a slot that the node does not count: the results may be lost, and the locks stay
    have skip : turn i ≠ .counts → ∀ st' : SlowState B, st'.locks = ((shortKeeper k l).after D turn i).locks →
        (st'.results = ((shortKeeper k l).after D turn i).results ∨ st'.results = []) → Kept k l D.notes (i + 1) st' := by
      intro ho st' hl hr
      have h0 := hon i ho
      refine ⟨?_, fun x hx => ?_, fun j R h1 h2 h3 h4 => ?_,
        fun x hx => ⟨(ih.locks x (hl ▸ hx)).1.trans (Nat.lt_succ_self i), (ih.locks x (hl ▸ hx)).2⟩, fun j h1 h2 h3 h4 => ?_⟩
      · rcases hr with hr | hr <;> rw [hr]
        · exact ih.sorted
        · exact List.Pairwise.nil
      · rcases hr with hr | hr <;> rw [hr] at hx
        · exact ⟨(ih.sound x hx).1.trans (Nat.lt_succ_self i), (ih.sound x hx).2⟩
        · exact absurd hx (by simp)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
        · exact absurd h0 (h4 i h (Nat.lt_succ_self i))
        · rw [h0] at h2; exact absurd h2 (by simp)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
        · rw [hl]; exact ih.held j h (by omega) h3 h4
        · obtain ⟨R, hR⟩ := h4 j (by omega) le_rfl
          rw [h0] at hR; exact absurd hR (by simp)
    cases ho : turn i with
    | restarts => exact skip (by simp [ho]) _ rfl (Or.inr rfl)
    | sleeps => exact skip (by simp [ho]) _ rfl (Or.inl rfl)
    | counts =>
      dsimp only
      set st := (shortKeeper k l).after D turn i with hst
      set res : List (Nat × B) := ((D.notes i).result.toList.map fun R => (i, R)) ++ st.results.filter (fun x => i < x.1 + k) with hres
      set old : List (Nat × B) := st.locks.filter (fun x => i < x.1 + l) with hold
      have hstep : (shortKeeper k l).step st i (D.used i) (D.notes i) = ⟨res, if res.length = k then (i, common (res.map (·.2))) :: old else old⟩ := rfl
      have mres : ∀ x, x ∈ res ↔ (x.1 = i ∧ (D.notes i).result = some x.2) ∨ (x ∈ st.results ∧ i < x.1 + k) := by
        rintro ⟨j, R⟩
        simp only [hres, List.mem_append, List.mem_map, List.mem_filter, Option.mem_toList, Prod.mk.injEq, decide_eq_true_eq]
        constructor
        · rintro (⟨R', h, rfl, rfl⟩ | h)
          · exact Or.inl ⟨rfl, h⟩
          · exact Or.inr h
        · rintro (⟨rfl, h⟩ | h)
          · exact Or.inl ⟨R, h, rfl, rfl⟩
          · exact Or.inr h
      have sound : ∀ x ∈ res, x.1 < i + 1 ∧ (D.notes x.1).result = some x.2 := fun x hx => by
        rcases (mres x).1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by omega, h1 ▸ h2⟩
        · exact ⟨(ih.sound x h1).1.trans (Nat.lt_succ_self i), (ih.sound x h1).2⟩
      have full : ∀ j R, j < i + 1 → (D.notes j).result = some R → i + 1 ≤ j + k → (∀ j', j < j' → j' < i + 1 → (D.notes j').result ≠ none) → (j, R) ∈ res := fun j R h1 h2 h3 h4 => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
        · exact (mres _).2 (Or.inr ⟨ih.full j R h h2 (by omega) fun j' a b => h4 j' a (by omega), by simpa using h3⟩)
        · exact (mres _).2 (Or.inl ⟨rfl, h2⟩)
      have sorted : (res.map (·.1)).Pairwise (· > ·) := by
        rw [hres, List.map_append, List.pairwise_append]
        refine ⟨?_, (ih.sorted.sublist (List.Sublist.map _ List.filter_sublist)), ?_⟩
        · cases (D.notes i).result <;> simp
        · intro a ha b hb
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
          obtain ⟨R, _, rfl⟩ := List.mem_map.1 hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
          exact (ih.sound y (List.mem_of_mem_filter hy)).1
      rw [hstep]
      have oldmem : ∀ x, x ∈ old ↔ x ∈ st.locks ∧ i < x.1 + l := fun x => by simp [hold]
      have oldok : ∀ x ∈ old, x.1 < i + 1 ∧ k ≤ x.1 + 1 ∧ ∀ X, X ≤ x.2 ↔ ∀ j, x.1 < j + k → j ≤ x.1 → ∃ R, (D.notes j).result = some R ∧ X ≤ R :=
        fun x hx => have h := ih.locks x ((oldmem x).1 hx).1; ⟨h.1.trans (Nat.lt_succ_self i), h.2⟩
      have win : ∀ x ∈ res.map (·.1), x ≤ i ∧ i < x + k := fun a ha => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        rcases (mres x).1 hx with ⟨h1, _⟩ | ⟨h1, h2⟩
        · omega
        · exact ⟨(ih.sound x h1).1.le, h2⟩
      refine ⟨sorted, sound, full, fun x hx => ?_, fun j h1 h2 h3 h4 => ?_⟩
      · change x ∈ (if res.length = k then (i, common (res.map (·.2))) :: old else old) at hx
        split at hx
        · rename_i hlen
          rcases List.mem_cons.1 hx with rfl | hx
          · obtain ⟨a1, a2⟩ := all_mem sorted win (by simpa using hlen)
            have hne : res.map (·.2) ≠ [] := fun h => by
              have := congrArg List.length h
              simp only [List.length_map, List.length_nil] at this
              omega
            refine ⟨Nat.lt_succ_self i, a1, fun X => (le_common hne).trans ⟨fun h j h1 h2 => ?_, fun h R hR => ?_⟩⟩
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (a2 j h1 h2)
              exact ⟨y.2, (sound y hy).2, h _ (List.mem_map_of_mem hy)⟩
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hR
              have h1 := win y.1 (List.mem_map_of_mem hy)
              obtain ⟨R', hR', hX⟩ := h y.1 h1.2 h1.1
              exact Option.some.inj ((sound y hy).2.symm.trans hR') ▸ hX
          · exact oldok x hx
        · exact oldok x hx
      · change ∃ x ∈ (if res.length = k then (i, common (res.map (·.2))) :: old else old), x.1 = j
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
        · obtain ⟨x, hx, rfl⟩ := ih.held j h (by omega) h3 h4
          have := (oldmem x).2 ⟨hx, by omega⟩
          split
          · exact ⟨x, List.mem_cons_of_mem _ this, rfl⟩
          · exact ⟨x, this, rfl⟩
        · have hlen : res.length = k := by
            have := length_eq sorted win h3 (fun j' a b => by
              obtain ⟨R, hR⟩ := h4 j' a b
              exact List.mem_map_of_mem (full j' R (by omega) hR (by omega) fun j'' c d => by
                obtain ⟨R', hR'⟩ := h4 j'' (by omega) (by omega)
                rw [hR']; exact Option.some_ne_none R'))
            simpa using this
          rw [ite_eq_left hlen]
          exact ⟨_, List.mem_cons_self, rfl⟩

theorem kept_binds {k l : Nat} (hl : l ≤ k) {X : B} {n : Nat → Note V B} {s i : Nat} {st : SlowState B} (H : Kept k l n i st) (h1 : s ≤ i) (h2 : i ≤ s + 1) :
    (∃ x ∈ st.locks, x.1 < s ∧ s < x.1 + l ∧ X ≤ x.2) ↔ ∃ j < s, ∃ L ∈ (slowLocks (V := V) k).upTo l j (fun i _ => n i) ∅, s < L.last ∧ L.block = X := by
  constructor
  · rintro ⟨x, hx, h3, h4, hX⟩
    obtain ⟨h5, h6, h7⟩ := H.locks x hx
    refine ⟨x.1, h3, _, ⟨⟨"slow", X, x.1 + k⟩, ⟨rfl, ⟨h6, fun i a b => (h7 X).1 hX i b a⟩, rfl⟩, rfl⟩, ?_, rfl⟩
    exact lt_min (by change s < x.1 + k; omega) h4
  · rintro ⟨j, h3, _, ⟨L, ⟨_, hw, hl⟩, rfl⟩, h4, rfl⟩
    have h4 := lt_min_iff.1 h4
    obtain ⟨x, hx, rfl⟩ := H.held j (by omega) (by omega) hw.1 (fun j' a b => let ⟨R, hR, _⟩ := hw.2 j' b a; ⟨R, hR⟩)
    exact ⟨x, hx, h3, h4.2, ((H.locks x hx).2.2 _).2 fun i a b => hw.2 i b a⟩

theorem shortKept : NodeWeights.ShortKept := by
  intro V B _ _ k l hk v D turn _ hon s
  have key : ∀ i, s ≤ i → i ≤ s + 1 → ∀ votes, (shortKeeper k l).binds ((shortKeeper k l).after D turn i) s votes =
      Lock.block '' ({ writes := (slowLocks k).upTo l } : Locks V B).moved v s votes (({ writes := (slowLocks k).upTo l } : Locks V B).held v D s) := by
    intro i h1 h2 votes
    ext X
    refine Iff.trans ?_ (binds_still fun _ _ _ => rfl).symm
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · obtain rfl : l = 0 := by omega
      exact ⟨fun ⟨x, _, h3, h4, _⟩ => by omega, fun ⟨j, h3, _, ⟨L, _, rfl⟩, h4, _⟩ => by have h4 := lt_min_iff.1 h4; omega⟩
    · exact kept_binds hk (kept k l D turn hon hk hk1 i) h1 h2
  exact ⟨key s le_rfl (by omega), fun _ => (key (s + 1) (by omega) le_rfl (D.used s)).trans (congrArg _ (Set.image_id' _).symm)⟩

theorem slowKept : Restart.SlowKept := by
  intro V B _ _ k v D turn h1 hon s
  have h := shortKept V B k k le_rfl v D turn h1 hon s
  have e : ∀ votes, Lock.block '' ({ writes := (slowLocks k).upTo k } : Locks V B).moved v s votes (({ writes := (slowLocks k).upTo k } : Locks V B).held v D s) =
      Lock.block '' ({ writes := slowLocks k } : Locks V B).moved v s votes (({ writes := slowLocks k } : Locks V B).held v D s) := by
    intro votes
    ext X
    refine (binds_still fun _ _ _ => rfl).trans (Iff.trans ?_ (binds_still fun _ _ _ => rfl).symm)
    constructor
    · rintro ⟨j, h1, _, ⟨L, hL, rfl⟩, h2, rfl⟩
      exact ⟨j, h1, L, hL, (lt_min_iff.1 h2).1, rfl⟩
    · rintro ⟨j, h1, L, hL, h2, rfl⟩
      exact ⟨j, h1, _, ⟨L, hL, rfl⟩, lt_min h2 (hL.2.2 ▸ h2), rfl⟩
  refine ⟨fun votes => (h.1 votes).trans (e votes), fun hc => (h.2 hc).trans ?_⟩
  unfold Locks.left
  simp only [Set.image_id']
  exact e _
end Node

open Epbs in
theorem Epbs.payloadsGetIn : PayloadsGetIn := by
  intro V B _ _ _ onPayload k has r q pl h c hl hr g s p Q a hs hgs ho hQ hsame hrev v hv
  obtain ⟨hb, hsm⟩ := payloadBallot_ok V B onPayload has
  obtain ⟨q', p', ha⟩ := majorityReads V _ (goldilocks k has) r rfl c h
  have g0 : r.Good (goldilocks k has).toCount s := hs.1 s hs.2.1 le_rfl
  have g1 : r.Good (goldilocks k has).toCount (s + 1) := hgs (s + 1) (by omega) (by omega)
  have g2 : r.Good (goldilocks k has).toCount (s + 2) := hgs (s + 2) (by omega) le_rfl
  have L := fun t ht => locks_followed (P := goldilocks k has) (g := g) (s := t) h c pl hl hr hb ht
  have ex := exact_vote (P := goldilocks k has) h c q' hb g0 (ha s) (fun v _ => L s hs v) (plain_root p' s) (fun _ _ => p'.clear _ _) ho (hsm (s + 1) hsame)
  have some1 : (r.voters (s + 1)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt g1.majority))
  obtain ⟨x, hx⟩ := some1
  have rt : ∀ t, (r.outcome (goldilocks k has)).AllVoteFor (s + 2) ((goldilocks k has).root v t) := fun t => by rw [pl.root]; exact fun _ _ => bot_le
  have locks1 : ∀ w, ∀ X ∈ r.locks (goldilocks k has) w (s + 2), X ≤ Q.block := fun w X hX =>
    (L (s + 1) (settled_next hs g1) w X (Or.inr (Or.inl ⟨_, hX⟩)) x hx).trans (ex x hx).le
  have all1 : (r.outcome (goldilocks k has)).AllVoteFor (s + 1) Q.block := fun w hw => (ex w hw).ge
  have all2 : (r.outcome (goldilocks k has)).AllVoteFor (s + 2) ⟨a, .paid⟩ := by
    intro w hw
    have hwa := h.joined (s + 1) hw
    obtain ⟨H, hH, hp⟩ := voter_head h hw
    have hge : Q.block ≤ H := (show IsHead _ _ _ _ _ from hH).aboveMajorities _ (maj_next h c g1.toOnTime (plain_root pl _) all1 hwa) fun X hX => Or.inr (locks1 w X hX)
    have hle : H ≤ Q.block := by
      rcases (show IsHead _ _ _ _ _ from hH).isOne with rfl | hX | hm
      · exact bot_le
      · exact locks1 w H hX
      · by_contra hn
        let S := r.view (goldilocks k has).ballot w (s + 1)
        have hno : ∀ y ∈ support S.resolved S.all H, y ∉ r.voters (s + 1) := by
          rintro y ⟨⟨Y, hY, hHY⟩, -⟩ hyv
          have h4 := (genuine_of h (view_le h hwa) (view_sub hY)).2 hyv
          exact hn (hHY.trans (h4.trans (ex y hyv)).le)
        have hsub : support S.resolved S.all H ⊆ r.others (s + 1) := fun y hy => by
          obtain ⟨⟨Y, hY, -⟩, -⟩ := id hy
          exact (genuine_of h (view_le h hwa) (view_sub hY)).1.resolve_left (hno y hy)
        have hsub' : r.voters (s + 1) ∪ support S.resolved S.all H ⊆ heard S.all := Set.union_subset (fun y hy =>
          ⟨_, Or.inl (h.keeps (s + 1) 3 (by omega) w (h.before _ 3 5 (by omega) hwa) 2 (by omega) (g1.arrive y hy w (h.before _ 2 5 (by omega) hwa)))⟩) fun y ⟨⟨Y, hY, _⟩, _⟩ => ⟨Y, view_sub hY⟩
        have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
        have h2 := Set.ncard_le_ncard hsub' (Set.toFinite _)
        rw [Set.ncard_union_eq (Set.disjoint_right.2 hno) (Set.toFinite _) (Set.toFinite _)] at h2
        have h3 : (r.others (s + 1)).ncard < (r.voters (s + 1)).ncard := g1.majority
        have h5 : (heard S.all).ncard < 2 * (support S.resolved S.all H).ncard := hm
        omega
    obtain rfl : H = ⟨a, .open⟩ := (hle.antisymm hge).trans hQ
    have hw : withPayload (has (s + 2) w) (⟨a, .open⟩ : Place onPayload) = ⟨a, .paid⟩ := (ite_eq_left rfl).trans (congrArg (Place.mk a) (ite_eq_left (hrev w)))
    rcases hp with ⟨Q', hS, hQ', hX⟩ | ⟨-, hX⟩
    · change _ ≤ r.vote (s + 2) w
      have : Q'.parent < Q'.block := (h.onParent (s + 2) w Q' (hS.superset rfl).1).1
      rw [hX, ← hw, ← hQ']
      exact this.le
    · exact (hX.trans hw).ge
  have hv2 := h.before (s + 2) 2 6 (by omega) hv
  refine ⟨in_output h c q g2.toOnTime all2 (pl.clear _ _) (Or.inr ((pl.root _ _).le.trans bot_le)) hv, fun X hX => ?_⟩
  exact c.one (s + 2) (r.look v (s + 2) 2 (4 * (s + 2) + 6)) _ _ look_sub (c.all (s + 2) _ g2.toOnTime all2 v hv2 _ (by omega) (rt _) v 2 _ _ le_rfl (backed_of le_rfl))
    (c.all (s + 2) _ g2.toOnTime (L (s + 2) (settled_next (settled_next hs g1) g2) v X (Or.inr (Or.inr hX))) v hv2 _ (by omega) (rt _) v 2 _ _ le_rfl (backed_of le_rfl))

end Consensus.Layers
end
