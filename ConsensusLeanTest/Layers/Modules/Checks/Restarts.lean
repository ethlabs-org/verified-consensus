module
public import ConsensusLeanTest.Layers.Modules.Restart.Obligations
public import ConsensusLeanTest.Layers.Modules.Node.Obligations

public section

/-! # Throwaway proofs of obligations: restarts, and the locks that nodes store

They show that the obligations hold as stated. Not tidied, and not part of the design. -/

set_option linter.all false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Consensus.Layers.Modules.Node
variable {V B : Type} [PartialOrder B] [OrderBot B] {c : Code V B}

theorem find_key (l : List (Nat × B)) (i : Nat) (R : B) (h : (l.find? (·.1 = i)).map Prod.snd = some R) : (i, R) ∈ l := by
  obtain ⟨⟨a, b⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some h1
  simp at this
  subst this; subst h2
  exact List.mem_of_find?_eq_some h1

theorem record_result (m : Memory B) (j i : Nat) (R? : Option B) (hm : ∀ x ∈ m.results, x.1 < j) :
    (m.record c j R?).result i = if i = j then R? else if j < i + c.keep then m.result i else none := by
  unfold Memory.record Memory.result
  simp only
  rw [List.find?_append]
  have hf : ∀ l : List (Nat × B), (∀ x ∈ l, x.1 < j) → (l.filter fun x : Nat × B => j < x.1 + c.keep).find? (·.1 = i) = if j < i + c.keep then l.find? (·.1 = i) else none := by
    intro l _
    induction l with
    | nil => simp
    | cons a l ih =>
      have ih := ih (fun x hx => by rename_i h; exact h x (List.mem_cons_of_mem _ hx))
      by_cases h1 : j < a.1 + c.keep <;> by_cases h2 : a.1 = i
      · subst h2; simp [h1]
      · simp [h1, h2, ih]
      · subst h2; simp [h1, ih]
      · simp [h1, h2, ih]
  rw [hf _ hm]
  by_cases hij : i = j
  · subst hij
    cases R? with
    | some R => simp
    | none =>
      have : m.results.find? (·.1 = i) = none := by
        rw [List.find?_eq_none]; intro x hx; have := hm x hx; simp; omega
      simp [this]
  · cases R? with
    | some R => simp [hij, Ne.symm hij]; split <;> simp_all
    | none => simp [hij]; split <;> simp_all

theorem results_le (aw : Nat → Set V) (res : V → Nat → Option B) (v : V) (s : Nat) : ∀ x ∈ (memory c aw res v s).results, x.1 ≤ s := by
  classical
  have key : ∀ (m : Memory B) j R?, (∀ x ∈ m.results, x.1 ≤ j) → ∀ x ∈ (m.record c j R?).results, x.1 ≤ j := by
    intro m j R? h x hx
    unfold Memory.record at hx
    simp only [List.mem_append, List.mem_filter] at hx
    rcases hx with hx | hx
    · cases R? <;> simp at hx; subst hx; simp
    · exact h x hx.1
  induction s with
  | zero => unfold memory; split
            · exact key _ _ _ (by simp)
            · simp
  | succ s ih =>
    unfold memory; simp only
    split
    · refine key _ _ _ fun x hx => ?_
      split at hx
      · exact (ih x hx).trans (by omega)
      · simp [Memory.restart] at hx
    · exact fun x hx => (ih x hx).trans (by omega)

open Classical in
/-- results remembered after a slot in which the node took part: a suffix of the real ones -/
theorem mem_result (aw : Nat → Set V) (res : V → Nat → Option B) (v : V) : ∀ s, v ∈ aw s → ∀ i,
    (memory c aw res v s).result i = if s < i + c.keep ∧ i ≤ s ∧ (∀ t, i ≤ t → t ≤ s → v ∈ aw t) ∨ i = s then res v i else none := by
  intro s
  induction s with
  | zero =>
    intro hv i
    unfold memory
    rw [if_pos hv, record_result _ _ _ _ (by simp)]
    by_cases h : i = 0
    · simp [h]
    · simp [h, Memory.result]
  | succ s ih =>
    intro hv i
    unfold memory
    simp only
    rw [if_pos hv]
    by_cases hs : v ∈ aw s
    · rw [if_pos hs, record_result _ _ _ _ (fun x hx => Nat.lt_succ_of_le (results_le aw res v s x hx)), ih hs i]
      by_cases h : i = s + 1
      · simp [h]
      · have e : (∀ t, i ≤ t → t ≤ s + 1 → v ∈ aw t) ↔ ∀ t, i ≤ t → t ≤ s → v ∈ aw t :=
          ⟨fun h t a b => h t a (by omega), fun h t a b => (Nat.lt_or_ge s t).elim (fun h' => (by omega : t = s + 1) ▸ hv) (h t a)⟩
        have one : i = s → ∀ t, i ≤ t → t ≤ s → v ∈ aw t := fun h t a b => (by omega : t = s) ▸ hs
        rw [if_neg h]
        by_cases h1 : s + 1 < i + c.keep
        · rw [if_pos h1]
          refine if_congr ⟨?_, ?_⟩ rfl rfl
          · rintro (⟨a, b, d⟩ | a)
            · exact Or.inl ⟨h1, by omega, e.2 d⟩
            · exact Or.inl ⟨h1, by omega, e.2 (one a)⟩
          · rintro (⟨a, b, d⟩ | a)
            · exact Or.inl ⟨by omega, by omega, e.1 d⟩
            · exact absurd a h
        · rw [if_neg h1, if_neg]
          rintro (⟨a, -⟩ | a)
          · exact h1 a
          · exact h a
    · rw [if_neg hs, record_result _ _ _ _ (by simp [Memory.restart])]
      by_cases h : i = s + 1
      · simp [h]
      · rw [if_neg h]
        have hn : ¬ ((s + 1 < i + c.keep ∧ i ≤ s + 1 ∧ ∀ t, i ≤ t → t ≤ s + 1 → v ∈ aw t) ∨ i = s + 1) := by
          rintro (⟨-, h2, h3⟩ | h2)
          · exact hs (h3 s (by omega) (by omega))
          · exact h h2
        rw [if_neg hn]
        have : (memory c aw res v s).restart.result i = none := rfl
        rw [this, ite_self]

/-- which locks are stored -/
theorem mem_locks (aw : Nat → Set V) (res : V → Nat → Option B) (v : V) (j : Nat) (Y : B) : ∀ s,
    (j, Y) ∈ (memory c aw res v s).locks ↔ j ≤ s ∧ v ∈ aw j ∧ c.lock (memory c aw res v j).result j = some Y ∧
      ∀ t, j < t → t ≤ s → v ∈ aw t → t + 1 ≤ j + c.life := by
  classical
  have recs : ∀ (m : Memory B) s R?, (j, Y) ∈ (m.record c s R?).locks ↔ (s = j ∧ c.lock (m.record c s R?).result s = some Y) ∨ (j, Y) ∈ m.locks ∧ s + 1 ≤ j + c.life := by
    intro m s R?
    have e : (m.record c s R?).result = ({ m with results := (R?.map (s, ·)).toList ++ m.results.filter fun x : Nat × B => s < x.1 + c.keep } : Memory B).result := rfl
    rw [e]
    unfold Memory.record
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    refine or_congr ?_ Iff.rfl
    cases c.lock _ s <;> simp [eq_comm]
  intro s
  induction s with
  | zero =>
    by_cases hv : v ∈ aw 0
    · have e : memory c aw res v 0 = (⟨[], []⟩ : Memory B).record c 0 (res v 0) := by rw [memory, if_pos hv]
      rw [e, recs]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨h, -⟩)
        · exact ⟨le_rfl, hv, e ▸ h, fun t a b => by omega⟩
        · simp at h
      · rintro ⟨h0, -, h, -⟩
        obtain rfl : j = 0 := by omega
        exact Or.inl ⟨rfl, e ▸ h⟩
    · have e : memory c aw res v 0 = (⟨[], []⟩ : Memory B) := by rw [memory, if_neg hv]
      rw [e]
      constructor
      · intro h; simp at h
      · rintro ⟨h0, h, -⟩
        obtain rfl : j = 0 := by omega
        exact absurd h hv
  | succ s ih =>
    by_cases hv : v ∈ aw (s + 1)
    · have e : memory c aw res v (s + 1) = (if v ∈ aw s then memory c aw res v s else (memory c aw res v s).restart).record c (s + 1) (res v (s + 1)) := by
        rw [memory, if_pos hv]
      have el : (if v ∈ aw s then memory c aw res v s else (memory c aw res v s).restart).locks = (memory c aw res v s).locks := by split <;> rfl
      rw [e, recs, el, ih]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨⟨h1, h2, h3, h4⟩, h5⟩)
        · exact ⟨le_rfl, hv, e ▸ h, fun t a b => by omega⟩
        · refine ⟨by omega, h2, h3, fun t a b hvt => ?_⟩
          rcases Nat.lt_or_ge s t with h | h
          · have e : t = s + 1 := by omega
            subst e; exact h5
          · exact h4 t a h hvt
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases hj : s + 1 = j
        · subst hj; exact Or.inl ⟨rfl, e ▸ h3⟩
        · exact Or.inr ⟨⟨by omega, h2, h3, fun t a b => h4 t a (by omega)⟩, h4 (s + 1) (by omega) le_rfl hv⟩
    · have e : memory c aw res v (s + 1) = memory c aw res v s := by rw [memory, if_neg hv]
      rw [e, ih]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨by omega, h2, h3, fun t a b hvt => (Nat.lt_or_ge s t).elim (fun h => absurd ((by omega : t = s + 1) ▸ hvt) hv) fun h => h4 t a h hvt⟩
      · rintro ⟨h1, h2, h3, h4⟩
        have : j ≠ s + 1 := fun h => hv (h ▸ h2)
        exact ⟨by omega, h2, h3, fun t a b => h4 t a (by omega)⟩

theorem o_remembers : Remembers := by
  classical
  intro V B _ _ c D hk himp hb hroot r hasleep v j s hs
  rw [himp.locks]
  -- the results that the node had when it wrote the lock of slot j, as a function
  let f : Nat → Option B := (memory c r.awake r.result v j).result
  have hf : v ∈ r.awake j → ∀ i, f i = if j < i + c.keep ∧ i ≤ j ∧ (∀ t, i ≤ t → t ≤ j → v ∈ r.awake t) ∨ i = j then r.result v i else none :=
    fun hv i => mem_result _ _ v j hv i
  have keyRoot : ∀ (g : Nat → Option B) Y, c.lock (c.recent g j) j = some Y → ∀ i, j < i + c.keep → i ≤ j → ∃ R, g i = some R := by
    intro g Y hY i h1 h2
    let q : Run V B := { r with result := fun _ => g }
    have : Y ∈ D.locks q v j j := by
      rw [himp.locks]; exact ⟨⟨Y, hY, le_rfl⟩, by omega⟩
    obtain ⟨R, h3, -⟩ := (hroot q v j j Y this).2 i h1 h2
    exact ⟨R, h3⟩
  have keep : ∀ (g : Nat → Option B) Y, c.lock (c.recent g j) j = some Y → ∃ R, g j = some R := by
    intro g Y hY
    let q : Run V B := { r with result := fun _ => g }
    have : Y ∈ D.locks q v j j := by
      rw [himp.locks]; exact ⟨⟨Y, hY, le_rfl⟩, by omega⟩
    obtain ⟨-, R, h3, -⟩ := hb q v j j Y this
    exact ⟨R, h3⟩
  have eqf : v ∈ r.awake j → f = c.recent f j := by
    intro hv
    funext i
    unfold Code.recent
    split
    · rfl
    · next h =>
      rw [hf hv, if_neg]
      rintro (h1 | rfl)
      · exact h ⟨h1.1, h1.2.1⟩
      · exact h ⟨by omega, le_rfl⟩
  -- the two locks agree
  have agree : ∀ Y, (v ∈ r.awake j ∧ c.lock f j = some Y ↔ c.lock (c.recent (r.result v) j) j = some Y) := by
    intro Y
    have same : v ∈ r.awake j → (∀ i, j < i + c.keep → i ≤ j → v ∈ r.awake i) → f = c.recent (r.result v) j := by
      intro hv hall
      rw [eqf hv]
      funext i
      unfold Code.recent
      split
      · next h => rw [hf hv, if_pos (Or.inl ⟨h.1, h.2, fun t a b => hall t (by omega) b⟩)]
      · rfl
    constructor
    · rintro ⟨hv, hY⟩
      rw [eqf hv] at hY
      have h1 := keyRoot f Y hY
      rw [← same hv, eqf hv]
      · exact hY
      · intro i a b
        obtain ⟨R, hR⟩ := h1 i a b
        rw [hf hv] at hR
        split at hR
        · by_contra hn; rw [hasleep i v hn] at hR; cases hR
        · cases hR
    · intro hY
      have h1 : ∀ i, j < i + c.keep → i ≤ j → v ∈ r.awake i := fun i a b => by
        obtain ⟨R, hR⟩ := keyRoot _ Y hY i a b
        by_contra hn; rw [hasleep i v hn] at hR; cases hR
      have hv := h1 j (by omega) le_rfl
      exact ⟨hv, by rw [same hv h1]; exact hY⟩
  ext X
  constructor
  · rintro ⟨⟨Y, hY, hXY⟩, hl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (mem_locks _ _ v j Y (s - 1)).1 hY
    exact ⟨⟨Y, (agree Y).1 ⟨h2, h3⟩, hXY⟩, hl⟩
  · rintro ⟨⟨Y, hY, hXY⟩, hl⟩
    obtain ⟨h2, h3⟩ := (agree Y).2 hY
    exact ⟨⟨Y, (mem_locks _ _ v j Y (s - 1)).2 ⟨by omega, h2, h3, fun t a b _ => by omega⟩, hXY⟩, hl⟩


/-! the stored locks -/
theorem step_mem (st : State V B) (n : Nat) (inbox : Set (Msg V B)) : ∃ R?,
    (st.step c n inbox).toMemory = (if n % 4 = 2 ∧ 6 ≤ n ∧ (st.wake n).since + 6 ≤ n then (st.wake n).toMemory.record c (n / 4 - 1) R? else (st.wake n).toMemory) ∧
    (st.step c n inbox).next = n + 1 ∧ (st.step c n inbox).since = (st.wake n).since := by
  unfold State.step
  simp only
  split
  · exact ⟨_, rfl, rfl, rfl⟩
  · exact ⟨none, rfl, rfl, rfl⟩

/-- the wake-up bookkeeping -/
@[expose] def Inv (r : Net V B) (v : V) (st : State V B) (n : Nat) : Prop :=
  (v ∈ r.up n → st.next = n + 1 ∧ st.since ≤ n ∧ (∀ t, st.since ≤ t → t ≤ n → v ∈ r.up t) ∧
    (st.since = 0 ∨ v ∉ r.up (st.since - 1)) ∧ ((∀ t ≤ n, t % 4 = 2 → t < st.since + 6) → st.results = [])) ∧
  (v ∉ r.up n → st.next ≤ n)

theorem inv (r : Net V B) (v : V) : ∀ n, Inv r v (r.state c v n) n := by
  classical
  intro n
  induction n with
  | zero =>
    unfold Net.state
    by_cases hv : v ∈ r.up 0
    · rw [if_pos hv]
      obtain ⟨R, h1, h2, h3⟩ := step_mem (c := c) (start : State V B) 0 (r.inbox v 0)
      have w : (start : State V B).wake 0 = start := by unfold State.wake; exact if_pos rfl
      rw [w] at h1 h3
      refine ⟨fun _ => ⟨h2, by rw [h3]; exact le_rfl, fun t _ b => ?_, Or.inl h3, fun _ => ?_⟩, fun h => absurd hv h⟩
      · obtain rfl : t = 0 := by omega
        exact hv
      · rw [h1, if_neg (by omega)]; rfl
    · rw [if_neg hv]
      exact ⟨fun h => absurd h hv, fun _ => le_rfl⟩
  | succ n ih =>
    unfold Net.state
    by_cases hv : v ∈ r.up (n + 1)
    · rw [if_pos hv]
      obtain ⟨R, h1, h2, h3⟩ := step_mem (c := c) (r.state c v n) (n + 1) (r.inbox v (n + 1))
      refine ⟨fun _ => ?_, fun h => absurd hv h⟩
      by_cases hn : v ∈ r.up n
      · obtain ⟨a1, a2, a3, a4, a5⟩ := ih.1 hn
        have w : (r.state c v n).wake (n + 1) = r.state c v n := by unfold State.wake; rw [if_pos a1]
        rw [w] at h1 h3
        refine ⟨h2, by omega, fun t a b => ?_, by rw [h3]; exact a4, fun h => ?_⟩
        · rcases Nat.lt_or_ge n t with h | h
          · obtain rfl : t = n + 1 := by omega
            exact hv
          · exact a3 t (by omega) h
        · rw [h1, if_neg]
          · exact a5 fun t ht h4 => h3 ▸ h t (by omega) h4
          · rintro ⟨b1, b2, b3⟩
            have := h (n + 1) le_rfl b1
            omega
      · have a1 := ih.2 hn
        have w : (r.state c v n).wake (n + 1) = ⟨(r.state c v n).restart, n + 1, n + 1, ∅, ∅⟩ := by unfold State.wake; rw [if_neg (by omega)]
        rw [w] at h1 h3
        have h3 : ((r.state c v n).step c (n + 1) (r.inbox v (n + 1))).since = n + 1 := h3
        refine ⟨h2, by omega, fun t a b => ?_, Or.inr ?_, fun h => ?_⟩
        · obtain rfl : t = n + 1 := by omega
          exact hv
        · rw [h3]; exact hn
        · rw [h1, if_neg (by rintro ⟨-, -, b3⟩; have b3 : n + 1 + 6 ≤ n + 1 := b3; omega)]
          rfl
    · rw [if_neg hv]
      refine ⟨fun h => absurd h hv, fun _ => ?_⟩
      by_cases hn : v ∈ r.up n
      · exact (ih.1 hn).1.le
      · exact (ih.2 hn).trans (by omega)

/-- a step in which no slot ends changes no lock, and no result if the node was awake before -/
theorem quiet (r : Net V B) (v : V) (n : Nat) (h : (n + 1) % 4 ≠ 2 ∨ ¬ (v ∈ r.up (n + 1) ∧ (r.state c v (n + 1)).since + 6 ≤ n + 1)) :
    (r.state c v (n + 1)).locks = (r.state c v n).locks ∧
      (v ∈ r.up n → v ∈ r.up (n + 1) → (r.state c v (n + 1)).results = (r.state c v n).results) := by
  classical
  have e : r.state c v (n + 1) = if v ∈ r.up (n + 1) then (r.state c v n).step c (n + 1) (r.inbox v (n + 1)) else r.state c v n := by
    rw [Net.state]
  by_cases hv : v ∈ r.up (n + 1)
  · rw [if_pos hv] at e
    obtain ⟨R, h1, h2, h3⟩ := step_mem (c := c) (r.state c v n) (n + 1) (r.inbox v (n + 1))
    rw [if_neg] at h1
    · rw [e, h1]
      constructor
      · unfold State.wake; split <;> rfl
      · intro hn _
        have a1 := ((inv (c := c) r v n).1 hn).1
        unfold State.wake; rw [if_pos a1]
    · rintro ⟨b1, b2, b3⟩
      rcases h with h | h
      · exact h b1
      · exact h ⟨hv, by rw [e, h3]; exact b3⟩
  · rw [if_neg hv] at e
    rw [e]
    exact ⟨rfl, fun _ h => absurd h hv⟩

theorem ends (r : Net V B) (v : V) (j : Nat) (hj : v ∈ r.awake j) : ∃ R?,
    (r.state c v (4 * j + 6)).toMemory = (r.state c v (4 * j + 5)).toMemory.record c j R? := by
  classical
  have e : r.state c v (4 * j + 5 + 1) = if v ∈ r.up (4 * j + 5 + 1) then (r.state c v (4 * j + 5)).step c (4 * j + 5 + 1) (r.inbox v (4 * j + 5 + 1)) else r.state c v (4 * j + 5) := by
    rw [Net.state]
  rw [if_pos (hj _ (by omega) (by omega))] at e
  obtain ⟨R, h1, h2, h3⟩ := step_mem (c := c) (r.state c v (4 * j + 5)) (4 * j + 5 + 1) (r.inbox v (4 * j + 5 + 1))
  obtain ⟨a1, a2, a3, a4, a5⟩ := (inv (c := c) r v (4 * j + 5)).1 (hj _ (by omega) (by omega))
  have w : (r.state c v (4 * j + 5)).wake (4 * j + 5 + 1) = r.state c v (4 * j + 5) := by unfold State.wake; rw [if_pos a1]
  rw [w] at h1
  have hs : (r.state c v (4 * j + 5)).since ≤ 4 * j := by
    by_contra hn
    rcases a4 with h | h
    · omega
    · exact h (hj _ (by omega) (by omega))
  rw [if_pos ⟨by omega, by omega, by omega⟩, show (4 * j + 5 + 1) / 4 - 1 = j by omega] at h1
  exact ⟨R, by rw [show 4 * j + 6 = 4 * j + 5 + 1 from rfl, e, h1]⟩

theorem not_ends (r : Net V B) (v : V) (j : Nat) (hj : v ∉ r.awake j) :
    ¬ (v ∈ r.up (4 * j + 5 + 1) ∧ (r.state c v (4 * j + 5 + 1)).since + 6 ≤ 4 * j + 5 + 1) := by
  rintro ⟨h1, h2⟩
  have a := ((inv (c := c) r v (4 * j + 5 + 1)).1 h1).2.2.1
  exact hj fun n h3 h4 => a n (by omega) h4

theorem all_locks (r : Net V B) (v : V) : ∀ s,
    (r.state c v (4 * s + 6)).locks = (memory c (r.chain c).awake (r.chain c).result v s).locks ∧
    (v ∈ r.awake s → (r.state c v (4 * s + 6)).results = (memory c (r.chain c).awake (r.chain c).result v s).results) := by
  classical
  -- one slot, from a state at the time before the slot ends
  have one : ∀ s (m : Memory B), v ∈ r.awake s → (∀ x ∈ m.results, x.1 < s) →
      (r.state c v (4 * s + 5)).locks = m.locks → (r.state c v (4 * s + 5)).results = m.results →
      (r.state c v (4 * s + 6)).toMemory = m.record c s ((r.chain c).result v s) := by
    intro s m hv hm h1 h2
    obtain ⟨R, hR⟩ := ends (c := c) r v s hv
    have e : (r.state c v (4 * s + 5)).toMemory = m := by
      cases hq : (r.state c v (4 * s + 5)).toMemory with
      | mk a b => cases m; simp_all
    rw [e] at hR
    have : (r.chain c).result v s = R := by
      change (r.state c v (4 * s + 6)).toMemory.result s = R
      rw [hR, record_result _ _ _ _ hm, if_pos rfl]
    rw [this, hR]
  intro s
  induction s with
  | zero =>
    have q : ∀ n < 5, (r.state c v (n + 1)).locks = (r.state c v n).locks := fun n hn => (quiet r v n (by
      rcases Nat.lt_or_ge n 1 with h | h
      · exact Or.inl (by omega)
      · by_cases h' : (n + 1) % 4 = 2
        · refine Or.inr fun ⟨_, b⟩ => by omega
        · exact Or.inl h')).1
    have l0 : (r.state c v 0).locks = [] := by
      rw [Net.state]
      split
      · obtain ⟨R, h1, -, -⟩ := step_mem (c := c) (start : State V B) 0 (r.inbox v 0)
        rw [h1, if_neg (by omega)]
        unfold State.wake; split <;> rfl
      · rfl
    have l5 : (r.state c v 5).locks = [] := by
      rw [q 4 (by omega), q 3 (by omega), q 2 (by omega), q 1 (by omega), q 0 (by omega), l0]
    by_cases hv : v ∈ r.awake 0
    · have e : memory c (r.chain c).awake (r.chain c).result v 0 = (⟨[], []⟩ : Memory B).record c 0 ((r.chain c).result v 0) := by
        rw [memory, if_pos (show v ∈ (r.chain c).awake 0 from hv)]
      have r5 : (r.state c v 5).results = [] := ((inv (c := c) r v 5).1 (hv 5 (by omega) (by omega))).2.2.2.2 fun t h1 h2 => by omega
      have := one 0 ⟨[], []⟩ hv (by simp) l5 r5
      rw [e]
      exact ⟨congrArg Memory.locks this, fun _ => congrArg Memory.results this⟩
    · have e : memory c (r.chain c).awake (r.chain c).result v 0 = (⟨[], []⟩ : Memory B) := by
        rw [memory, if_neg (show v ∉ (r.chain c).awake 0 from hv)]
      rw [e]
      exact ⟨((quiet r v 5 (Or.inr (not_ends r v 0 hv))).1).trans l5, fun h => absurd h hv⟩
  | succ s ih =>
    have q : ∀ n, 4 * s + 6 ≤ n → n < 4 * s + 9 → (r.state c v (n + 1)).locks = (r.state c v n).locks ∧
        (v ∈ r.up n → v ∈ r.up (n + 1) → (r.state c v (n + 1)).results = (r.state c v n).results) :=
      fun n h1 h2 => quiet r v n (Or.inl (by omega))
    have l9 : (r.state c v (4 * (s + 1) + 5)).locks = (memory c (r.chain c).awake (r.chain c).result v s).locks := by
      rw [show 4 * (s + 1) + 5 = 4 * s + 8 + 1 by omega, (q _ (by omega) (by omega)).1, (q (4 * s + 7) (by omega) (by omega)).1, (q (4 * s + 6) (by omega) (by omega)).1, ih.1]
    by_cases hv : v ∈ r.awake (s + 1)
    · have e : memory c (r.chain c).awake (r.chain c).result v (s + 1) = (if v ∈ (r.chain c).awake s then memory c (r.chain c).awake (r.chain c).result v s else (memory c (r.chain c).awake (r.chain c).result v s).restart).record c (s + 1) ((r.chain c).result v (s + 1)) := by
        rw [memory, if_pos (show v ∈ (r.chain c).awake (s + 1) from hv)]
      have up := fun n (h1 : 4 * (s + 1) ≤ n) (h2 : n ≤ 4 * (s + 1) + 6) => hv n h1 h2
      have := one (s + 1) (if v ∈ (r.chain c).awake s then memory c (r.chain c).awake (r.chain c).result v s else (memory c (r.chain c).awake (r.chain c).result v s).restart) hv ?_ ?_ ?_
      · rw [e]
        exact ⟨congrArg Memory.locks this, fun _ => congrArg Memory.results this⟩
      · intro x hx
        split at hx
        · exact Nat.lt_succ_of_le (results_le _ _ v s x hx)
        · simp [Memory.restart] at hx
      · rw [l9]; split <;> rfl
      · by_cases hs : v ∈ r.awake s
        · rw [if_pos (show v ∈ (r.chain c).awake s from hs), ← ih.2 hs, show 4 * (s + 1) + 5 = 4 * s + 8 + 1 by omega,
            (q _ (by omega) (by omega)).2 (up _ (by omega) (by omega)) (up _ (by omega) (by omega)),
            (q (4 * s + 7) (by omega) (by omega)).2 (up _ (by omega) (by omega)) (up _ (by omega) (by omega)),
            (q (4 * s + 6) (by omega) (by omega)).2 (up _ (by omega) (by omega)) (up _ (by omega) (by omega))]
        · rw [if_neg (show v ∉ (r.chain c).awake s from hs)]
          obtain ⟨a1, a2, a3, a4, a5⟩ := (inv (c := c) r v (4 * (s + 1) + 5)).1 (up _ (by omega) (by omega))
          refine a5 fun t h1 h2 => ?_
          by_contra hn
          refine hs fun n h3 h4 => ?_
          exact a3 n (by omega) (by omega)
    · have e : memory c (r.chain c).awake (r.chain c).result v (s + 1) = memory c (r.chain c).awake (r.chain c).result v s := by
        rw [memory, if_neg (show v ∉ (r.chain c).awake (s + 1) from hv)]
      rw [e]
      exact ⟨((quiet r v _ (Or.inr (not_ends r v (s + 1) hv))).1).trans l9, fun h => absurd h hv⟩

theorem o_sameLocks : SameLocks := fun V B _ _ c r s v _ => (all_locks r v s).1

end Consensus.Layers.Modules.Node
