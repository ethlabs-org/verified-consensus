module
import Mathlib.Data.Set.Finite.Lattice
public import ConsensusLeanTest.Layers.Modules.Restart.Glue
public import ConsensusLeanTest.Layers.Modules.Checks.Chain
public import ConsensusLeanTest.Layers.Modules.Checks.Heads
public import ConsensusLeanTest.Layers.Modules.Checks.Restarts

public section

/-! # Throwaway proofs of obligations: the program of a node

They show that the obligations hold as stated. Not tidied, and not part of the design. -/

set_option linter.all false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Consensus.Layers.Modules.Node
variable {V B : Type} [PartialOrder B] [OrderBot B] {c : Code V B}

theorem wake_eq (r : Net V B) (v : V) (n : Nat) (h : v ∈ r.up n) : (r.state c v n).wake (n + 1) = r.state c v n := by
  unfold State.wake; exact if_pos ((inv (c := c) r v n).1 h).1

theorem state_succ (r : Net V B) (v : V) (n : Nat) (h : v ∈ r.up (n + 1)) : r.state c v (n + 1) = (r.state c v n).step c (n + 1) (r.inbox v (n + 1)) := by
  rw [Net.state, if_pos h]

theorem step_votes (st : State V B) (n : Nat) (inbox : Set (Msg V B)) :
    (st.step c n inbox).votes = {x | n / 4 ≤ x.slot + 1 ∧ (x ∈ (st.wake n).votes ∨ .vote x.voter x.slot x.block ∈ inbox ∧ 4 * x.slot + x.delay = n)} ∧
    (st.step c n inbox).proposals = {P | n % 4 ≠ 0 ∧ P ∈ (st.wake n).proposals ∨ .propose (n / 4) P ∈ inbox} := by
  unfold State.step; simp only; split <;> exact ⟨rfl, rfl⟩

theorem votes_sound (r : Net V B) (v : V) : ∀ n, (∀ x ∈ (r.state c v n).votes, .vote x.voter x.slot x.block ∈ r.inbox v (4 * x.slot + x.delay) ∧ 4 * x.slot + x.delay ≤ n) ∧
    ∀ P ∈ (r.state c v n).proposals, ∃ m s, .propose s P ∈ r.inbox v m := by
  classical
  have key : ∀ (st : State V B) n, (∀ x ∈ st.votes, .vote x.voter x.slot x.block ∈ r.inbox v (4 * x.slot + x.delay) ∧ 4 * x.slot + x.delay ≤ n) →
      (∀ P ∈ st.proposals, ∃ m s, .propose s P ∈ r.inbox v m) →
      (∀ x ∈ (st.step c n (r.inbox v n)).votes, .vote x.voter x.slot x.block ∈ r.inbox v (4 * x.slot + x.delay) ∧ 4 * x.slot + x.delay ≤ n) ∧
      ∀ P ∈ (st.step c n (r.inbox v n)).proposals, ∃ m s, .propose s P ∈ r.inbox v m := by
    intro st n h1 h2
    obtain ⟨e1, e2⟩ := step_votes (c := c) st n (r.inbox v n)
    rw [e1, e2]
    have w1 : (st.wake n).votes ⊆ st.votes := by unfold State.wake; split; exact subset_rfl; exact Set.empty_subset _
    have w2 : (st.wake n).proposals ⊆ st.proposals := by unfold State.wake; split; exact subset_rfl; exact Set.empty_subset _
    refine ⟨?_, ?_⟩
    · rintro x ⟨-, hx | ⟨hx, e⟩⟩
      · exact h1 x (w1 hx)
      · exact ⟨e.symm ▸ hx, e.le⟩
    · rintro P (⟨-, hP⟩ | hP)
      · exact h2 P (w2 hP)
      · exact ⟨_, _, hP⟩
  intro n
  induction n with
  | zero =>
    rw [Net.state]; split
    · exact key _ 0 (fun x hx => hx.elim) fun x hx => hx.elim
    · exact ⟨fun x hx => hx.elim, fun x hx => hx.elim⟩
  | succ n ih =>
    rw [Net.state]; split
    · exact key _ (n + 1) (fun x hx => ⟨(ih.1 x hx).1, (ih.1 x hx).2.trans (by omega)⟩) ih.2
    · exact ⟨fun x hx => ⟨(ih.1 x hx).1, (ih.1 x hx).2.trans (by omega)⟩, ih.2⟩

/-- a node that is awake since the start of slot s has all votes of s -/
theorem votes_all (r : Net V B) (v : V) (s : Nat) (x : Stored V B) (hx : x.slot = s) : ∀ e ≤ 7, (∀ n, 4 * s ≤ n → n ≤ 4 * s + e → v ∈ r.up n) →
    (x ∈ (r.state c v (4 * s + e)).votes ↔ .vote x.voter s x.block ∈ r.inbox v (4 * s + x.delay) ∧ x.delay ≤ e) := by
  subst hx
  intro e he hup
  refine ⟨fun h => let ⟨a, b⟩ := (votes_sound r v _).1 x h; ⟨a, by omega⟩, ?_⟩
  rintro ⟨h1, h2⟩
  induction e with
  | zero =>
    have hd : x.delay = 0 := by omega
    have hv := hup (4 * x.slot) le_rfl (by omega)
    have : ∃ st, r.state c v (4 * x.slot) = State.step st c (4 * x.slot) (r.inbox v (4 * x.slot)) := by
      cases h : 4 * x.slot with
      | zero => exact ⟨start, by rw [Net.state, if_pos (h ▸ hv)]⟩
      | succ m => exact ⟨_, state_succ r v m (h ▸ hv)⟩
    obtain ⟨st, e⟩ := this
    rw [Nat.add_zero, e, (step_votes _ _ _).1]
    exact ⟨by omega, Or.inr ⟨by rw [hd] at h1; exact h1, by omega⟩⟩
  | succ e ih =>
    have hv := hup (4 * x.slot + e + 1) (by omega) (by omega)
    have hv' := hup (4 * x.slot + e) (by omega) (by omega)
    rw [← Nat.add_assoc, state_succ r v _ hv, (step_votes _ _ _).1, wake_eq r v _ hv']
    refine ⟨by omega, ?_⟩
    rcases Nat.lt_or_ge e x.delay with h | h
    · exact Or.inr ⟨by rw [show 4 * x.slot + e + 1 = 4 * x.slot + x.delay by omega]; exact h1, by omega⟩
    · exact Or.inl (ih (by omega) (fun n a b => hup n a (by omega)) h)

theorem by_iff (r : Net V B) (v : V) (s d e : Nat) (he : e ≤ 7) (hd : d ≤ e) (hup : ∀ n, 4 * s ≤ n → n ≤ 4 * s + e → v ∈ r.up n) (x : V) (X : B) :
    (x, X) ∈ (r.state c v (4 * s + e)).votesBy s d ↔ ∃ i ≤ d, .vote x s X ∈ r.inbox v (4 * s + i) := by
  constructor
  · rintro ⟨y, hy, hs, hd', e'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact ⟨y.delay, hd', ((votes_all r v s y hs e he hup).1 hy).1⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨x, s, X, i⟩, (votes_all r v s ⟨x, s, X, i⟩ rfl e he hup).2 ⟨h, hi.trans hd⟩, rfl, hi, rfl⟩

theorem seen_iff (r : Net V B) (v : V) (s d : Nat) (hd : d ≤ 6) (hv : v ∈ r.awake s) (x : V) (X : B) :
    (x, X) ∈ (r.chain c).seen v s d ↔ ∃ i ≤ d, .vote x s X ∈ r.inbox v (4 * s + i) := by
  change (x, X) ∈ (r.state c v (4 * s + min d 6)).votesBy s d ↔ _
  rw [Nat.min_eq_left hd]
  exact by_iff r v s d d (by omega) le_rfl (fun n a b => hv n a (by omega)) x X

theorem props (r : Net V B) (v : V) (s : Nat) (h0 : v ∈ r.up (4 * s)) (h1 : v ∈ r.up (4 * s + 1)) (P : Proposal V B) :
    P ∈ (r.state c v (4 * s + 1)).proposals ↔ ∃ n, 4 * s ≤ n ∧ n ≤ 4 * s + 1 ∧ .propose s P ∈ r.inbox v n := by
  have e0 : ∀ P, P ∈ (r.state c v (4 * s)).proposals ↔ .propose s P ∈ r.inbox v (4 * s) := by
    intro P
    have : ∃ st, r.state c v (4 * s) = State.step st c (4 * s) (r.inbox v (4 * s)) := by
      cases h : 4 * s with
      | zero => exact ⟨start, by rw [Net.state, if_pos (h ▸ h0)]⟩
      | succ m => exact ⟨_, state_succ r v m (h ▸ h0)⟩
    obtain ⟨st, e⟩ := this
    rw [e, (step_votes _ _ _).2, show 4 * s / 4 = s by omega]
    exact ⟨fun h => h.resolve_left fun h => h.1 (by omega), Or.inr⟩
  rw [state_succ r v _ h1, (step_votes _ _ _).2, wake_eq r v _ h0, show (4 * s + 1) / 4 = s by omega]
  constructor
  · rintro (⟨-, h⟩ | h)
    · exact ⟨4 * s, le_rfl, by omega, (e0 P).1 h⟩
    · exact ⟨_, by omega, le_rfl, h⟩
  · rintro ⟨n, a, b, h⟩
    rcases Nat.lt_or_ge (4 * s) n with h' | h'
    · obtain rfl : n = 4 * s + 1 := by omega
      exact Or.inr h
    · obtain rfl : n = 4 * s := by omega
      exact Or.inl ⟨by omega, (e0 P).2 h⟩

theorem o_good : GoodSlots := by
  intro V B _ _ _ c r hr s hs
  refine ⟨⟨fun x hx v hv => ?_, fun v hv w hw d h1 h2 => ?_, hs.majority⟩, fun p hp v hv => ?_⟩
  · rw [seen_iff r v s 2 (by omega) hv]
    obtain ⟨n, h1, h2⟩ := hs.votes x hx v hv
    have h3 := (hr.votes v n x s _ h2).1
    exact ⟨n - 4 * s, by omega, by rw [show 4 * s + (n - 4 * s) = n by omega]; exact h2⟩
  · rintro ⟨x, X⟩ hx
    obtain ⟨i, h3, h4⟩ := (seen_iff r v s d (by omega) hv x X).1 hx
    obtain ⟨n, h5, h6, h7⟩ := hs.relay v hv w hw d h1 h2 x X ⟨_, by omega, by omega, h4⟩
    exact (seen_iff r w s (d + 1) (by omega) hw x X).2 ⟨n - 4 * s, by omega, by rw [show 4 * s + (n - 4 * s) = n by omega]; exact h7⟩
  · change (r.state c v (4 * (s + 1) + 1)).proposal = _
    have e : (r.state c v (4 * (s + 1) + 1)).proposals = {r.proposal c s p} := by
      ext P
      rw [props r v (s + 1) (hv _ (by omega) (by omega)) (hv _ (by omega) (by omega))]
      exact hs.proposal p hp v hv P
    have h : ∃ P, (r.state c v (4 * (s + 1) + 1)).proposals = {P} := ⟨_, e⟩
    unfold State.proposal
    rw [dif_pos h]
    exact congrArg some (Set.singleton_injective (h.choose_spec.symm.trans e))

/-! the rules -/

theorem highest_iff {p : B → Prop} (tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b) (fin : {X | p X}.Finite)
    (down : ∀ X Y, X ≤ Y → p Y → p X) (ch : ∀ X Y, p X → p Y → OneChain X Y) (C : B) : p C ↔ ∃ R, highest p = some R ∧ C ≤ R := by
  unfold highest
  constructor
  · intro hC
    obtain ⟨R, hR⟩ := fin.exists_maximal ⟨C, hC⟩
    have ex : ∃ X, p X ∧ ∀ Y, p Y → Y ≤ X := ⟨R, hR.1, fun Y hY => (ch Y R hY hR.1).elim id fun h => hR.2 hY h⟩
    exact ⟨_, dif_pos ex, ex.choose_spec.2 C hC⟩
  · rintro ⟨R, h1, h2⟩
    split at h1
    · next h => obtain rfl := Option.some.inj h1; exact down _ _ h2 h.choose_spec.1
    · cases h1

theorem le5 (r : Net V B) (v : V) : ∀ n, ∀ x ∈ (r.state c v n).results, 4 * x.1 + 6 ≤ n := by
    intro n
    have key : ∀ (st : State V B) n, (∀ x ∈ st.results, 4 * x.1 + 6 ≤ n) → ∀ x ∈ (st.step c n (r.inbox v n)).results, 4 * x.1 + 6 ≤ n := by
      intro st n h x hx
      obtain ⟨R, h1, -, -⟩ := step_mem (c := c) st n (r.inbox v n)
      have w : ∀ x ∈ (st.wake n).results, 4 * x.1 + 6 ≤ n := by
        intro x hx; unfold State.wake at hx; split at hx
        · exact h x hx
        · simp [Memory.restart] at hx
      rw [h1] at hx
      split at hx
      · next hc =>
        unfold Memory.record at hx
        simp only [List.mem_append, List.mem_filter] at hx
        rcases hx with hx | hx
        · cases R <;> simp at hx; subst hx; simp only; omega
        · exact w x hx.1
      · exact w x hx
    induction n with
    | zero => rw [Net.state]; split
              · exact key _ 0 (by simp [start])
              · simp [start]
    | succ n ih => rw [Net.state]; split
                   · exact key _ _ fun x hx => (ih x hx).trans (by omega)
                   · exact fun x hx => (ih x hx).trans (by omega)

theorem keys (r : Net V B) (v : V) (s : Nat) (hv : v ∉ r.awake s) : (r.state c v (4 * s + 6)).result s = none := by
  have sub : ∀ x ∈ (r.state c v (4 * s + 5 + 1)).results, x ∈ (r.state c v (4 * s + 5)).results := by
    classical
    intro x hx
    by_cases h : v ∈ r.up (4 * s + 5 + 1)
    · obtain ⟨R, h1, -, h3⟩ := step_mem (c := c) (r.state c v (4 * s + 5)) (4 * s + 5 + 1) (r.inbox v (4 * s + 5 + 1))
      rw [state_succ r v _ h, h1, if_neg] at hx
      · unfold State.wake at hx; split at hx
        · exact hx
        · simp [Memory.restart] at hx
      · rintro ⟨-, -, h4⟩
        exact not_ends r v s hv ⟨h, by rw [state_succ r v _ h, h3]; exact h4⟩
    · rw [Net.state, if_neg h] at hx; exact hx
  cases h : (r.state c v (4 * s + 6)).result s with
  | none => rfl
  | some R => exact absurd (le5 r v _ _ (sub _ (find_key _ s R h))) (by simp only; omega)

theorem ends' (r : Net V B) (v : V) (j : Nat) (hj : v ∈ r.awake j) :
    (r.state c v (4 * j + 6)).toMemory = (r.state c v (4 * j + 5)).toMemory.record c j
      (highest (Majority (c.size j) ((r.state c v (4 * j + 6)).votesBy j 2) ((r.state c v (4 * j + 6)).votesBy j 6))) := by
  classical
  obtain ⟨a1, a2, a3, a4, a5⟩ := (inv (c := c) r v (4 * j + 5)).1 (hj _ (by omega) (by omega))
  have hs : (r.state c v (4 * j + 5)).since ≤ 4 * j := by
    by_contra hn
    rcases a4 with h | h
    · omega
    · exact h (hj _ (by omega) (by omega))
  have w := wake_eq (c := c) r v (4 * j + 5) (hj _ (by omega) (by omega))
  have e := state_succ (c := c) r v (4 * j + 5) (hj _ (by omega) (by omega))
  change r.state c v (4 * j + 6) = _ at e
  rw [e]
  unfold State.step
  simp only
  rw [if_pos ⟨by omega, by omega, by rw [w]; omega⟩, show (4 * j + 5 + 1) / 4 - 1 = j by omega, w]
  rfl


theorem bound_eq (r : Net V B) (v : V) (s n : Nat) (hv : v ∈ r.awake s) (hn : n = 4 * s + 4 ∨ n = 4 * s + 5) (X : B) :
    (r.state c v n).Bound c (s + 1) X ↔ (r.state c v (4 * s + 6)).Bound c (s + 1) X := by
  have h5 : (r.state c v n).locks = (r.state c v (4 * s + 5)).locks := by
    rcases hn with rfl | rfl
    · exact (quiet r v (4 * s + 4) (Or.inl (by omega))).1.symm
    · rfl
  unfold Memory.Bound
  rw [h5, congrArg Memory.locks (ends' r v s hv)]
  unfold Memory.record
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨x, h1, h2, h3, h4⟩
    exact ⟨x, Or.inr ⟨h1, h4⟩, h2, h3, h4⟩
  · rintro ⟨x, h1 | h1, h2, h3, h4⟩
    · exfalso
      simp only [Option.mem_toList, Option.map_eq_some_iff] at h1
      obtain ⟨a, -, rfl⟩ := h1
      simp only at h3; omega
    · exact ⟨x, h1.1, h2, h3, h4⟩

theorem locked_iff (r : Net V B) (v : V) (s : Nat) (hv : v ∈ r.awake s) (X : B) :
    (r.chain c).Locked v (s + 1) X ↔ ∃ Y, (r.state c v (4 * s + 6)).Bound c (s + 1) Y ∧ X ≤ Y := by
  have e := o_sameLocks V B c r s v hv
  refine ⟨fun ⟨j, h1, ⟨Y, h2, h3⟩, h4⟩ => ⟨Y, ⟨(j, Y), e ▸ h2, rfl, h1, h4⟩, h3⟩, ?_⟩
  rintro ⟨Y, ⟨⟨j, Y'⟩, h1, rfl, h2, h3⟩, h4⟩
  exact ⟨j, h2, ⟨Y', by rw [e] at h1; exact h1, h4⟩, h3⟩

theorem head_ok [Finite V] {D : Design V B} (hD : ∀ s, Measure (D.size s)) (h1 : 2 ≤ c.life) (h2 : c.life ≤ c.keep)
    (himp : c.Implements D) (hb : D.locks.Backed c.life) (hs : D.locks.Shrinks) (hf : D.locks.Fits c.life) (hk : D.locks.Rooted c.keep)
    (r : Net V B) (hr : r.Valid c) (v : V) (s n : Nat) (hv : v ∈ r.awake s) (hn : n = 4 * s + 4 ∨ n = 4 * s + 5) (votes : Votes V B) :
    c.restarting.head (r.chain c) v s votes ((r.state c v n).head c s votes) := by
  let q : Run V B := { r.chain c with locks := D.locks (r.chain c) }
  have hl : ∀ X, (r.chain c).Locked v (s + 1) X ↔ q.Locked v (s + 1) X := fun X => exists_congr fun j => and_congr_right fun hj =>
    Set.ext_iff.1 (o_remembers V B c D (by omega) himp hb hk (r.chain c) (fun s v hv => keys r v s hv) v j (s + 1) hj) X
  obtain ⟨H, hH⟩ := o_head V B D.size D.locks c.life hD hb hs hf hr.tree hr.finite q
    (fun v j => (himp.locks _ v j).trans (himp.locks q v j).symm) v s votes
  have hsz : c.restarting.size = D.size := (congrArg Design.size himp.simple).symm
  have hH : c.restarting.head (r.chain c) v s votes H := ⟨fun X hX => hH.1 X ((hl X).1 hX), fun C hC hX => hH.2 C (hsz ▸ hC) fun X h => hX X ((hl X).2 h),
    hH.3.imp_right fun h => h.imp (hl H).2 fun h => (show c.size = D.size from hsz) ▸ h⟩
  have hB : ∀ X, (r.state c v n).Bound c (s + 1) X → (r.chain c).Locked v (s + 1) X := fun X hX =>
    (locked_iff r v s hv X).2 ⟨X, (bound_eq r v s n hv hn X).1 hX, le_rfl⟩
  have hB' : ∀ X, (r.chain c).Locked v (s + 1) X → ∃ Y, (r.state c v n).Bound c (s + 1) Y ∧ X ≤ Y := fun X hX =>
    let ⟨Y, a, b⟩ := (locked_iff r v s hv X).1 hX
    ⟨Y, (bound_eq r v s n hv hn Y).2 a, b⟩
  let p : B → Prop := fun H => (r.state c v n).Bound c (s + 1) H ∨ Majority (c.size s) votes votes H ∧ ∀ X, (r.state c v n).Bound c (s + 1) X → OneChain H X
  have hp : ∀ X, p X → X ≤ H := by
    rintro X (hX | ⟨hX, hc⟩)
    · exact hH.1 X (hB X hX)
    · refine hH.2 X hX fun Y hY => ?_
      obtain ⟨Z, a, b⟩ := hB' Y hY
      exact (hc Z a).elim (fun h => hr.tree _ _ _ h b) fun h => Or.inr (b.trans h)
  suffices e : (r.state c v n).head c s votes = H by rw [e]; exact hH
  change (highest p).getD ⊥ = H
  have hpH : H = ⊥ ∨ p H := by
    rcases hH.3 with h | h | h
    · exact Or.inl h
    · obtain ⟨Y, a, b⟩ := hB' H h
      have : H = Y := le_antisymm b (hH.1 Y (hB Y a))
      exact Or.inr (Or.inl (this ▸ a))
    · exact Or.inr (Or.inr ⟨h, fun X hX => Or.inr (hH.1 X (hB X hX))⟩)
  unfold highest
  split
  · next h =>
    refine le_antisymm (hp _ h.choose_spec.1) ?_
    rcases hpH with h' | h'
    · rw [h']; exact bot_le
    · exact h.choose_spec.2 H h'
  · next h =>
    rcases hpH with h' | h'
    · exact h'.symm
    · exact absurd ⟨H, h', hp⟩ h

theorem result_iff [Finite V] (hD : ∀ s, Measure (c.size s)) (r : Net V B) (hr : r.Valid c) (v : V) (s : Nat) (hv : v ∈ r.awake s) (C : B) :
    Majority (c.size s) ((r.chain c).seen v s 2) ((r.chain c).seen v s 6) C ↔ ∃ R, (r.chain c).result v s = some R ∧ C ≤ R := by
  have e2 : (r.chain c).seen v s 2 = (r.state c v (4 * s + 6)).votesBy s 2 := by
    ext ⟨x, X⟩
    rw [seen_iff r v s 2 (by omega) hv, by_iff r v s 2 6 (by omega) (by omega) hv]
  have e6 : (r.chain c).seen v s 6 = (r.state c v (4 * s + 6)).votesBy s 6 := rfl
  have sub : (r.chain c).seen v s 2 ⊆ (r.chain c).seen v s 6 := by
    rintro ⟨x, X⟩ h
    rw [seen_iff r v s _ (by omega) hv] at h ⊢
    exact let ⟨i, a, b⟩ := h; ⟨i, by omega, b⟩
  have res : (r.chain c).result v s = highest (Majority (c.size s) ((r.chain c).seen v s 2) ((r.chain c).seen v s 6)) := by
    rw [e2, e6]
    change (r.state c v (4 * s + 6)).toMemory.result s = _
    have lt : ∀ x ∈ (r.state c v (4 * s + 5)).toMemory.results, x.1 < s := by
      intro x hx
      have := le5 (c := c) r v _ x hx
      omega
    rw [ends' r v s hv, record_result _ _ _ _ lt, if_pos rfl]
  rw [res]
  refine highest_iff hr.tree ?_ ?_ ?_ C
  · classical
    refine (Set.finite_iUnion (f := fun x : V => {C | x ∈ support ((r.chain c).seen v s 2) ((r.chain c).seen v s 6) C}) fun x => ?_).subset fun C hC => ?_
    · by_cases hx : ∃ X, (x, X) ∈ (r.chain c).seen v s 2
      · obtain ⟨X, hX⟩ := hx
        exact (hr.finite X).subset fun C ⟨⟨Y, hY, hCY⟩, hone⟩ => hone Y X (sub hY) (sub hX) ▸ hCY
      · exact Set.finite_empty.subset fun C ⟨⟨X, hX, _⟩, _⟩ => hx ⟨X, hX⟩
    · obtain ⟨x, hx⟩ : (support ((r.chain c).seen v s 2) ((r.chain c).seen v s 6) C).Nonempty := by
        by_contra hn
        have hC : Majority (c.size s) ((r.chain c).seen v s 2) ((r.chain c).seen v s 6) C := hC
        rw [Majority, Set.not_nonempty_iff_eq_empty.1 hn, (hD s).empty] at hC
        omega
      exact Set.mem_iUnion.2 ⟨x, hx⟩
  · intro X Y h hY
    have := (hD s).mono (support ((r.chain c).seen v s 2) ((r.chain c).seen v s 6) Y) (support ((r.chain c).seen v s 2) ((r.chain c).seen v s 6) X)
      fun x ⟨⟨Z, a, b⟩, d⟩ => ⟨⟨Z, a, h.trans b⟩, d⟩
    unfold Majority at hY ⊢; omega
  · intro X Y hX hY
    obtain ⟨Z, a, b⟩ := share (hD s) sub sub hX hY
    exact hr.tree _ _ _ a b

theorem o_follows : Follows := by
  intro V B _ _ _ c D hD h1 h2 himp hb hs hf hk r hr
  have hc : ∀ s, Measure (c.size s) := fun s => by have := hD s; rwa [himp.simple] at this
  have par : ∀ s v P, (r.proposals c).received s v = some P → P.parent < P.block := by
    intro s v P hP
    change (r.state c v (4 * s + 1)).proposal = some P at hP
    unfold State.proposal at hP
    split at hP
    · next h =>
      obtain rfl := Option.some.inj hP
      obtain ⟨m, s', hm⟩ := (votes_sound (c := c) r v (4 * s + 1)).2 h.choose ((Set.ext_iff.1 h.choose_spec _).2 (by simp))
      exact hr.proposals v m s' _ hm
    · cases hP
  have ballot : ∀ s v, (∃ P, (r.proposals c).received (s + 1) v = some P ∧ P.parent = (r.chain c).head (s + 1) v ∧ (r.chain c).vote (s + 1) v = P.block) ∨
      (∀ P, (r.proposals c).received (s + 1) v = some P → P.parent ≠ (r.chain c).head (s + 1) v) ∧ (r.chain c).vote (s + 1) v = (r.chain c).head (s + 1) v := by
    intro s v
    change (∃ P, (r.state c v (4 * (s + 1) + 1)).proposal = some P ∧ P.parent = (r.state c v (4 * (s + 1) + 1)).votingHead c s ∧ (r.state c v (4 * (s + 1) + 1)).ballot c s = P.block) ∨
      (∀ P, (r.state c v (4 * (s + 1) + 1)).proposal = some P → P.parent ≠ (r.state c v (4 * (s + 1) + 1)).votingHead c s) ∧ (r.state c v (4 * (s + 1) + 1)).ballot c s = (r.state c v (4 * (s + 1) + 1)).votingHead c s
    unfold State.ballot
    cases h : (r.state c v (4 * (s + 1) + 1)).proposal with
    | none => exact Or.inr ⟨fun P hP => absurd hP (by simp), rfl⟩
    | some P =>
      simp only
      by_cases e : P.parent = (r.state c v (4 * (s + 1) + 1)).votingHead c s
      · exact Or.inl ⟨P, rfl, e, if_pos e⟩
      · exact Or.inr ⟨fun Q hQ => by obtain rfl := Option.some.inj hQ; exact e, if_neg e⟩
  have hgen : ∀ v s d x X, (x, X) ∈ (r.chain c).seen v s d → (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote c s x) := by
    rintro v s d x X ⟨y, hy, rfl, -, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact (hr.votes v _ _ _ _ ((votes_sound (c := c) r v _).1 y hy).1).2
  refine ⟨⟨hr.tree, fun _ _ => rfl, hgen, fun s v hv d d' hd => ?_, hr.joined, fun s v hv C => result_iff hc r hr v s hv C, fun s v hv => keys r v s hv, fun _ _ => rfl, fun s v hv => ?_, fun s v hv => ?_⟩, ⟨par, fun _ _ => rfl, fun s v _ => ballot s v, fun s p P hP => ?_⟩⟩
  · rintro ⟨x, X⟩ hx
    have big : ∀ d, 6 ≤ d → (r.chain c).seen v s d = (r.chain c).seen v s 6 := by
      intro d hd
      have cs : (r.chain c).seen v s d = (r.state c v (4 * s + 6)).votesBy s d := by
        change (r.state c v (4 * s + min d 6)).votesBy s d = _; rw [Nat.min_eq_right hd]
      rw [cs]
      ext ⟨x, X⟩
      constructor
      · rintro ⟨y, hy, a, -, e⟩
        have := ((votes_sound (c := c) r v _).1 y hy).2
        exact ⟨y, hy, a, by omega, e⟩
      · rintro ⟨y, hy, a, b, e⟩
        exact ⟨y, hy, a, by omega, e⟩
    have norm : ∀ d, ∃ d₀ ≤ 6, d₀ = min d 6 ∧ (r.chain c).seen v s d = (r.chain c).seen v s d₀ := fun d => by
      rcases Nat.le_total d 6 with h | h
      · exact ⟨d, h, by omega, rfl⟩
      · exact ⟨6, le_rfl, by omega, big d h⟩
    obtain ⟨a, a1, a2, a3⟩ := norm d
    obtain ⟨b, b1, b2, b3⟩ := norm d'
    rw [a3, seen_iff r v s a a1 hv] at hx
    rw [b3, seen_iff r v s b b1 hv]
    exact let ⟨i, h1, h2⟩ := hx; ⟨i, by omega, h2⟩
  · have hv := hr.joined s hv
    have e : (r.chain c).view v s = (r.state c v (4 * s + 5)).votesBy s 3 ∪ ((r.state c v (4 * s + 5)).votesBy s 5 ∩ {x | ∃ P, (r.state c v (4 * s + 5)).proposal = some P ∧ x ∈ P.votes}) := by
      unfold Run.view
      congr 1
      ext ⟨x, X⟩
      rw [seen_iff r v s 3 (by omega) hv, by_iff r v s 3 5 (by omega) (by omega) fun n a b => hv n a (by omega)]
    rw [e]
    exact head_ok hD h1 h2 himp hb hs hf hk r hr v s (4 * s + 5) hv (Or.inr rfl) _
  · rcases ballot s v with ⟨P, a, b, d⟩ | ⟨-, d⟩
    · rw [d, ← b]; exact (par _ _ P a).le
    · exact d.ge
  · obtain ⟨p', h3, h4⟩ := Option.map_eq_some_iff.1 hP
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
    have hp := hr.leads s p' h3
    have e : (r.proposal c s p').votes = (r.chain c).seen p' s 4 := rfl
    exact ⟨hp, e, head_ok hD h1 h2 himp hb hs hf hk r hr p' s (4 * s + 4) hp (Or.inl rfl) _⟩

end Consensus.Layers.Modules.Node
