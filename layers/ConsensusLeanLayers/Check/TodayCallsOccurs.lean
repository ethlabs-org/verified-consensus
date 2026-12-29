module
public import ConsensusLeanLayers.Check.TodayCallsStep

@[expose] public section

/-! # An example run of today's nodes

Not part of the design and not measured. Two honest validators, and blocks `0 < 1 < 2`.
* Slot 0: node 0 votes for genesis. Node 1 falls asleep and restarts within the second delay. It is
up at every time at which nodes act, but it takes no part in the count of slot 0.
* Slot 1: node 0 proposes block 1, takes it itself, and votes for it at once, before the first delay
is over. Both nodes confirm it and write a fast lock.
* Slot 2: node 1 votes for block 1, one delay after the slot began. Both nodes sign for block 1.
* Slot 3: block 2 comes with these votes and finalizes block 1. This moves the roots of both nodes.
After that the run ends. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.TodayCalls

open Chain Finality Framed Node

/-! ### What a node has, without its locks -/

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B}

/-- The votes, what is known, when it came, and since when the node is up. -/
abbrev Has (V B : Type) := (Nat → Set ((V × B) × Nat)) × Known B × (B → Nat) × Nat
def has (n : State P) : Has V B := (n.votes, n.known, n.came, n.since)

/-- What a call makes of it. -/
noncomputable def onCall (x : Text V B) (t : Nat) (n : Has V B) : Call V B → Has V B
  | .restart => (fun _ => ∅, n.2.1, n.2.2.1, t)
  | .block b => open Classical in if Refuses x n.2.1 ((t - 1) / 4) b then n else (n.1, learn x n.2.1 b, Function.update n.2.2.1 b t, n.2.2.2)
  | .vote s y X => open Classical in
      if (s = (t - 1) / 4 ∨ s + 1 = (t - 1) / 4) ∧ (y, X) ∉ by' (n.1 s) t ∧ y ∉ votedTwice (by' (n.1 s) t) then
        (Function.update n.1 s (insert ((y, X), t) (n.1 s)), n.2) else n

theorem has_view {n n' : State P} (h : SameView n n') : has n' = has n := by
  obtain ⟨h1, h2, h3, h4⟩ := h; unfold has; rw [h1, h2, h3, h4]
theorem has_take (t : Nat) (n : State P) (c : Call V B) : has (n.take t c) = onCall P.text t (has n) c := by
  classical
  have g : has (got t n c) = onCall P.text t (has n) c := by
    cases c with
    | restart => rfl
    | block b =>
      unfold got onCall
      dsimp only [has]
      split
      · next h => exact (ite_eq_left h).symm
      · next h => exact (has_view (confirm_view _ t)).trans (ite_eq_right h).symm
    | vote s y X =>
      unfold got onCall
      refine (has_view (confirm_view _ t)).trans ?_
      dsimp only [has]
      split
      · next h => exact (ite_eq_left h).symm
      · next h => exact (ite_eq_right h).symm
  rcases take_cases t n c with e | ⟨-, s, -, e⟩ <;> rw [e]
  · exact g
  · exact (has_view (settle_view _ s)).trans g
theorem has_foldl (t : Nat) (l : List (Call V B)) (n : State P) : has (l.foldl (State.take t) n) = l.foldl (onCall P.text t) (has n) := by
  induction l generalizing n with
  | nil => rfl
  | cons c l ih => rw [List.foldl_cons, List.foldl_cons, ih, has_take]
theorem goes_early [Fact (P.early = none)] {n : State P} {t s : Nat} (h : Goes n t s) : n.tryEarly t = n.settle s := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : t / 4 - 1 = s := by omega
  unfold State.tryEarly
  dsimp only
  rw [confirm_off, e]
  exact ite_eq_left ⟨by omega, h2, h3, h4⟩
theorem take_early [Fact (P.early = none)] {n : State P} {t s : Nat} {b : B} (hr : ¬ Refuses P.text n.known ((t - 1) / 4) b) (h : Goes (got t n (.block b)) t s) : n.take t (.block b) = (got t n (.block b)).settle s := by
  classical
  rw [← goes_early h]
  unfold State.take got
  dsimp only
  rw [confirm_off]
  split
  · next h' => exact absurd h' hr
  · rfl
theorem got_refused {n : State P} {t : Nat} {b : B} (hr : Refuses P.text n.known ((t - 1) / 4) b) : got t n (.block b) = n := by
  classical
  unfold got; dsimp only
  split
  · rfl
  · next h => exact absurd hr h
theorem has_succ (r : Run P) (v : V) (t : Nat) : has (r.state v (t + 1)) = (r.step v t).foldl (onCall P.text (t + 1)) (has (r.state v t)) := by
  rw [has_view (succ_view v t), ← has_foldl]
  unfold Run.within len; rw [List.take_length]
end

namespace Two

/-! ### The run -/

abbrev N2 := Fin 2
abbrev Bl := Fin 3

/-- The votes that block 1 lists. -/
def listed : Look N2 Bl := full {(0, 0)} 4

def text : Text N2 Bl where
  record :=
    { height := fun b => b.val + 1
      final := fun b => if b = 2 then some (2, 1) else none
      leaving := fun b => {y | 1 ≤ b ∧ y.2 = (1, 0) ∨ b = 2 ∧ y.2 = (2, 1)}
      finalizing := fun b => {y | b = 2 ∧ y.2 = (2, 1)} }
  justified b := if b = 0 then none else if b = 1 then some (1, 0) else some (2, 1)
  rank b := b.val
  slot b := if b = 0 then 0 else if b = 1 then 1 else 3
  proposal b := ⟨b, if b = 2 then 1 else 0, listed⟩

noncomputable abbrev Pr : Parts N2 Bl := goldilocks 2 2 (fun _ => Set.univ) text

def calls (v : N2) (t : Nat) : List (Call N2 Bl) :=
  if t = 2 then if v = 0 then [.vote 0 0 0] else [.vote 0 0 0, .restart]
  else if t = 5 then if v = 0 then [.vote 1 0 1] else []
  else if t = 6 then if v = 0 then [] else [.block 1, .vote 1 0 1]
  else if t = 10 then [.vote 2 1 1]
  else if t = 13 then [.block 2]
  else []

noncomputable def run : Run Pr where
  honest := Set.univ
  up _ t := t ≤ 13
  voters s := if s = 0 then {0} else if s = 1 then {0} else if s = 2 then {1} else ∅
  others _ := ∅
  vote s _ := if s = 0 then 0 else 1
  leaders s := if s = 1 then {(0, text.proposal 1)} else ∅
  own v t := if v = 0 ∧ t = 4 then some 1 else none
  signs _ t := {p | t = 3 ∧ p = (1, 0) ∨ t = 10 ∧ p = (2, 1)}
  calls := calls

theorem all_passed {S : Set (N2 × Nat × Bl)} {p : Nat × Bl} (h : ∀ v, (v, p) ∈ S) : Record.Passed (twoThirds N2 Bl) S p := by
  change 2 * Nat.card N2 ≤ 3 * ({v | (v, p) ∈ S} : Set N2).ncard
  rw [show {v | (v, p) ∈ S} = Set.univ from Set.eq_univ_of_forall h, Set.ncard_univ]
  simp

theorem valid : text.Valid where
  rules := {
    tree := fun a b c _ _ => le_total a b
    leave := by
      intro b h h1 h2
      have h2 : h < b.val + 1 := h2
      have hb3 := b.isLt
      rcases (by omega : h = 1 ∨ h = 2) with rfl | rfl
      · have hb : 1 ≤ b := by rw [Fin.le_def]; exact Nat.lt_succ_iff.1 h2
        exact ⟨0, Fin.zero_le _, rfl, all_passed fun _ => Or.inl ⟨hb, rfl⟩⟩
      · obtain rfl : b = 2 := by ext; change b.val = 2; omega
        exact ⟨1, by decide, rfl, all_passed fun _ => Or.inr ⟨rfl, rfl⟩⟩
    finalize := by
      intro b h T hf
      change (if b = 2 then some ((2, 1) : Nat × Bl) else none) = some (h, T) at hf
      split at hf
      · next hb =>
        subst hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
        exact ⟨by omega, by decide, by decide, all_passed fun _ => Or.inr ⟨rfl, rfl⟩, all_passed fun _ => ⟨rfl, rfl⟩⟩
      · cases hf }
  grows := fun a b h => Nat.succ_le_succ h
  justifies := by
    intro b h J hj
    change (if b = 0 then none else if b = 1 then some ((1, 0) : Nat × Bl) else some (2, 1)) = some (h, J) at hj
    by_cases h0 : b = 0
    · rw [ite_eq_left h0] at hj; cases hj
    rw [ite_eq_right h0] at hj
    by_cases h1 : b = 1
    · subst h1
      rw [ite_eq_left rfl] at hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hj)
      exact ⟨by decide, rfl, all_passed fun _ => Or.inl ⟨le_rfl, rfl⟩⟩
    · rw [ite_eq_right h1] at hj
      obtain rfl : b = 2 := by revert h0 h1; revert b; decide
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hj)
      exact ⟨by decide, rfl, all_passed fun _ => Or.inr ⟨rfl, rfl⟩⟩
  ranks := Fin.val_injective
  finite := fun _ => Set.toFinite _
  genesis := by
    refine ⟨Set.eq_empty_iff_forall_notMem.2 ?_, rfl⟩
    rintro y (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)
  proposes := by
    intro b hb
    refine ⟨rfl, ?_⟩
    change (if b = 2 then 1 else 0) < b
    revert hb; revert b; decide

/-! ### What the nodes have -/

/-- The steps in which node `v` gets block 1 and the vote for it. -/
def a (v : N2) : Nat := if v = 0 then 5 else 6
/-- The votes of node `v` at time `t`. -/
def votes (v : N2) (t s : Nat) : Set ((N2 × Bl) × Nat) :=
  {y | s = 0 ∧ v = 0 ∧ 2 ≤ t ∧ y = ((0, 0), 2) ∨ s = 1 ∧ a v ≤ t ∧ y = ((0, 1), a v) ∨ s = 2 ∧ 10 ≤ t ∧ y = ((1, 1), 10)}
/-- What it knows without, with block 1, and with block 2. -/
def K0 : Known Bl := ⟨{0}, 0, none⟩
def K1 : Known Bl := ⟨{0, 1}, 0, some (1, 0)⟩
def K2 : Known Bl := ⟨{0, 1, 2}, 1, some (2, 1)⟩
def came (v : N2) (t : Nat) (b : Bl) : Nat := if b = 1 ∧ a v ≤ t then a v else if b = 2 ∧ 13 ≤ t then 13 else 0
def known (v : N2) (t : Nat) : Known Bl := if t < a v then K0 else if t < 13 then K1 else K2
def H (v : N2) (t : Nat) : Has N2 Bl := (votes v t, known v t, came v t, if v = 1 ∧ 2 ≤ t then 2 else 0)

theorem learn1 : learn text K0 1 = K1 := by
  classical
  have h : (∃ p, text.justified 1 = some p ∧ (0 : Bl) ≤ p.2 ∧ ∀ q, (none : Option (Nat × Bl)) = some q → q.1 < p.1 ∨ q.1 = p.1 ∧ text.rank q.2 < text.rank p.2) :=
    ⟨(1, 0), rfl, le_rfl, fun q h => by cases h⟩
  unfold learn
  dsimp only [K0]
  rw [ite_eq_left h]
  change (⟨insert 1 {0}, 0, some (1, 0)⟩ : Known Bl) = K1
  exact congrArg (fun S => (⟨S, 0, some (1, 0)⟩ : Known Bl)) (Set.pair_comm 1 0)

theorem limits1 : (K1.limits text.record).stop = {0, 1} ∧ K1.limits text.record = ⟨0, {0, 1}⟩ := by
  have h : (K1.limits text.record).stop = {0, 1} := by
    ext b
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, le_rfl, Or.inr ⟨?_, ?_⟩⟩
        · rintro c (rfl | rfl) <;> decide
        · intro J hJ
          have hJ : some ((1, 0) : Nat × Bl) = some (1, J) := hJ
          obtain rfl := (Prod.mk.inj (Option.some.inj hJ)).2
          exact le_rfl
      · refine ⟨Or.inr rfl, by decide, Or.inl ?_⟩
        rintro c (rfl | rfl) <;> decide
  exact ⟨h, by change (⟨0, (K1.limits text.record).stop⟩ : Limits Bl) = _; rw [h]⟩

theorem learn2 : learn text K1 2 = K2 := by
  classical
  have h : (∃ p, text.justified 2 = some p ∧ (0 : Bl) ≤ p.2 ∧ ∀ q, (some (1, 0) : Option (Nat × Bl)) = some q → q.1 < p.1 ∨ q.1 = p.1 ∧ text.rank q.2 < text.rank p.2) :=
    ⟨(2, 1), rfl, by decide, fun q h => by obtain rfl := Option.some.inj h; exact Or.inl (by decide)⟩
  unfold learn
  dsimp only [K1]
  rw [ite_eq_left h, show text.record.final 2 = some (2, 1) from rfl]
  refine Eq.trans (ite_eq_left (c := (0 : Bl) < 1 ∧ (∃ q, (some (2, 1) : Option (Nat × Bl)) = some q ∧ (1 : Bl) ≤ q.2) ∧
    ∃ W ∈ (Known.limits (⟨insert 2 {0, 1}, 0, some (2, 1)⟩ : Known Bl) text.record).stop, (1 : Bl) ≤ W) ?_) (?_ : (⟨insert 2 {0, 1}, 1, some (2, 1)⟩ : Known Bl) = K2)
  swap
  · refine congrArg (fun S => (⟨S, 1, some (2, 1)⟩ : Known Bl)) (Set.ext fun b => ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · refine ⟨by decide, ⟨_, rfl, le_rfl⟩, 2, ⟨Or.inl rfl, by decide, Or.inl fun c _ => ?_⟩, by decide⟩
    revert c; decide

theorem on_vote {t s : Nat} {n : Has N2 Bl} {y : N2} {X : Bl} (h1 : s = (t - 1) / 4 ∨ s + 1 = (t - 1) / 4) (h2 : ∀ Y i, ((y, Y), i) ∉ n.1 s) :
    onCall text t n (.vote s y X) = (Function.update n.1 s (insert ((y, X), t) (n.1 s)), n.2) :=
  by
  classical
  unfold onCall; exact ite_eq_left ⟨h1, fun ⟨_, _, h⟩ => h2 _ _ h, fun ⟨_, _, ⟨_, _, h⟩, _⟩ => h2 _ _ h⟩
theorem on_block {t : Nat} {n : Has N2 Bl} {b : Bl} (h : ¬ Refuses text n.2.1 ((t - 1) / 4) b) :
    onCall text t n (.block b) = (n.1, learn text n.2.1 b, Function.update n.2.2.1 b t, n.2.2.2) := by
  classical
  unfold onCall; dsimp only
  split
  · next h' => exact absurd h' h
  · exact congrArg (fun c => (n.1, learn text n.2.1 b, c, n.2.2.2)) (by funext b'; simp only [Function.update_apply]; split <;> rfl)

/-- Getting a vote of somebody that has not voted. -/
theorem H_vote {v : N2} {t s : Nat} {n : Has N2 Bl} {y : N2} {X : Bl} (hn : n.1 = votes v t) (h1 : s = (t + 1 - 1) / 4 ∨ s + 1 = (t + 1 - 1) / 4) (h2 : ∀ Y i, ((y, Y), i) ∉ votes v t s)
    (h3 : ∀ s' z, z ∈ votes v (t + 1) s' ↔ z ∈ votes v t s' ∨ s' = s ∧ z = ((y, X), t + 1)) : onCall text (t + 1) n (.vote s y X) = (votes v (t + 1), n.2) := by
  rw [on_vote h1 (hn ▸ h2), hn]
  refine congrArg (fun V => (V, n.2)) ?_
  funext s'; ext z
  rw [h3]
  by_cases hs : s' = s
  · subst hs; rw [Function.update_self]; simp only [Set.mem_insert_iff, true_and]; tauto
  · rw [Function.update_of_ne hs]; simp [hs]

/-- Getting block 1. -/
theorem H_one {v : N2} {t : Nat} (ht : t + 1 = a v) : onCall text (t + 1) (H v t) (.block 1) = (votes v t, known v (t + 1), came v (t + 1), if v = 1 ∧ 2 ≤ t then 2 else 0) := by
  have k0 : known v t = K0 := ite_eq_left (by omega)
  have h13 : a v ≤ 6 ∧ 5 ≤ a v := by unfold a; split <;> omega
  rw [on_block]
  · change (_, learn text (known v t) 1, _, _) = _
    rw [k0, learn1]
    have k1 : known v (t + 1) = K1 := by unfold known; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have c1 : Function.update (came v t) 1 (t + 1) = came v (t + 1) := by
      funext b
      by_cases hb : b = 1
      · subst hb; rw [Function.update_self]; unfold came; rw [ite_eq_left ⟨rfl, ht.ge⟩, ht]
      · rw [Function.update_of_ne hb]; unfold came
        simp [hb, show ¬ 13 ≤ t by omega, show ¬ 13 ≤ t + 1 by omega]
    rw [k1]
    exact congrArg (fun c => (votes v t, K1, c, if v = 1 ∧ 2 ≤ t then 2 else 0)) c1
  · change ¬ Refuses text (known v t) _ 1
    rw [k0]
    rintro (h | h | h | h)
    · exact absurd (Set.mem_singleton_iff.1 h) (by decide)
    · exact h fun b hb => by change b = 0; revert hb; revert b; decide
    · exact h (by decide)
    · have h : (t + 1 - 1) / 4 < 1 := h
      omega

theorem same {v : N2} {t : Nat} (h : t + 1 ≠ 2 ∧ t + 1 ≠ a v ∧ t + 1 ≠ 10 ∧ t + 1 ≠ 13) : H v t = H v (t + 1) := by
  have e1 : votes v t = votes v (t + 1) := by
    funext s; ext y; unfold votes; simp only [Set.mem_ofPred_eq]
    rw [show 2 ≤ t ↔ 2 ≤ t + 1 by omega, show a v ≤ t ↔ a v ≤ t + 1 by omega, show 10 ≤ t ↔ 10 ≤ t + 1 by omega]
  have e2 : known v t = known v (t + 1) := by
    unfold known; simp only [show t < a v ↔ t + 1 < a v by omega, show t < 13 ↔ t + 1 < 13 by omega]
  have e3 : came v t = came v (t + 1) := by
    funext b; unfold came; simp only [show a v ≤ t ↔ a v ≤ t + 1 by omega, show 13 ≤ t ↔ 13 ≤ t + 1 by omega]
  unfold H; rw [e1, e2, e3]; simp only [show 2 ≤ t ↔ 2 ≤ t + 1 by omega]

theorem steps (v : N2) (t : Nat) : run.step v t = (if v = 0 ∧ t = 4 then [.block 1] else []) ++ calls v (t + 1) := by
  unfold Run.step run
  dsimp only
  split <;> rfl
theorem a_cases (v : N2) : v = 0 ∧ a v = 5 ∨ v = 1 ∧ a v = 6 := by revert v; decide

theorem step2 (v : N2) : (run.step v 1).foldl (onCall text 2) (H v 1) = H v 2 := by
  have av : ¬ a v ≤ 1 ∧ ¬ a v ≤ 2 := by rcases a_cases v with h | h <;> omega
  have no : ∀ Y i, (((0 : N2), Y), i) ∉ votes v 1 0 := fun Y i h => by unfold votes at h; simp at h
  have k : known v 2 = known v 1 ∧ came v 2 = came v 1 :=
    ⟨by unfold known; rw [ite_eq_left (by omega), ite_eq_left (by omega)], by funext b; unfold came; simp [av]⟩
  rw [steps]
  rcases a_cases v with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · change onCall text (1 + 1) (H 0 1) (.vote 0 0 0) = _
    rw [H_vote (v := 0) (t := 1) rfl (by decide) no fun s' z => by unfold votes; simp [av]]
    unfold H; rw [k.1, k.2]; rfl
  · change onCall text 2 (onCall text (1 + 1) (H 1 1) (.vote 0 0 0)) .restart = _
    rw [on_vote (t := 1 + 1) (s := 0) (n := H 1 1) (by decide) no]
    change ((fun _ => ∅, known 1 1, came 1 1, 2) : Has N2 Bl) = _
    unfold H; rw [k.1, k.2]
    refine congrArg (fun V => ((V, known 1 1, came 1 1, 2) : Has N2 Bl)) ?_
    funext s'; ext z; unfold votes; simp [av]

theorem step_a {v : N2} {t : Nat} (h : t + 1 = a v) : (run.step v t).foldl (onCall text (t + 1)) (H v t) = H v (t + 1) := by
  have e : run.step v t = [.block 1, .vote 1 0 1] := by
    rw [steps]
    rcases a_cases v with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · obtain rfl : t = 4 := by omega
      rfl
    · obtain rfl : t = 5 := by omega
      rfl
  have ht5 : t = 4 ∨ t = 5 := by rcases a_cases v with h' | h' <;> omega
  rw [e]
  change onCall text (t + 1) (onCall text (t + 1) (H v t) (.block 1)) (.vote 1 0 1) = _
  rw [H_one h, H_vote (v := v) (t := t) rfl (by omega) (fun Y i h' => ?_) fun s' z => ?_]
  · unfold H; simp only [show 2 ≤ t by omega, show 2 ≤ t + 1 by omega]
  · unfold votes at h'; simp at h'; omega
  · unfold votes
    simp only [Set.mem_ofPred_eq, show 2 ≤ t by omega, show 2 ≤ t + 1 by omega, show ¬ a v ≤ t by omega, show a v ≤ t + 1 by omega, show ¬ 10 ≤ t by omega, show ¬ 10 ≤ t + 1 by omega]
    rcases a_cases v with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> rw [h, h'] <;> simp

theorem step10 (v : N2) : (run.step v 9).foldl (onCall text 10) (H v 9) = H v 10 := by
  have av : a v ≤ 9 ∧ a v ≤ 10 ∧ ¬ 9 < a v ∧ ¬ 10 < a v := by rcases a_cases v with h | h <;> omega
  have k : known v 10 = known v 9 ∧ came v 10 = came v 9 := ⟨by unfold known; simp [av], by funext b; unfold came; simp [av]⟩
  rw [steps, show (if v = 0 ∧ 9 = 4 then [Call.block (1 : Bl)] else []) ++ calls v (9 + 1) = [.vote 2 1 1] by simp [calls]]
  change onCall text (9 + 1) (H v 9) (.vote 2 1 1) = _
  rw [H_vote (v := v) (t := 9) rfl (by decide) (fun Y i h' => by unfold votes at h'; simp at h') fun s' z => by unfold votes; simp [av]; tauto]
  unfold H; rw [k.1, k.2]; simp

theorem step13 (v : N2) : (run.step v 12).foldl (onCall text 13) (H v 12) = H v 13 := by
  have av : a v ≤ 12 ∧ a v ≤ 13 ∧ ¬ 12 < a v ∧ ¬ 13 < a v := by rcases a_cases v with h | h <;> omega
  have k1 : known v 12 = K1 := by unfold known; simp [av]
  have k2 : known v 13 = K2 := by unfold known; simp [av]
  have e1 : votes v 12 = votes v 13 := by funext s'; ext z; unfold votes; simp [av]
  have e2 : Function.update (came v 12) 2 13 = came v 13 := by
    funext b
    by_cases hb : b = 2
    · subst hb; rw [Function.update_self]; unfold came; simp
    · rw [Function.update_of_ne hb]; unfold came; simp [hb, av]
  rw [steps, show (if v = 0 ∧ 12 = 4 then [Call.block (1 : Bl)] else []) ++ calls v (12 + 1) = [.block 2] by simp [calls]]
  change onCall text 13 (H v 12) (.block 2) = _
  rw [on_block]
  · change (votes v 12, learn text (known v 12) 2, Function.update (came v 12) 2 13, _) = _
    rw [k1, learn2, e2, e1]
    unfold H; rw [k2]; simp
  · change ¬ Refuses text (known v 12) _ 2
    rw [k1]
    rintro (h | h | h | h)
    · rcases h with h | h <;> exact absurd h (by decide)
    · refine h fun b hb => ?_
      have : b = 0 ∨ b = 1 := by revert hb; revert b; decide
      exact this
    · exact h (by decide)
    · exact absurd h (by decide)

/-- **What a node has**, until the run ends. -/
theorem has_eq (v : N2) : ∀ t ≤ 13, has (run.state v t) = H v t := by
  intro t ht
  induction t with
  | zero =>
    have a0 : ¬ a v ≤ 0 := by rcases a_cases v with h | h <;> omega
    have e1 : votes v 0 = fun _ => ∅ := by funext s; ext y; unfold votes; simp [a0]
    have e3 : came v 0 = fun _ => 0 := by funext b; unfold came; simp [a0]
    have e2 : known v 0 = K0 := ite_eq_left (by omega)
    unfold H; rw [e1, e2, e3, ite_eq_right (by omega)]; rfl
  | succ t ih =>
    have ih := ih (by omega)
    rw [has_succ, ih, show Pr.text = text from rfl]
    by_cases hq : t + 1 ≠ 2 ∧ t + 1 ≠ a v ∧ t + 1 ≠ 10 ∧ t + 1 ≠ 13
    · rw [← same hq, steps]
      obtain ⟨h1, h2, h3, h4⟩ := hq
      have e : (if v = 0 ∧ t = 4 then [Call.block (1 : Bl)] else []) ++ calls v (t + 1) = [] := by
        rcases a_cases v with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> rw [h'] at h2
        · simp [calls, h1, h2, h3, h4, show t ≠ 4 by omega]
        · simp [calls, h1, h2, h3, h4]
      rw [e]; rfl
    rcases (by omega : t = 1 ∨ t + 1 = a v ∨ t = 9 ∨ t = 12) with rfl | h | rfl | rfl
    exacts [step2 v, step_a h, step10 v, step13 v]

theorem votes_eq (v : N2) {t : Nat} (ht : t ≤ 13) : (run.state v t).votes = votes v t := congrArg Prod.fst (has_eq v t ht)
theorem known_eq (v : N2) {t : Nat} (ht : t ≤ 13) : (run.state v t).known = known v t := congrArg (fun n => n.2.1) (has_eq v t ht)
theorem came_eq (v : N2) {t : Nat} (ht : t ≤ 13) : (run.state v t).came = came v t := congrArg (fun n => n.2.2.1) (has_eq v t ht)
theorem since_eq (v : N2) {t : Nat} (ht : t ≤ 13) : (run.state v t).since = if v = 1 ∧ 2 ≤ t then 2 else 0 := congrArg (fun n => n.2.2.2) (has_eq v t ht)

/-! ### One vote -/

/-- All votes of a slot are one vote, of validator 0. -/
def one (X : Bl) : Votes N2 Bl := {(0, X)}
theorem one_heard (X : Bl) : heard (one X) = {0} := Set.ext fun v => ⟨fun ⟨_, h⟩ => congrArg Prod.fst h, fun h => ⟨X, by rw [Set.mem_singleton_iff.1 h]; rfl⟩⟩
theorem one_twice (X : Bl) : votedTwice (one X) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, h, h', hn⟩ => hn ((congrArg Prod.snd h).trans (congrArg Prod.snd h').symm)
theorem one_support (X D : Bl) : (support (one X) (one X) D).ncard = if D ≤ X then 1 else 0 := by
  split
  · next h =>
    rw [show support (one X) (one X) D = {0} from Set.ext fun v => ⟨fun ⟨⟨_, h, _⟩, _⟩ => congrArg Prod.fst h, fun hv => ⟨⟨X, by rw [Set.mem_singleton_iff.1 hv]; rfl, h⟩,
      fun _ _ h h' => (congrArg Prod.snd h).trans (congrArg Prod.snd h').symm⟩⟩, Set.ncard_singleton]
  · next h =>
    rw [show support (one X) (one X) D = ∅ from Set.eq_empty_iff_forall_notMem.2 fun v ⟨⟨Y, h1, h2⟩, _⟩ => h (by rw [show Y = X from congrArg Prod.snd h1] at h2; exact h2), Set.ncard_empty]
theorem one_majority {s : Nat} {X D : Bl} : Majority (fun _ A => A.ncard) s (one X) (one X) D ↔ D ≤ X := by
  change (heard (one X)).ncard < 2 * (support (one X) (one X) D).ncard ↔ _
  rw [one_heard, one_support, Set.ncard_singleton]
  split <;> simp_all
theorem lt_one : ∀ b : Bl, b < 1 → b = 0 := by decide
theorem le_one : ∀ b : Bl, b ≤ 1 → b = 0 ∨ b = 1 := by decide
theorem one_counts {s t : Nat} {X D : Bl} {cross stop : Set Bl} : (byScore (fun _ (A : Set N2) => A.ncard) text.rank cross stop s (full (one X) t)).counts D ↔ D ≤ X := by
  change (heard (one X)).ncard < 2 * (votedTwice (one X) ∪ support (one X) (one X) D).ncard ↔ _
  rw [one_heard, one_twice, Set.empty_union, one_support, Set.ncard_singleton]
  split <;> simp_all

/-- The walk from genesis when blocks 0 and 1 are known. -/
theorem walk {s t : Nat} {X : Bl} (hX : X ≤ 1) : (byScore (fun _ (A : Set N2) => A.ncard) text.rank {0, 1} {0, 1} s (full (one X) t)).IsEnd {0} X := by
  set g := byScore (fun _ (A : Set N2) => A.ncard) text.rank {0, 1} {0, 1} s (full (one X) t)
  have ch : ∀ H D, D ∈ g.children H → H = 0 ∧ D = 1 ∧ D ≤ X := by
    rintro H D ⟨h1, h2, h3⟩
    have hHD : H < D := h1.lt
    have hD : D = 0 ∨ D = 1 := h2
    rcases hD with rfl | rfl
    · exact absurd hHD (Fin.not_lt_zero _)
    · obtain rfl := lt_one H hHD
      exact ⟨rfl, rfl, one_counts.1 (h3 (Or.inl rfl))⟩
  refine ⟨0, isGreatest_singleton, ?_⟩
  rcases le_one X hX with rfl | rfl
  · refine ⟨.refl, Set.eq_empty_iff_forall_notMem.2 fun D hD => ?_⟩
    obtain ⟨-, rfl, h⟩ := ch 0 D hD
    exact absurd h (by decide)
  · refine ⟨.single ⟨⟨⟨by decide, fun c h1 h2 => ?_⟩, Or.inr rfl, fun _ => one_counts.2 le_rfl⟩, fun D' hD' hne => absurd (ch 0 D' hD').2.1 hne⟩, Set.eq_empty_iff_forall_notMem.2 fun D hD => absurd (ch 1 D hD).1 (by decide)⟩
    revert h1 h2; revert c; decide

theorem cross1 : (⟨0, {0, 1}⟩ : Limits Bl).cross = {0, 1} := by
  ext b
  constructor
  · rintro ⟨-, W, rfl | rfl, h⟩
    · exact Or.inl (le_bot_iff.1 h)
    · have h : b ≤ 1 := h
      exact le_one b h
  · rintro (rfl | rfl)
    · exact ⟨le_rfl, 1, Or.inr rfl, by decide⟩
    · exact ⟨by decide, 1, Or.inr rfl, le_rfl⟩
theorem inside1 {D : Set Bl} (h0 : 0 ∈ D) (h1 : 1 ∈ D) : (⟨0, {0, 1}⟩ : Limits Bl).inside D = ⟨0, {0, 1}⟩ :=
  congrArg (Limits.mk 0) (Set.ext fun b => ⟨And.left, fun h => ⟨h, fun _ => by rcases h with rfl | rfl; exacts [h0, h1]⟩⟩)

/-! ### Locks -/

noncomputable abbrev lok (v : N2) (t : Nat) : LockState Bl := lk run v t

/-- Where the locks after a count come from. -/
theorem write_from {st : LockState Bl} {l : Limits Bl} {j : Nat} {n : Note N2 Bl} {y : Nat × Lock Bl} (hy : y ∈ LockState.locks (B := Bl) (Pr.keeper.write st l j n)) :
    (∃ L, (y.1, L) ∈ st.locks) ∨ y.1 = j ∧ ∃ L H, L ∈ (Today.locks (fun _ A => A.ncard) (fun _ => (Set.univ : Set N2)) 2 2).writes j (st.past j n) H := by
  change y ∈ (if n.result = none then _ else _) at hy
  split at hy
  · rcases hy with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr ⟨h1, _, _, h2⟩
  · obtain ⟨z, ⟨h, -⟩ | ⟨h1, h2⟩, rfl⟩ := hy
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr ⟨h1, _, _, h2⟩

/-- The first count writes no lock. -/
theorem count0 {n : State Pr} {v : N2} (hv : n.votes = votes v 6) (hl : LockState.locks (B := Bl) n.locks = ∅) : LockState.locks (B := Bl) (n.count 0).locks = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
  rcases write_from hy with ⟨L, h⟩ | ⟨-, L, H, ⟨-, ⟨h, -⟩, -⟩ | ⟨-, h0, -, ⟨⟨⟨-, h⟩, -⟩, -⟩⟩⟩
  · rw [hl] at h; exact h
  · omega
  · change (Set.univ : Set N2).ncard ≤ 2 * (support (n.had 0 2 6).resolved (by' (n.votes 0) 6) L.block).ncard at h
    rw [show support (n.had 0 2 6).resolved (by' (n.votes 0) 6) L.block = ∅ from Set.eq_empty_iff_forall_notMem.2 ?_, Set.ncard_univ, Set.ncard_empty] at h
    · simp at h
    · rintro w ⟨⟨X, ⟨⟨i, -, h3⟩, -⟩, h2⟩, -⟩
      rw [hv] at h3
      unfold votes at h3
      have hX : X = 0 := by simp at h3; exact h3.2.1.2
      rw [hX] at h2
      exact h0 (le_bot_iff.1 h2)

theorem none_low {a b : Pr.keeper.State} (h : Low a b) (ha : LockState.locks (B := Bl) a = ∅) : LockState.locks (B := Bl) b = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun y hy => by
    obtain ⟨L, h1, -⟩ := h y hy
    rw [ha] at h1; exact h1

/-- No node has a lock before it counts slot 1. -/
theorem no_locks (v : N2) : ∀ t ≤ 9, (lok v t).locks = ∅ := by
  have h2 : (lok v 2).locks = ∅ := by rw [show lok v 2 = _ from lk_first v 2 le_rfl]
  have h5 : ∀ d ≤ 3, (lok v (4 * 0 + 2 + d)).locks = ∅ := fun d hd => none_low (downs v 0 d hd) h2
  have h6 : (lok v 6).locks = ∅ := by
    have hw := none_low (low_within (r := run) v 5 (len run v 5)) (h5 3 le_rfl)
    have sv := succ_view (r := run) v 5
    rcases state_succ (r := run) v 5 with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [show lok v 6 = (run.state v (5 + 1)).locks from rfl, e]
    · rcases act_cases (run.within v 5 (len run v 5)) (5 + 1) with ⟨e, -⟩ | ⟨-, s, h, -⟩ | ⟨-, s, h, e⟩
      · rw [e]; exact hw
      · omega
      · obtain rfl : s = 0 := by omega
        rw [e]
        exact count0 (v := v) (sv.1.symm.trans (votes_eq v (by omega))) hw
    · exact hw
  have h9 : ∀ d ≤ 3, (lok v (4 * 1 + 2 + d)).locks = ∅ := fun d hd => none_low (downs v 1 d hd) h6
  intro t ht
  rcases Nat.lt_or_ge t 2 with h | h
  · rw [show lok v t = _ from lk_first v t (by omega)]
  rcases Nat.lt_or_ge t 6 with h' | h'
  · obtain ⟨d, rfl⟩ : ∃ d, t = 4 * 0 + 2 + d := ⟨t - 2, by omega⟩
    exact h5 d (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, t = 4 * 1 + 2 + d := ⟨t - 6, by omega⟩
    exact h9 d (by omega)

theorem no_binds {st : LockState Bl} (h : st.locks = ∅) (s : Nat) : Lock.block '' st.before s = ∅ := by
  unfold LockState.before; rw [h]; simp

/-! ### Votes and proposals -/

theorem offers_one {n : State Pr} {Q : Proposal N2 Bl} : Q ∈ n.offers 1 → Q = text.proposal 1 := by
  rintro ⟨b, ⟨-, -, h⟩, rfl⟩
  have : ∀ b : Bl, (if b = 0 then 0 else if b = 1 then 1 else 3) = 1 → b = 1 := by decide
  rw [this b h]; rfl
theorem offers_two {n : State Pr} : n.offers 2 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro Q ⟨b, ⟨-, -, h⟩, -⟩
  have : ∀ b : Bl, (if b = 0 then 0 else if b = 1 then 1 else 3) ≠ 2 := by decide
  exact this b h

/-- What a node with block 1 finds as its head, if it used one vote and has no lock. -/
theorem head_one {n : State Pr} {s : Nat} {X : Bl} (hX : X ≤ 1) (hk : n.known = K1) (hl : LockState.locks (B := Bl) n.locks = ∅)
    (h0 : 0 ∈ n.domain s) (h1 : 1 ∈ n.domain s) (hv : n.view s = full (one X) (4 * s + 5)) : n.IsVoteHead s X ∧ (n.limits.inside (n.domain s)).cross = {0, 1} := by
  have el : n.limits.inside (n.domain s) = ⟨0, {0, 1}⟩ := by
    have : n.limits = ⟨0, {0, 1}⟩ := by unfold State.limits; rw [hk]; exact limits1.2
    rw [this, inside1 h0 h1]
  refine ⟨?_, by rw [el]; exact cross1⟩
  unfold State.IsVoteHead State.IsHead
  rw [el, hv, cross1, show Pr.keeper.binds n.locks s = ∅ from no_binds hl s]
  have := walk (s := s) (t := 4 * s + 5) hX
  rwa [show ({0} : Set Bl) = insert 0 ∅ from (insert_empty_eq _).symm] at this

/-- The votes of slot `s` that a node uses are one vote, if it has this one, with its block, and a
proposal lists no other. -/
theorem view_one {n : State Pr} {s i : Nat} {X : Bl} (hi : i ≤ 4 * s + 3) (hv : n.votes s = {((0, X), i)}) (hX : X ∈ n.known.chains) (hc : n.came X ≤ 4 * s + 3) (hr : n.known.root = 0) :
    n.view s = full (one X) (4 * s + 5) := by
  have a1 : by' (n.votes s) (4 * s + 3) = one X := by
    rw [hv]; ext y; exact ⟨fun ⟨_, _, h⟩ => congrArg Prod.fst h, fun h => ⟨i, hi, by rw [Set.mem_singleton_iff.1 h]; rfl⟩⟩
  have a2 : by' (n.votes s) (4 * s + 5) = one X := by
    rw [hv]; ext y; exact ⟨fun ⟨_, _, h⟩ => congrArg Prod.fst h, fun h => ⟨i, by omega, by rw [Set.mem_singleton_iff.1 h]; rfl⟩⟩
  have a3 : (n.had s 3 (4 * s + 5)).all = one X := a1
  have a4 : (n.had s 3 (4 * s + 5)).resolved = one X := by
    change {y ∈ by' (n.votes s) (4 * s + 3) | _} = _
    rw [a1]
    refine Set.ext fun y => ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rw [show y.2 = X from congrArg Prod.snd h]
    exact ⟨⟨hX, hc⟩, hr ▸ Fin.zero_le _⟩
  have a5 : ∀ {T : Votes N2 Bl}, (∀ y ∈ T, y ∈ by' (n.votes s) (4 * s + 5) ∨ y.1 ∈ votedTwice (by' (n.votes s) (4 * s + 5))) → one X ∪ T = one X := fun {T} h =>
    Set.union_eq_left.2 fun y hy => by
      have h := h y hy
      rw [a2, one_twice] at h
      exact h.resolve_right id
  unfold State.view full
  dsimp only
  rw [a3, a4, a5, a5]
  · rintro y ⟨⟨_, _, _, h⟩, _⟩; exact h
  · rintro y ⟨_, _, _, h⟩; exact h

theorem votes0 {v : N2} {t s : Nat} (hv : v = 0) (h : 2 ≤ t) (hs : s = 0) : votes v t s = {((0, 0), 2)} := by
  subst hs hv; ext y; unfold votes; simp [h]
theorem votes1 {v : N2} {t s : Nat} (h : a v ≤ t) (hs : s = 1) : votes v t s = {((0, 1), a v)} := by
  subst hs; ext y; unfold votes; simp [h]
theorem came0 {v : N2} {t : Nat} : came v t 0 = 0 := by unfold came; simp
theorem came1 {v : N2} {t : Nat} (h : a v ≤ t) : came v t 1 = a v := by unfold came; simp [h]
theorem known1 {v : N2} {t : Nat} (h : a v ≤ t) (h' : t < 13) : known v t = K1 := by unfold known; rw [ite_eq_right (by omega), ite_eq_left h']

/-- **Node 0 votes early** in slot 1, for its own block. -/
theorem goes : ∃ m, has m = (votes 0 4, K1, came 0 5, 0) ∧ LockState.locks (B := Bl) m.locks = ∅ ∧ run.voting 0 0 = m.settle 0 ∧ 0 ∈ run.early 1 ∧
    (m.settle 0).IsVoteHead 0 0 ∧ text.proposal 1 ∈ (m.settle 0).open' 0 := by
  have hst : run.step 0 4 = [.block 1, .vote 1 0 1] := by rw [steps]; rfl
  obtain ⟨c, -, ec, e⟩ := within_succ (r := run) (v := 0) (t := 4) (i := 0) (by unfold len; rw [hst]; decide)
  obtain rfl : Call.block (1 : Bl) = c := by rw [hst] at ec; exact Option.some.inj ec
  rw [within_zero] at e
  set m := got 5 (run.state 0 4) (.block 1) with hm
  obtain ⟨m2, m3, -⟩ := got_same 5 (run.state 0 4) (c := .block 1) (by simp)
  have m1 := got_locks 5 (run.state 0 4) (c := .block 1) (by simp)
  have hh : has m = (votes 0 4, K1, came 0 5, 0) := by
    have e1 : has ((run.state 0 4).take 5 (.block 1)) = has m := by
      rcases take_cases 5 (run.state 0 4) (.block (1 : Bl)) with e | ⟨-, s, -, e⟩ <;> rw [e]
      exact has_view (settle_view _ s)
    rw [← e1, has_take, has_eq 0 4 (by omega)]
    exact (H_one (v := 0) (t := 4) rfl).trans rfl
  have hl : LockState.locks (B := Bl) m.locks = ∅ := by rw [m1]; exact no_locks 0 4 (by omega)
  have hv4 : (run.state 0 4).voted ≠ 1 := fun h => by have := (voted_late (r := run) 0 0 4).1 h; omega
  have k : m.known = K1 := congrArg (fun n => n.2.1) hh
  have kc : m.came = came 0 5 := congrArg (fun n => n.2.2.1) hh
  have kv : m.votes = votes 0 4 := congrArg Prod.fst hh
  have off : m.offers 1 = {text.proposal 1} := Set.ext fun Q => ⟨offers_one, fun h => ⟨1, ⟨by rw [k]; exact Or.inr rfl, by rw [k]; exact Fin.zero_le _, rfl⟩, h.symm⟩⟩
  have d0 : 0 ∈ m.domain 0 := ⟨by rw [k]; exact Or.inl rfl, Or.inl (by rw [kc, came0]; omega)⟩
  have d1 : 1 ∈ m.domain 0 := ⟨by rw [k]; exact Or.inr rfl, Or.inr ⟨text.proposal 1, by rw [off]; rfl, le_rfl⟩⟩
  have hs : LockState.locks (B := Bl) (m.settle 0).locks = ∅ := none_low (low_settle m 0) hl
  have rd := (settle_view m 0).reads
  have hview : m.view 0 = full (one 0) (4 * 0 + 5) := view_one (i := 2) (by omega) (by rw [kv]; exact votes0 rfl (by omega) rfl) (by rw [k]; exact Or.inl rfl) (by rw [kc, came0]; omega) (by rw [k]; rfl)
  obtain ⟨hd, hc⟩ := head_one (n := m.settle 0) (s := 0) (X := 0) (by decide) k hs (by rw [rd.2.2.1]; exact d0) (by rw [rd.2.2.1]; exact d1) (by rw [rd.2.1]; exact hview)
  have go : Goes m 5 0 := by
    refine ⟨rfl, ⟨by omega, ?_⟩, by rw [m2]; exact hv4, text.proposal 1, ⟨by rw [off]; rfl, ?_⟩, 0, hd, Or.inl rfl⟩
    · rw [m3, since_eq 0 (by omega)]; exact Nat.zero_le _
    · rw [rd.1, rd.2.2.1] at hc
      rw [hc]; exact Or.inr rfl
  have e2 : run.within 0 4 1 = m.settle 0 := by
    rw [e]
    refine take_early (fun hr => ?_) go
    have : m = run.state 0 4 := got_refused hr
    rw [this, known_eq 0 (by omega)] at k
    exact absurd (congrArg Known.justified k) (by decide)
  have he : (run.within 0 (4 * 0 + 4) 1).voted = 0 + 1 := by rw [show 4 * 0 + 4 = 4 from rfl, e2]; rfl
  have op : text.proposal 1 ∈ (m.settle 0).open' 0 := by
    refine ⟨by rw [rd.2.2.2.2.1, off]; rfl, ?_⟩
    rw [hc]; exact Or.inr rfl
  refine ⟨m, hh, hl, ?_, ⟨1, he⟩, hd, op⟩
  rcases voting_cases (r := run) 0 0 with ⟨i, -, h1, -, h3, -⟩ | ⟨h1, -⟩
  · obtain rfl : i = 0 := by
      by_contra hi
      exact h1 1 (by omega) he
    exact h3.trans e2
  · exact absurd he (h1 1)

/-- In slot 2 nobody votes early. -/
theorem voting1 (v : N2) : run.voting v 1 = run.state v 9 := by
  have hl : len run v 8 = 0 := by unfold len; rw [steps]; simp [calls]
  rcases voting_cases (r := run) v 1 with ⟨i, hi, -⟩ | ⟨-, h, -⟩
  · change i < len run v 8 at hi; omega
  · exact h

theorem had_one {n : State Pr} {s d t i : Nat} {X : Bl} (hi : i ≤ 4 * s + d) (hv : n.votes s = {((0, X), i)}) (hX : X ∈ n.known.chains) (hc : n.came X ≤ 4 * s + d) (hr : n.known.root = 0) :
    n.had s d t = full (one X) t := by
  have a1 : by' (n.votes s) (4 * s + d) = one X := by
    rw [hv]; ext y; exact ⟨fun ⟨_, _, h⟩ => congrArg Prod.fst h, fun h => ⟨i, hi, by rw [Set.mem_singleton_iff.1 h]; rfl⟩⟩
  unfold State.had full
  rw [a1]
  refine congrArg (fun S => (⟨one X, S, t⟩ : Look N2 Bl)) (Set.ext fun y => ⟨And.left, fun h => ⟨h, ?_⟩⟩)
  rw [show y.2 = X from congrArg Prod.snd h]
  exact ⟨⟨hX, hc⟩, hr ▸ Fin.zero_le _⟩

/-! ### The count of slot 1 -/

/-- **Both nodes find block 1** and write a fast lock on it. -/
theorem count1 (v : N2) : (run.state v 10).result = some 1 ∧ (∀ y ∈ (lok v 10).locks, y.1 = 1) ∧ ∃ L, (1, L) ∈ (lok v 10).locks ∧ L.block = 1 ∧ L.last = 3 := by
  classical
  have av : a v ≤ 6 := by rcases a_cases v with h | h <;> omega
  set m := run.within v 9 (len run v 9) with hm
  have sv : SameView m (run.state v 10) := succ_view v 9
  have kv : m.votes = votes v 10 := sv.1.symm.trans (votes_eq v (by omega))
  have k : m.known = K1 := sv.2.1.symm.trans ((known_eq v (by omega)).trans (known1 (by omega) (by omega)))
  have kc : m.came 1 = a v := by rw [← sv.2.2.1, came_eq v (by omega), came1 (by omega)]
  have ks : m.since ≤ 2 := by rw [← sv.2.2.2, since_eq v (by omega)]; split <;> omega
  have hl : LockState.locks (B := Bl) m.locks = ∅ := none_low (low_within (r := run) v 9 _) (no_locks v 9 le_rfl)
  have e : run.state v 10 = m.count 1 := by
    have e1 := ((state_succ (r := run) v 9).resolve_right fun h => h.1 (show 9 + 1 ≤ 13 by omega)).2
    refine e1.trans ?_
    rcases act_cases m (9 + 1) with ⟨-, -, h⟩ | ⟨-, s, h, -⟩ | ⟨-, s, h, e2⟩
    · exact absurd (by omega) (h ⟨by omega, by omega⟩)
    · omega
    · obtain rfl : s = 1 := by omega
      exact e2
  have h1 : m.votes 1 = {((0, 1), a v)} := by rw [kv]; exact votes1 (by omega) rfl
  have early : (m.had 1 2 (4 * 1 + 6)).resolved = one 1 := by
    rw [had_one (i := a v) (X := 1) (by omega) h1 (by rw [k]; exact Or.inr rfl) (by omega) (by rw [k]; rfl)]; rfl
  have all : by' (m.votes 1) (4 * 1 + 6) = one 1 := by
    rw [h1]; ext y; exact ⟨fun ⟨_, _, h⟩ => congrArg Prod.fst h, fun h => ⟨a v, by omega, by rw [Set.mem_singleton_iff.1 h]; rfl⟩⟩
  have great : IsGreatest {D | m.known.root ≤ D ∧ Majority (fun _ (A : Set N2) => A.ncard) 1 (m.had 1 2 (4 * 1 + 6)).resolved (by' (m.votes 1) (4 * 1 + 6)) D} 1 := by
    rw [early, all, k]
    exact ⟨⟨Fin.zero_le _, one_majority.2 le_rfl⟩, fun D h => one_majority.1 h.2⟩
  have res : (m.count 1).result = some 1 := by
    refine (dite_eq_left (⟨1, great⟩ : ∃ R, IsGreatest _ R)).trans (congrArg some ?_)
    exact (Exists.choose_spec (⟨1, great⟩ : ∃ R, IsGreatest _ R)).unique great
  rw [show lok v 10 = (m.count 1).locks from congrArg State.locks e, e]
  refine ⟨res, fun y hy => ?_, ?_⟩
  · rcases write_from hy with ⟨L, h⟩ | ⟨h, -⟩
    · rw [hl] at h; exact h.elim
    · exact h
  let n : Note N2 Bl := ⟨(m.had 1 2 (4 * 1 + 6)).resolved, by' (m.votes 1) (4 * 1 + 6), (m.count 1).result⟩
  let trim : Nat × Lock Bl → Nat × Lock Bl := fun x => (x.1, m.limits.pull x.2 x.2)
  let old := {x ∈ LockState.locks (B := Bl) m.locks | 1 < x.2.last}
  let G : Set (Lock Bl) := {L | ∃ i < 1, (i, L) ∈ trim '' old}
  have hG : G = ∅ := Set.eq_empty_iff_forall_notMem.2 fun L ⟨i, _, z, ⟨h, _⟩, _⟩ => by rw [hl] at h; exact h
  have hlast : addsUp 2 2 1 G = 3 := by
    rw [hG]; unfold addsUp
    dsimp only
    rw [ite_eq_right (by rintro ⟨e, L, h, -⟩; exact h)]
    rfl
  let L : Lock Bl := ⟨"fast", 1, addsUp 2 2 1 G⟩
  have hw : L ∈ (Today.locks (fun _ A => A.ncard) (fun _ => (Set.univ : Set N2)) 2 2).writes 1 (LockState.past m.locks 1 n) G := by
    refine Or.inr ⟨rfl, (by decide : (1 : Bl) ≠ 0), rfl, ⟨⟨⟨1, res, le_rfl⟩, ?_⟩, fun M hM => by rw [hG] at hM; exact hM.elim⟩, ?_⟩
    · change (Set.univ : Set N2).ncard ≤ 2 * (support (m.had 1 2 (4 * 1 + 6)).resolved (by' (m.votes 1) (4 * 1 + 6)) 1).ncard
      rw [early, all, one_support, Set.ncard_univ]; simp
    · rintro X ⟨⟨⟨R, hR, h⟩, -⟩, -⟩
      obtain rfl := Option.some.inj (res.symm.trans hR)
      exact h
  have fit : m.limits.Fits 1 := by
    have : m.limits = ⟨0, {0, 1}⟩ := by unfold State.limits; rw [k]; exact limits1.2
    rw [this]; exact Or.inl (by rw [cross1]; exact Or.inr rfl)
  refine ⟨m.limits.pull L L, ?_, pull_eq fit le_rfl, pull_le.2.trans hlast⟩
  change (1, m.limits.pull L L) ∈ (if n.result = none then _ else trim '' (old ∪ {x | x.1 = 1 ∧ x.2 ∈ _}))
  rw [ite_eq_right (by rw [show n.result = _ from res]; exact Option.some_ne_none _)]
  exact ⟨(1, L), Or.inr ⟨rfl, hw⟩, rfl⟩

/-! ### The rules -/

theorem no_restart0 {t : Nat} : .restart ∉ run.calls 0 t := by
  change _ ∉ calls 0 t
  unfold calls
  rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp
theorem no_restart1 (v : N2) {t : Nat} (h : t ≠ 2) : .restart ∉ run.calls v t := by
  change _ ∉ calls v t
  unfold calls
  rw [ite_eq_right h]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp

theorem vote_calls {v : N2} {t s : Nat} {y : N2} {X : Bl} (h : .vote s y X ∈ calls v t) : s = 0 ∧ y = 0 ∧ X = 0 ∨ s = 1 ∧ y = 0 ∧ X = 1 ∨ s = 2 ∧ y = 1 ∧ X = 1 := by
  unfold calls at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp_all
theorem block_calls {v : N2} {t : Nat} {b : Bl} (h : .block b ∈ calls v t) : b = 1 ∧ 4 ≤ t ∨ b = 2 ∧ 11 ≤ t := by
  unfold calls at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp_all

theorem follows_run : run.Follows where
  start := fun _ _ => rfl
  votes := by
    rintro (_ | _ | s) v hv
    · obtain rfl : v = 0 := hv
      obtain ⟨m, -, -, e, he, hd, op⟩ := goes
      exact ⟨Or.inr ⟨rfl, he⟩, 0, by rw [e]; exact hd, Or.inl ⟨text.proposal 1, by rw [e]; exact op, rfl, rfl⟩⟩
    · obtain rfl : v = 1 := hv
      refine ⟨Or.inl ⟨fun t _ h => show t ≤ 13 by omega, fun t h _ => no_restart1 1 (by omega)⟩, 1, ?_⟩
      have hk : (run.state 1 9).known = K1 := (known_eq 1 (by omega)).trans (known1 (by decide) (by omega))
      have c0 : (run.state 1 9).came 0 = 0 := by rw [came_eq 1 (by omega), came0]
      have c1 : (run.state 1 9).came 1 = 6 := by rw [came_eq 1 (by omega), came1 (by decide)]; rfl
      change (run.voting 1 1).IsVoteHead 1 1 ∧ twoProposals.picks 2 1 ((run.voting 1 1).open' 1) 1 1
      rw [voting1]
      refine ⟨(head_one le_rfl hk (no_locks 1 9 le_rfl) ⟨by rw [hk]; exact Or.inl rfl, Or.inl (by rw [c0]; omega)⟩ ⟨by rw [hk]; exact Or.inr rfl, Or.inl (by rw [c1]; omega)⟩
        (view_one (i := 6) (by omega) (by rw [votes_eq 1 (by omega)]; exact votes1 (by decide) rfl) (by rw [hk]; exact Or.inr rfl) (by rw [c1]; omega) (by rw [hk]; rfl))).1, Or.inr ⟨fun Q hQ => ?_, rfl⟩⟩
      have hQ : Q ∈ (run.state 1 9).offers 2 := hQ.1
      rw [offers_two] at hQ; exact hQ.elim
    · exact hv.elim
  proposes := by
    rintro (_ | s) p Q hl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 hl)
      refine ⟨⟨fun t _ h => show t ≤ 13 by omega, fun t _ _ => no_restart0⟩, ?_, rfl⟩
      have hk : (run.state 0 4).known = K0 := known_eq 0 (by omega)
      have hv : (run.state 0 4).had 0 4 (4 * 0 + 4) = full (one 0) (4 * 0 + 4) := had_one (i := 2) (by omega) (by rw [votes_eq 0 (by omega)]; exact votes0 rfl (by omega) rfl)
        (by rw [hk]; rfl) (by rw [came_eq 0 (by omega), came0]; omega) (by rw [hk]; rfl)
      refine ⟨rfl, rfl, (by decide : (0 : Bl) < 1), hv.symm, 0, ?_, .refl, Set.eq_empty_iff_forall_notMem.2 ?_⟩
      · refine ⟨Or.inl (by unfold State.limits; rw [hk]; rfl), ?_⟩
        rintro X (h | ⟨L, ⟨i, -, ⟨L', h, -⟩, -⟩, -⟩)
        · rw [h]; unfold State.limits; rw [hk]; exact le_rfl
        · rw [show LockState.locks (B := Bl) (run.state 0 4).locks = ∅ from no_locks 0 4 (by omega)] at h; exact h.elim
      · rintro D ⟨h1, ⟨-, W, ⟨hW, -⟩, h2⟩, -⟩
        change W ∈ (run.state 0 4).known.chains at hW
        rw [hk] at hW
        obtain rfl : W = 0 := hW
        exact absurd (h1.lt.trans_le h2) (lt_irrefl _)
    · change (p, Q) ∈ (if s + 1 + 1 = 1 then ({(0, text.proposal 1)} : Set (N2 × Proposal N2 Bl)) else ∅) at hl
      rw [ite_eq_right (by omega)] at hl; exact hl.elim
  signed := by
    rintro v - t p (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨show 3 ≤ 13 by omega, 0, fun _ h => absurd h List.not_mem_nil, ?_⟩
      have hr : (run.state v 3).known.root = 0 := by
        rw [known_eq v (by omega), show known v 3 = K0 from ite_eq_left (by rcases a_cases v with h | h <;> omega)]; rfl
      exact ⟨0, Or.inr hr.symm, rfl, ⟨le_rfl, rfl⟩, fun _ _ => Fin.zero_le _⟩
    · refine ⟨show 10 ≤ 13 by omega, 0, fun _ h => absurd h List.not_mem_nil, ?_⟩
      obtain ⟨-, -, L, h1, h2, h3⟩ := count1 v
      refine ⟨1, Or.inl ⟨L, ⟨1, h1, by rw [h3]; decide⟩, h2.ge⟩, rfl, ⟨le_rfl, rfl⟩, ?_⟩
      rintro b ⟨-, hb⟩
      have hb : b.val + 1 = 2 := hb
      rw [Fin.le_def]; change 1 ≤ b.val; omega
  sleeps := by
    intro v t h
    have h : 13 < t := not_le.1 h
    refine ⟨ite_eq_right (by omega), Or.inl ⟨?_, fun h' => ?_⟩⟩
    · change calls v (t + 1) = []
      unfold calls
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · have h' : t + 1 ≤ 13 := h'
      omega
  genuine := by
    intro v t s y X _ _ h
    rcases vote_calls h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨Or.inl rfl, fun _ => rfl⟩
  unforged := by
    have key : ∀ {b : Bl} {t : Nat} {u : N2} {p : Nat × Bl}, b = 1 ∧ 4 ≤ t ∨ b = 2 ∧ 11 ≤ t → (u, p) ∈ text.record.leaving b → ∃ t' < t, p ∈ run.signs u t' := by
      rintro b t u p hb (⟨-, h⟩ | ⟨rfl, h⟩)
      · exact ⟨3, by omega, Or.inl ⟨rfl, h⟩⟩
      · rcases hb with ⟨hb, -⟩ | ⟨-, hb⟩
        · exact absurd hb (by decide)
        · exact ⟨10, by omega, Or.inr ⟨rfl, h⟩⟩
    rintro v t b (h | h) u - p hp
    · change (if v = 0 ∧ t = 4 then some 1 else none) = some b at h
      split at h
      · next h' => exact key (Or.inl ⟨(Option.some.inj h).symm, h'.2.ge⟩) hp
      · cases h
    · exact key (block_calls h) hp

/-! ### Good slots -/

theorem restarts : .restart ∈ run.calls 1 2 := by
  change _ ∈ calls 1 2
  simp [calls]
theorem up_all {v : N2} {s d : Nat} (h : 1 ≤ s) (hd : 4 * s + d ≤ 13) : v ∈ run.upTo s d := ⟨fun t _ h => show t ≤ 13 by omega, fun t h _ => no_restart1 v (by omega)⟩
/-- Node 1 is not up from the start of slot 0. -/
theorem up_zero {v : N2} {d : Nat} (hd : 2 ≤ d) (h : v ∈ run.paper.up 0 d) : v = 0 := by
  have h : v ∈ run.upTo 0 2 := by
    rcases h with h | ⟨rfl, h⟩
    · exact upTo_mono hd h
    · exact upTo_mono (by omega) (early_up follows_run h)
  by_contra hv
  obtain rfl : v = 1 := Fin.eq_one_of_ne_zero v hv
  exact h.2 2 (by omega) (by omega) restarts

theorem at_slot1 (v : N2) {d : Nat} (h2 : 2 ≤ d) (h6 : d ≤ 6) : run.at v (4 * 1 + d) = run.state v (4 + d) := by
  by_cases h5 : d = 5
  · subst h5; exact (at_vote v 1).trans (voting1 v)
  · exact at_id (by omega)
theorem seen1 (v : N2) {d : Nat} (h2 : 2 ≤ d) (h6 : d ≤ 6) : run.paper.seen v 1 d = one 1 := by
  have av : a v ≤ 6 := by rcases a_cases v with h | h <;> omega
  rw [seen_eq v h6, at_slot1 v h2 h6, votes_eq v (by omega), votes1 (by omega) rfl]
  ext y; exact ⟨fun ⟨_, h⟩ => congrArg Prod.fst h, fun h => ⟨a v, by rw [Set.mem_singleton_iff.1 h]; rfl⟩⟩
theorem has1 (v : N2) {d : Nat} (h2 : 2 ≤ d) (h6 : d ≤ 6) : run.paper.has v (4 * 1 + d) = {0, 1} := by
  have av : a v ≤ 6 := by rcases a_cases v with h | h <;> omega
  change (run.at v (4 * 1 + d)).known.chains = _
  rw [at_slot1 v h2 h6, known_eq v (by omega), known1 (by omega) (by omega)]; rfl

theorem good0 : run.outcome.good 0 := by
  have F := follows valid follows_run
  change run.paper.Good run.counting 0
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
  · rintro x hx v hv
    obtain rfl : x = 0 := hx
    obtain rfl := up_zero le_rfl hv
    rw [seen_eq 0 (by omega), at_id (by omega), votes_eq 0 (by omega), votes0 rfl (by omega) rfl]
    exact ⟨2, rfl⟩
  · rintro x hx v hv -
    exact (at_fine v (4 * 0 + 2)).sane.genesis
  · change (∅ : Set N2).ncard < ({0} : Set N2).ncard
    simp
  · intro d h1 h2 v hv w hw _
    obtain rfl := up_zero h1 hv
    obtain rfl := up_zero (by omega) hw
    exact ⟨backed_of (F.keeps 0 (d + 1) (by omega) 0 hw d (by omega)), fun b hb _ => F.stores 0 _ _ (by omega) hb⟩
  · intro x hx v hv he
    obtain rfl := up_zero (by omega) hv
    obtain ⟨-, -, -, -, h, -⟩ := goes
    exact absurd h he
theorem good1 : run.outcome.good 1 := by
  change run.paper.Good run.counting 1
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro x hx v -
    obtain rfl : x = 0 := hx
    rw [seen1 v le_rfl (by omega)]; rfl
  · rintro x - v - -
    rw [has1 v le_rfl (by omega)]; exact Or.inr rfl
  · change (∅ : Set N2).ncard < ({0} : Set N2).ncard
    simp
  · intro d h1 h2 v _ w _ _
    rw [seen1 v h1 (by omega), seen1 w (by omega) (by omega), has1 v h1 (by omega), has1 w (by omega) (by omega)]
    exact ⟨backed_of le_rfl, fun _ h _ => h⟩
  · rintro i hi x - v - -
    obtain rfl : i = 0 := by omega
    rw [has1 v (by omega) (by omega)]; exact Or.inl rfl
  · intro x hx
    exact hx.elim

/-- **The rules of today's nodes can be met together.** There is a run that meets all that
`TodayCalls.Claims` asks for, with few others and no offender, in which
* the slots 0 and 1 are good;
* a node restarts, in the middle of a delay, and later votes and counts;
* a voter votes early for the only proposal of slot 1, and another one votes in time in slot 2;
* both nodes confirm the new block;
* a chain that all nodes have finalizes this block, which is above genesis, and it becomes the root
of all. -/
theorem occurs : ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B) (k c : Nat) (committee : Nat → Set V) (x : Text V B) (r : Run (goldilocks k c committee x)),
    2 ≤ k ∧ 2 ≤ c ∧ x.Valid ∧ r.Follows ∧ 3 * r.honestᶜ.ncard < 2 * Nat.card V ∧ Chain.FewOthers (fun _ A => A.ncard) committee r.others ∧
      3 * {v | x.record.Offends v}.ncard < Nat.card V ∧ r.outcome.good 0 ∧ r.outcome.good 1 ∧
      (∃ v t, r.up v t ∧ .restart ∈ r.calls v (t + 1) ∧ r.up v (t + 1) ∧ v ∈ r.voters 2 ∧ v ∉ r.early 2 ∧ v ∈ r.outcome.awake 1) ∧
      ∃ p Q, r.outcome.onlyLeader 0 p Q ∧ p ∈ r.voters 1 ∧ p ∈ r.early 1 ∧ r.vote 1 p = Q.block ∧ Q.block ≠ ⊥ ∧ (∀ v, r.outcome.confirms v 1 Q.block) ∧
        ∃ t, ∀ v, r.up v t ∧ (r.state v t).known.root = Q.block ∧ ∃ b ∈ (r.state v t).known.chains, ∃ h, x.record.final b = some (h, Q.block) := by
  refine ⟨N2, Bl, inferInstance, inferInstance, inferInstance, 2, 2, fun _ => Set.univ, text, run, le_rfl, le_rfl, valid, follows_run, ?_, fun s _ => ?_, ?_, good0, good1,
    ⟨1, 1, show 1 ≤ 13 by omega, restarts, show 1 + 1 ≤ 13 by omega, rfl, ?_, up_all le_rfl (by omega)⟩, 0, text.proposal 1, ⟨rfl, fun v _ Q hQ => offers_one hQ⟩, rfl, ?_, rfl, (by decide : (1 : Bl) ≠ 0), fun v => ⟨up_all le_rfl (by omega), Or.inl ⟨1, (count1 v).1, le_rfl, ?_⟩⟩, 13, fun v => ⟨le_rfl, ?_⟩⟩
  · rw [show run.honest = Set.univ from rfl, Set.compl_univ, Set.ncard_empty]; simp
  · beta_reduce
    rw [show run.others s = ∅ from rfl, Set.ncard_empty, Set.ncard_univ]; simp
  · rw [show {v | text.record.Offends v} = ∅ from Set.eq_empty_iff_forall_notMem.2 ?_, Set.ncard_empty]
    · simp
    · rintro v ⟨b, b', h, T, T', hne, ⟨-, h1⟩, ⟨-, h2⟩ | ⟨-, h2⟩⟩
      · have h1 : (h, T) = ((2, 1) : Nat × Bl) := h1
        have h2 : (h, T') = ((1, 0) : Nat × Bl) := h2
        have e1 := (Prod.mk.inj h1).1
        have e2 := (Prod.mk.inj h2).1
        omega
      · have h1 : (h, T) = ((2, 1) : Nat × Bl) := h1
        have h2 : (h, T') = ((2, 1) : Nat × Bl) := h2
        exact hne ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
  · rintro ⟨i, hi⟩
    have hl : len run 1 8 = 0 := by unfold len; rw [steps]; simp [calls]
    have hi : (run.within 1 8 i).voted = 2 := hi
    rw [within_len (by omega), hl, within_zero] at hi
    have := (voted_late (r := run) 1 1 8).1 hi
    omega
  · obtain ⟨-, -, -, -, h, -⟩ := goes; exact h
  · rintro X ⟨L, ⟨i, hi, h, -⟩, -⟩
    have := (count1 v).2.1 _ h
    omega
  · have hk : (run.state v 13).known = K2 := (known_eq v le_rfl).trans (by unfold known; rw [ite_eq_right (by rcases a_cases v with h | h <;> omega), ite_eq_right (by omega)])
    rw [hk]
    exact ⟨rfl, 2, Or.inr (Or.inr rfl), 2, rfl⟩

end Two
end Consensus.Layers.TodayCalls
end
