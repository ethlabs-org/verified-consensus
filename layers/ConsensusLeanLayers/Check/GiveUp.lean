module
public import ConsensusLeanLayers.Check.Fast
public import ConsensusLeanLayers.Check.Move
public import ConsensusLeanLayers.GiveUp.Glue
import Mathlib.Data.Set.Card.Arithmetic

public section

/-! # A check of the obligations of locks that can be given up

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.GiveUp

open Chain

theorem givingUpLowers : GivingUpLowers := fun _ _ _ _ _ _ _ => ⟨fun _ _ _ _ => backTo_le _ _, fun _ _ _ => ⟨le_rfl, rfl⟩⟩

/-- Who opposes what all voters vote for is one of the others, and no voter. -/
theorem opponents_others {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B} (h : r.Follows P) {v : V} {s d : Nat} {C : B} {S : Look V B} (hsub : S.resolved ⊆ S.all) (hS : Backed S.all (r.seen v s d))
    (hall : (r.outcome P).AllVoteFor s C) : opponents S C ⊆ r.others s \ r.voters s := by
  rintro x hx
  have hn : x ∉ r.voters s := fun hv => by
    rcases hx with ⟨X, hX, hn⟩ | ⟨X, Y, hX, hY, hn⟩
    · exact hn (Or.inr ((genuine_of h hS (hsub hX)).2 hv ▸ hall x hv))
    · exact hn (((genuine_of h hS hX).2 hv).trans ((genuine_of h hS hY).2 hv).symm)
  obtain ⟨X, hX⟩ : ∃ X, (x, X) ∈ S.all := hx.elim (fun ⟨X, hX, _⟩ => ⟨X, hsub hX⟩) fun ⟨X, _, hX, _⟩ => ⟨X, hX⟩
  exact ⟨(genuine_of h hS hX).1.resolve_left hn, hn⟩

/-- **With few others, a block that all voters vote for is tolerated.** -/
theorem tolerated_of_all {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B} {K : Nat → Set V} (hc : Counts P.size) (h : r.Follows P) {v : V} {s : Nat} {C : B}
    (ho : 2 * P.size s (r.others s) < P.size s (K s)) (hall : (r.outcome P).AllVoteFor s C) : Tolerated P.size K s (r.used P.ballot v s) C := by
  have := hc.mono s _ _ (Set.inter_subset_left.trans ((opponents_others h (S := r.used P.ballot v s) (fun _ hx => ⟨view_sub hx.1, hx.2⟩) (fun x X hX => view_le h hX.2 x X hX.1) hall).trans Set.sdiff_subset) :
    opponents (r.used P.ballot v s) C ∩ K s ⊆ r.others s)
  unfold Tolerated
  omega

theorem givingUpKeeps : GivingUpKeeps := by
  intro V B _ _ P r ρ K hc h ho v s C _ L hL
  exact ⟨fun _ hall => (backTo_eq (hL ▸ tolerated_of_all hc h (ho s (Nat.zero_le s)) hall)).trans hL, fun _ => hL⟩

theorem fasterIfAllTakeSides : FasterIfAllTakeSides := by
  intro V B _ _ K S C D ht hSS hK hside hC hD
  by_contra hn
  have hsub : K ⊆ (opponents S C ∩ K) ∪ (opponents S D ∩ K) := by
    intro v hv
    obtain ⟨X, hX⟩ := hK hv
    by_cases h1 : OneChain X C
    · by_cases h2 : OneChain X D
      · refine absurd ?_ (hside v X hX)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact ⟨h1, h2⟩
        · exact absurd (Or.inr (h2.trans h1)) hn
        · exact absurd (Or.inl (h1.trans h2)) hn
        · exact absurd (ht _ _ _ h1 h2) hn
      · exact Or.inr ⟨Or.inl ⟨X, hSS ▸ hX, h2⟩, hv⟩
    · exact Or.inl ⟨Or.inl ⟨X, hSS ▸ hX, h1⟩, hv⟩
  have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have hC : 2 * (opponents S C ∩ K).ncard < K.ncard := hC
  have hD : 2 * (opponents S D ∩ K).ncard < K.ncard := hD
  omega

/-! ## Two camps that keep their locks -/

namespace Camps

/-- Genesis and two conflicting blocks on it. -/
inductive Blk | g | a | b
  deriving DecidableEq

instance : Fintype Blk := ⟨{.g, .a, .b}, fun x => by cases x <;> decide⟩

instance : PartialOrder Blk where
  le x y := x = .g ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans x y z h h' := by rcases h with h | rfl <;> [exact Or.inl h; exact h']
  le_antisymm x y h h' := by
    rcases h with rfl | h <;> [skip; exact h]
    rcases h' with h | h <;> exact h.symm

instance : OrderBot Blk where
  bot := .g
  bot_le _ := Or.inl rfl

instance (x y : Blk) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x = .g ∨ x = y))

/-- Validators 0 and 1 are in camp `a`, 2 and 3 in camp `b`. Validator 4 is silent. -/
def camp (v : Fin 5) : Blk := if v < 2 then .a else .b

/-- The camps vote for their blocks in the slots 1 to `2 * k`. -/
def on (k s : Nat) : Prop := 1 ≤ s ∧ s ≤ 2 * k

/-- In the slots 1 to `k` no vote reaches the other camp. -/
def apart (k s : Nat) : Prop := 1 ≤ s ∧ s ≤ k

instance (k s : Nat) : Decidable (on k s) := inferInstanceAs (Decidable (1 ≤ s ∧ s ≤ 2 * k))
instance (k s : Nat) : Decidable (apart k s) := inferInstanceAs (Decidable (1 ≤ s ∧ s ≤ k))

def vote (k s : Nat) (v : Fin 5) : Blk := if on k s then camp v else .g

/-- The votes of slot `s` that node `v` ever sees, one for each validator or none. -/
def ballot (k s : Nat) (v x : Fin 5) : Option Blk :=
  if x < 4 ∧ (apart k s → camp x = camp v) then some (vote k s x) else none

def votes (k s : Nat) (v : Fin 5) : Votes (Fin 5) Blk := {x | ballot k s v x.1 = some x.2}
def look (k s : Nat) (v : Fin 5) (t : Nat) : Look (Fin 5) Blk := full (votes k s v) t

def run (k : Nat) : Run (Fin 5) Blk where
  voters _ := {v | v < 4}
  others _ := {4}
  up _ _ := {v | v < 4}
  vote := vote k
  seen v s _ := votes k s v
  result v s := if v < 4 then some (if apart k s then camp v else .g) else none
  has _ _ := Set.univ
  root _ _ := .g
  early _ := ∅
  received s v := if s = 1 then {⟨camp v, .g, full ∅ 0⟩} else ∅
  leaders _ := ∅

/-! ### Counting -/

/-- The votes of a slot are one of three sets. -/
theorem kinds (k s : Nat) (v : Fin 5) :
    (apart k s ∧ ballot k s v = fun x => if x < 4 ∧ camp x = camp v then some (camp x) else none) ∨
    (¬ apart k s ∧ on k s ∧ ballot k s v = fun x => if x < 4 then some (camp x) else none) ∨
    (¬ apart k s ∧ ¬ on k s ∧ ballot k s v = fun x => if x < 4 then some .g else none) := by
  by_cases h : apart k s
  · have ho : on k s := ⟨h.1, by have := h.2; omega⟩
    exact Or.inl ⟨h, by funext x; simp [ballot, vote, h, ho]⟩
  · by_cases ho : on k s
    · exact Or.inr (Or.inl ⟨h, ho, by funext x; simp [ballot, vote, h, ho]⟩)
    · exact Or.inr (Or.inr ⟨h, ho, by funext x; simp [ballot, vote, h, ho]⟩)

theorem heard_eq (f : Fin 5 → Option Blk) : heard {x : Fin 5 × Blk | f x.1 = some x.2} =
    ((Finset.univ.filter fun v => (f v).isSome : Finset (Fin 5)) : Set (Fin 5)) := by
  ext v
  simp [heard, Option.isSome_iff_exists]

theorem support_eq (f : Fin 5 → Option Blk) (C : Blk) :
    support {x : Fin 5 × Blk | f x.1 = some x.2} {x | f x.1 = some x.2} C =
      ((Finset.univ.filter fun v => ∃ X, f v = some X ∧ C ≤ X : Finset (Fin 5)) : Set (Fin 5)) := by
  ext v
  simp only [support, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  exact fun _ X Y hX hY => Option.some.inj (hX.symm.trans hY)

theorem opponents_eq (f : Fin 5 → Option Blk) (C : Blk) (t : Nat) :
    opponents (full {x : Fin 5 × Blk | f x.1 = some x.2} t) C =
      ((Finset.univ.filter fun v => ∃ X, f v = some X ∧ ¬ (X ≤ C ∨ C ≤ X) : Finset (Fin 5)) : Set (Fin 5)) := by
  ext v
  simp only [opponents, full, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, OneChain]
  exact ⟨fun h => h.elim id fun ⟨X, Y, hX, hY, hn⟩ => absurd (Option.some.inj (hX.symm.trans hY)) hn, Or.inl⟩

noncomputable def count : Nat → Set (Fin 5) → Nat := fun _ A => A.ncard

/-- What a node finds: its camp's block while the camps are apart, and else genesis. -/
theorem majority_iff (k s : Nat) (v : Fin 5) (C : Blk) :
    Majority count s (votes k s v) (votes k s v) C ↔ C ≤ if apart k s then camp v else .g := by
  unfold Majority votes count
  rw [heard_eq, support_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
  rcases kinds k s v with ⟨h, e⟩ | ⟨h, -, e⟩ | ⟨h, -, e⟩ <;> rw [e]
  · rw [ite_eq_left h]; clear h e; revert v C; decide
  · rw [ite_eq_right h]; clear h e; revert C; decide
  · rw [ite_eq_right h]; clear h e; revert C; decide

/-- Two of five are never half of the committee, so only genesis has half support. -/
theorem half (k s : Nat) (v : Fin 5) (C : Blk)
    (h : (Set.univ : Set (Fin 5)).ncard ≤ 2 * (support (votes k s v) (votes k s v) C).ncard) : C = .g := by
  have hu : (Set.univ : Set (Fin 5)).ncard = 5 := by rw [Set.ncard_univ]; simp
  unfold votes at h
  rw [hu, support_eq, Set.ncard_coe_finset] at h
  rcases kinds k s v with ⟨_, e⟩ | ⟨_, -, e⟩ | ⟨_, -, e⟩ <;> rw [e] at h <;> clear e <;> revert h
  · revert v C; decide
  · revert C; decide
  · revert C; decide

/-- The other camp is less than half of the committee, so a lock on the own block is tolerated. -/
theorem tolerated (k s : Nat) (v : Fin 5) (t : Nat) : Tolerated count (fun _ => Set.univ) s (look k s v t) (camp v) := by
  have hu : (Set.univ : Set (Fin 5)).ncard = 5 := by rw [Set.ncard_univ]; simp
  unfold Tolerated count look votes
  rw [Set.inter_univ, opponents_eq, hu, Set.ncard_coe_finset]
  rcases kinds k s v with ⟨_, e⟩ | ⟨_, -, e⟩ | ⟨_, -, e⟩ <;> rw [e] <;> clear e <;> revert v <;> decide

/-! ### Locks -/

/-- The notes of node `v` in this run. -/
theorem note_eq (k i : Nat) {v : Fin 5} (hv : v < 4) : (run k).notes v i = ⟨votes k i v, votes k i v, some (if apart k i then camp v else .g)⟩ := by
  unfold Run.notes
  rw [look_full (fun _ _ => rfl) fun _ _ => rfl]
  exact congrArg _ (ite_eq_left hv)

theorem view_eq (k : Nat) (v : Fin 5) (s : Nat) : (run k).view oneProposal v s = look k s v (4 * s + 5) := by
  have hb : ∀ s v S, (oneProposal (V := Fin 5) (B := Blk)).takes s v S ⊆ S := among_one
  have hq : ∀ Q ∈ (run k).received (s + 1) v, Q.votes = full ∅ 0 := by
    intro Q hQ
    simp only [run] at hQ
    split at hQ
    · obtain rfl := hQ; rfl
    · exact hQ.elim
  rw [view_full (fun _ _ => rfl) (fun _ _ => rfl) hb fun Q hQ => by rw [hq Q hQ]; rfl]
  refine congrArg (full · _) (Set.union_eq_self_of_subset_right ?_)
  rintro _ ⟨x, ⟨hQ, hx, _⟩, rfl⟩
  rw [hq _ (hb _ _ _ hQ)] at hx
  exact hx.elim

theorem used_eq (k : Nat) {v : Fin 5} (hv : v < 4) (s : Nat) : (run k).used oneProposal v s = look k s v (4 * s + 5) :=
  (used_view (P := simple count { writes := slowLocks k } oneProposal) (show v ∈ (run k).up s 5 from hv)).trans (view_eq k v s)

/-- The locks of both protocols. -/
structure Fits (k c : Nat) (Λ : Locks (Fin 5) Blk) : Prop where
  writes : Λ.writes = (slowLocks k).and (fastLocks count (fun _ => Set.univ) fun j _ => j + c)
  lowers : Λ.Lowers
  keeps : ∀ v s t L, L.block = camp v → (Λ.moves v s (look k s v t) L).block = camp v
  stays : ∀ v s L, Λ.trims v s L = L

/-- What a node is locked on. -/
theorem Fits.le {k c : Nat} {Λ : Locks (Fin 5) Blk} (h : Fits k c Λ) {v : Fin 5} (hv : v < 4) {s : Nat} {S : Look (Fin 5) Blk} :
    ∀ X ∈ (simple count Λ oneProposal).binds (run k) v s S, X ≤ camp v ∧ (2 * k ≤ s → X ≤ .g) := by
  rintro _ ⟨L, hL, rfl⟩
  obtain ⟨h0, j, h1, H, M, h2, h3, h4⟩ := moved_from h.lowers L hL
  rw [h.writes] at h2
  rcases h2 with ⟨_, hX, hl⟩ | ⟨_, _, _, hg⟩
  · obtain ⟨R, hR, hX⟩ := hX.2 j le_rfl (by omega)
    replace hR : ((run k).notes v j).result = some R := hR
    rw [note_eq k j hv] at hR
    obtain rfl := Option.some.inj hR
    by_cases ha : apart k j
    · rw [ite_eq_left ha] at hX
      exact ⟨h3.trans hX, fun hs => by have := ha.2; omega⟩
    · rw [ite_eq_right ha] at hX
      exact ⟨(h3.trans hX).trans (Or.inl rfl), fun _ => h3.trans hX⟩
  · have : count j Set.univ ≤ 2 * count j (support ((run k).notes v j).early ((run k).notes v j).all M.block) := hg.1.1.2
    rw [note_eq k j hv] at this
    rw [half k j v _ this] at h3
    exact ⟨h3.trans (Or.inl rfl), fun _ => h3⟩

theorem Fits.mem {k c : Nat} {Λ : Locks (Fin 5) Blk} (h : Fits k c Λ) {v : Fin 5} (hv : v < 4) {s : Nat} (h1 : k < s) (h2 : s < 2 * k) :
    camp v ∈ (simple count Λ oneProposal).binds (run k) v s (look k s v (4 * s + 5)) := by
  have stored : ∀ s D H, Λ.stored v D s H = H := fun s D H => by
    unfold Locks.stored
    split
    · rfl
    · exact (Set.image_congr fun L _ => h.stays v s L).trans (Set.image_id' _)
  have mem : ∀ {s L}, L ∈ Λ.next v ((run k).diary oneProposal v) s (Λ.held v ((run k).diary oneProposal v) s) ∪ Λ.writes s (fun i _ => (run k).notes v i)
      (Λ.trims v s '' Λ.next v ((run k).diary oneProposal v) s (Λ.held v ((run k).diary oneProposal v) s)) → s + 2 ≤ L.last → L ∈ Λ.held v ((run k).diary oneProposal v) (s + 1) :=
    fun h h' => ⟨by rw [stored]; exact h, h'⟩
  have key : ∀ s, k < s → s < 2 * k → ∃ L ∈ Λ.held v ((run k).diary oneProposal v) s, L.block = camp v ∧ L.last = k + k := by
    intro s
    induction s with
    | zero => omega
    | succ s ih =>
      intro h1 h2
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h' | rfl
      · obtain ⟨L, hL, hb, hl⟩ := ih h' (by omega)
        refine ⟨_, mem (Or.inl (by rw [Locks.next, ite_eq_left (show (((run k).diary oneProposal v).settles s) from hv)]; exact ⟨L, hL, rfl⟩)) ?_, ?_, (h.lowers.1 _ _ _ _).2.trans hl⟩
        · rw [(h.lowers.1 _ _ _ _).2]
          omega
        · rw [show ((run k).diary oneProposal v).used s = _ from used_eq k hv s]
          exact h.keeps v s _ L hb
      · refine ⟨⟨"slow", camp v, k + k⟩, mem (Or.inr ?_) ?_, rfl, rfl⟩
        · rw [h.writes]
          refine Or.inl ⟨rfl, ⟨by omega, fun i h3 h4 => ⟨camp v, ?_, le_rfl⟩⟩, rfl⟩
          change ((run k).notes v i).result = _
          rw [note_eq k i hv, ite_eq_left ⟨by omega, h3⟩]
        · change k + 2 ≤ k + k
          omega
  obtain ⟨L, hL, hb, -⟩ := key s h1 h2
  exact ⟨_, ⟨L, hL, rfl⟩, h.keeps v s _ L hb⟩

theorem fits_fast (k c : Nat) : Fits k c { writes := (slowLocks k).and (fastLocks count (fun _ => Set.univ) fun j _ => j + c) } :=
  ⟨rfl, (still _).1, fun _ _ _ _ h => h, fun _ _ _ => rfl⟩

theorem fits_held (k c : Nat) : Fits k c { writes := (slowLocks k).and (fastLocks count (fun _ => Set.univ) fun j _ => j + c), moves := fun _ => givingUp count fun _ => Set.univ } :=
  ⟨rfl, givingUpLowers _ _ _ _ _, fun v s t _ hL => (backTo_eq (hL ▸ tolerated k s v t)).trans hL, fun _ _ _ => rfl⟩

/-! ### The run follows the rules -/

variable {k c : Nat} {P : Parts (Fin 5) Blk} {Λ : Locks (Fin 5) Blk}

theorem camp_ne (v : Fin 5) : ¬ camp v ≤ Blk.g := by revert v; decide

/-- The head of a node: genesis in slot 1, its camp's block until slot `2 * k`, and then genesis. -/
theorem head (hP : Fits k c Λ) {v : Fin 5} (hv : v < 4) (s : Nat) :
    (run k).Head (simple count Λ oneProposal) v s ((run k).view oneProposal v s) (if 1 ≤ s ∧ s < 2 * k then camp v else .g) := by
  have maj : ∀ C, Majority count s ((run k).view oneProposal v s).resolved ((run k).view oneProposal v s).all C ↔ C ≤ if apart k s then camp v else .g := by
    intro C; rw [view_eq]; exact majority_iff k s v C
  by_cases h : 1 ≤ s ∧ s < 2 * k
  · rw [ite_eq_left h]
    refine ⟨fun X hX => (hP.le hv X hX).1, fun C hC _ => ?_, ?_⟩
    · have := (maj C).1 hC
      split at this
      · exact this
      · exact this.trans (Or.inl rfl)
    · by_cases ha : apart k s
      · exact Or.inr (Or.inr ((maj _).2 (by rw [ite_eq_left ha])))
      · exact Or.inr (Or.inl (view_eq k v s ▸ hP.mem hv (by unfold apart at ha; omega) (by omega)))
  · rw [ite_eq_right h]
    have ha : 2 ≤ k → ¬ apart k s := fun hk ha => h ⟨ha.1, by have := ha.2; omega⟩
    refine ⟨fun X hX => ?_, fun C hC _ => ?_, Or.inl rfl⟩
    · rcases Nat.eq_zero_or_pos s with rfl | h0
      · obtain ⟨_, ⟨L, hL, -⟩, -⟩ := hX
        exact hL.elim
      · exact (hP.le hv X hX).2 (by omega)
    · have := (maj C).1 hC
      rwa [ite_eq_right] at this
      rintro ⟨h1, h2⟩; omega

theorem follows (hk : 2 ≤ k) (hP : Fits k c Λ) :
    (run k).Follows (simple count Λ oneProposal) where
  tree := by unfold Tree OneChain; decide
  start v _ := ite_eq_right (t := camp v) (show ¬ on k 0 from fun h => absurd h.1 (by omega))
  genuine v s d x X hx := by
    have hx : (if x < 4 ∧ (apart k s → camp x = camp v) then some (vote k s x) else none) = some X := hx
    split at hx
    · rename_i h; exact ⟨Or.inl h.1, fun _ => (Option.some.inj hx).symm⟩
    · exact absurd hx.symm (Option.some_ne_none X)
  before _ _ _ _ := subset_rfl
  keeps _ _ _ _ _ _ _ := subset_rfl
  roots _ _ := rfl
  stores _ _ _ _ := subset_rfl
  climbs _ _ _ _ := le_rfl
  joined _ := subset_rfl
  results s v hv C := by
    rw [look_full (fun _ _ => rfl) fun _ _ => rfl]
    refine (majority_iff k s v C).trans ⟨fun h => ⟨_, ite_eq_left hv, h⟩, fun ⟨R, hR, h⟩ => ?_⟩
    obtain rfl := Option.some.inj ((ite_eq_left (show v < 4 from hv)).symm.trans hR)
    exact h
  asleep s v hv := ite_eq_right hv
  onParent s v Q hQ := by
    change Q ∈ (if s = 1 then _ else _) at hQ
    split at hQ
    · obtain rfl := hQ
      exact ⟨lt_of_le_not_ge (Or.inl rfl) (camp_ne v), trivial⟩
    · exact absurd hQ (Set.notMem_empty Q)
  votes s v hv := by
    refine ⟨_, head hP hv s, ?_, fun h => h.elim⟩
    rw [Run.open_all _ _ rfl]
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · refine Or.inl ⟨⟨camp v, .g, full ∅ 0⟩, rfl, ?_, ?_⟩
      · exact (ite_eq_right (by omega)).symm
      · exact ite_eq_left (show on k 1 from ⟨le_rfl, by omega⟩)
    · refine Or.inr ⟨fun Q hQ => ?_, ?_⟩
      · have hQ : (if s + 1 = 1 then _ else (∅ : Set (Proposal (Fin 5) Blk))) = {Q} := hQ
        rw [ite_eq_right (by omega)] at hQ
        exact absurd (hQ.superset rfl) (Set.notMem_empty Q)
      · change (if on k (s + 1) then camp v else .g) = _
        by_cases h : 1 ≤ s ∧ s < 2 * k
        · rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩]
        · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h0, by have := h'.2; omega⟩]
  proposes _ _ _ h := absurd h (Set.notMem_empty _)

theorem good {C : Count (Fin 5) Blk} (hs : C.size = count) {s : Nat} (h : k < s) : (run k).Good C s where
  blocks _ _ _ _ _ := trivial
  arrive x hx v _ := ite_eq_left ⟨hx, fun ha => by have := ha.2; omega⟩
  relay _ _ _ v _ w _ _ := by
    refine ⟨backed_of fun x hx => ?_, fun _ _ _ => trivial⟩
    have hx : (if x.1 < 4 ∧ (apart k s → camp x.1 = camp v) then some (vote k s x.1) else none) = some x.2 := hx
    have ha : ¬ apart k s := fun ha => by have := ha.2; omega
    simp only [ha, false_imp_iff, and_true] at hx
    change (if x.1 < 4 ∧ (apart k s → camp x.1 = camp w) then some (vote k s x.1) else none) = some x.2
    simp only [ha, false_imp_iff, and_true]
    exact hx
  earlier _ _ _ _ _ _ _ := trivial
  proposal _ h := absurd h (Set.notMem_empty _)
  majority := by
    have h1 : (run k).others s = (({4} : Finset (Fin 5)) : Set (Fin 5)) := by simp [run]
    have h2 : (run k).voters s = ((Finset.univ.filter fun v : Fin 5 => v < 4 : Finset (Fin 5)) : Set (Fin 5)) := by
      ext v; simp [run]
    rw [hs, h1, h2]
    unfold count
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    decide

end Camps

theorem notFaster : NotFaster := by
  intro k c hk
  have hu : (Set.univ : Set (Fin 5)).ncard = 5 := by rw [Set.ncard_univ]; simp
  refine ⟨Fin 5, Camps.Blk, inferInstance, inferInstance, inferInstance, fun _ => Set.univ, Camps.run k,
    Camps.follows hk (Camps.fits_held k c), Camps.follows hk (Camps.fits_fast k c),
    fun s hs => Camps.good rfl hs, fun s _ => ?_, 0, (by decide : (0 : Fin 5) < 4), 2, (by decide : (2 : Fin 5) < 4), ?_⟩
  · change 2 * ({4} : Set (Fin 5)).ncard < (Set.univ : Set (Fin 5)).ncard
    rw [hu, Set.ncard_singleton]
    omega
  · have h : ∀ v, (Camps.run k).vote (2 * k) v = Camps.camp v := fun v => ite_eq_left ⟨by omega, le_rfl⟩
    rw [h, h]
    unfold OneChain
    decide

theorem giveUp_ok {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} (hc : c ≤ k) : Claims V B k c :=
  claims FastLocks.fastWorks chainWorks Paper.numbersCount Paper.slowLocks_ok Paper.slowFair Paper.oneProposalOk
    givingUpLowers givingUpKeeps hc

end Consensus.Layers.GiveUp
end
