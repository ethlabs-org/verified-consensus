module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

public section

/-! # Goldilocks AC: the head walk

Facts about `ghost`, the walk behind every head: it only descends (each step goes to a child in
the walked tree), and it passes a block `C` when, at every block between its start and `C`, the
child towards `C` is the best eligible child; the walk then ends at a descendant of `C`, given
enough steps (one per slot between the start and `C`, since slots increase along parent edges
in a coherent set). The vote-transfer lemmas (A1.2–A1.4, A1.8) supply the best-child condition
from their counting arguments. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}

/-- The best of a set by score (ties by root) is unique. -/
theorem IsBest.unique {score : Blk sp.n FGP → Nat} {S : Set (Blk sp.n FGP)} {C D : Blk sp.n FGP}
    (hC : IsBest sp score S C) (hD : IsBest sp score S D) : C = D := by
  by_contra hne
  rcases hC.2 D hD.1 (Ne.symm hne) with h | ⟨h, h'⟩ <;>
    rcases hD.2 C hC.1 hne with h₂ | ⟨h₂, h₂'⟩ <;> omega

/-- A walk whose start has a best child goes there. -/
private theorem ghost_of_best {T : Set (Blk sp.n FGP)} {sc : Blk sp.n FGP → Nat}
    {el : Blk sp.n FGP → Prop} {a C : Blk sp.n FGP}
    (hC : IsBest sp sc {B | B ∈ T ∧ B.parent = some a.root ∧ el B} C) (f : Nat) :
    ghost sp T sc el (f + 1) a = ghost sp T sc el f C := by
  rw [ghost, dite_eq_left_of_eq_true (eq_true ⟨C, hC⟩),
    IsBest.unique (Exists.choose_spec ⟨C, hC⟩) hC]

/-- A walk whose start has no best child stays there. -/
private theorem ghost_of_no_best {T : Set (Blk sp.n FGP)} {sc : Blk sp.n FGP → Nat}
    {el : Blk sp.n FGP → Prop} {a : Blk sp.n FGP}
    (h : ¬ ∃ C, IsBest sp sc {B | B ∈ T ∧ B.parent = some a.root ∧ el B} C) (f : Nat) :
    ghost sp T sc el f a = a := by
  cases f with
  | zero => rfl
  | succ f => simp only [ghost, h, ↓reduceDIte]

/-- **The walk passes `C`.** In a coherent `S ⊇ tree` with `tree` finite, a walk from `a ⪯ C`
with at least as many steps as there are blocks of `tree` strictly above `a` and at or below
`C`, at each block `X` with `a ⪯ X ≺ C` of which the best eligible child of the walked tree is
an ancestor of `C`, ends at a descendant of `C`. -/
theorem anc_ghost_of_best {S tree : Set (Blk sp.n FGP)} (hS : Coherent S) (hT : tree ⊆ S)
    (hfin : tree.Finite) {score : Blk sp.n FGP → Nat} {eligible : Blk sp.n FGP → Prop}
    {C : Blk sp.n FGP} (hC : C ∈ S) (fuel : Nat) {a : Blk sp.n FGP} (haC : Anc S a C)
    (hfuel : {X | X ∈ tree ∧ Anc S a X ∧ Anc S X C ∧ X ≠ a}.ncard ≤ fuel)
    (hbest : ∀ X, Anc S a X → Anc S X C → X ≠ C → ∃ Cx,
      IsBest sp score {B | B ∈ tree ∧ B.parent = some X.root ∧ eligible B} Cx ∧ Anc S Cx C) :
    Anc S C (ghost sp tree score eligible fuel a) := by
  induction fuel using Nat.strong_induction_on generalizing a with
  | _ fuel ih =>
    by_cases he : a = C
    · subst he
      exact anc_ghost hT fuel hC
    obtain ⟨Cx, hbx, hxC⟩ := hbest a Relation.ReflTransGen.refl haC he
    have ha : a ∈ S := (Anc.mem haC he).1
    have hslot : a.slot < Cx.slot := hS.2 a ha Cx (hT hbx.1.1) hbx.1.2.1
    have hax : Anc S a Cx := Relation.ReflTransGen.single ⟨ha, hT hbx.1.1, hbx.1.2.1⟩
    -- one block fewer remains above `Cx`: `Cx` itself
    have hlt : {X | X ∈ tree ∧ Anc S Cx X ∧ Anc S X C ∧ X ≠ Cx}.ncard <
        {X | X ∈ tree ∧ Anc S a X ∧ Anc S X C ∧ X ≠ a}.ncard := by
      refine Set.ncard_lt_ncard ⟨fun X ⟨hX, hCxX, hXC, _⟩ => ⟨hX, hax.trans hCxX, hXC, ?_⟩,
        fun h => (h ⟨hbx.1.1, hax, hxC, ?_⟩).2.2.2 rfl⟩ (hfin.subset fun X hX => hX.1)
      · rintro rfl
        exact hslot.not_ge (Anc.slot_le hS hCxX).1
      · rintro rfl
        exact lt_irrefl _ hslot
    cases fuel with
    | zero => omega
    | succ f =>
      rw [ghost_of_best hbx]
      exact ih f (Nat.lt_succ_self f) hxC (by omega) fun X haX => hbest X (hax.trans haX)

/-- **Walks compose**: `k + m` steps from `a` are `m` steps from where `k` steps from `a` end. -/
theorem ghost_add {T : Set (Blk sp.n FGP)} {sc : Blk sp.n FGP → Nat} {el : Blk sp.n FGP → Prop}
    (k m : Nat) (a : Blk sp.n FGP) :
    ghost sp T sc el (k + m) a = ghost sp T sc el m (ghost sp T sc el k a) := by
  induction k generalizing a with
  | zero => rw [Nat.zero_add, ghost]
  | succ k ih =>
    by_cases h : ∃ C, IsBest sp sc {B | B ∈ T ∧ B.parent = some a.root ∧ el B} C
    · obtain ⟨C, hC⟩ := h
      rw [Nat.add_right_comm, ghost_of_best hC, ghost_of_best hC, ih]
    · simp only [ghost_of_no_best h]

/-- **A stopped walk stays**: once the walk has no best child, more fuel does not move it. -/
theorem ghost_fuel_stable {T : Set (Blk sp.n FGP)} {sc : Blk sp.n FGP → Nat}
    {el : Blk sp.n FGP → Prop} {f f' : Nat} (hf : f ≤ f') {a : Blk sp.n FGP}
    (h : ¬ ∃ C, IsBest sp sc {B | B ∈ T ∧ B.parent = some (ghost sp T sc el f a).root ∧ el B} C) :
    ghost sp T sc el f' a = ghost sp T sc el f a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hf
  rw [ghost_add, ghost_of_no_best h]

set_option linter.unusedVariables false in
/-- **The voter's walk follows the proposer's to `P`.** Two walks from `D`: the first ends at `Q`
and stops there; at every block it visits before `Q`, the first walk's best child is also the
second walk's best child (the eligible sets and scores may differ between the two views: competitor
scores and the frames' viability can change between the proposal and the vote). At `Q` the second
walk's only eligible child is `P`, where it stops. Then the second walk ends at `P` (with one more
step). -/
theorem ghost_follow {T₁ T₂ : Set (Blk sp.n FGP)} {sc₁ sc₂ : Blk sp.n FGP → Nat}
    {el₁ el₂ : Blk sp.n FGP → Prop} {Q P : Blk sp.n FGP} (f : Nat) (D : Blk sp.n FGP)
    (h₁ : ghost sp T₁ sc₁ el₁ f D = Q)
    (hstop : ¬ ∃ C, IsBest sp sc₁ {B | B ∈ T₁ ∧ B.parent = some Q.root ∧ el₁ B} C)
    (hstep : ∀ k < f, ghost sp T₁ sc₁ el₁ k D ≠ Q →
      ∀ C, IsBest sp sc₁ {B | B ∈ T₁ ∧ B.parent = some (ghost sp T₁ sc₁ el₁ k D).root ∧ el₁ B} C →
        IsBest sp sc₂ {B | B ∈ T₂ ∧ B.parent = some (ghost sp T₁ sc₁ el₁ k D).root ∧ el₂ B} C)
    (hQ : P ∈ {B | B ∈ T₂ ∧ B.parent = some Q.root ∧ el₂ B} ∧
      ∀ B ∈ {B | B ∈ T₂ ∧ B.parent = some Q.root ∧ el₂ B}, B = P)
    (hP : ¬ ∃ C, IsBest sp sc₂ {B | B ∈ T₂ ∧ B.parent = some P.root ∧ el₂ B} C) :
    ghost sp T₂ sc₂ el₂ (f + 1) D = P := by
  have hend (f : Nat) : ghost sp T₂ sc₂ el₂ (f + 1) Q = P := by
    rw [ghost_of_best (C := P) ⟨hQ.1, fun B hB hne => absurd (hQ.2 B hB) hne⟩, ghost_of_no_best hP]
  induction f generalizing D with
  | zero =>
    rw [ghost] at h₁
    exact h₁ ▸ hend 0
  | succ f ih =>
    by_cases hDQ : D = Q
    · exact hDQ ▸ hend _
    -- walk 1 moves from `D` to its best child `C`
    obtain ⟨C, hC⟩ : ∃ C, IsBest sp sc₁ {B | B ∈ T₁ ∧ B.parent = some D.root ∧ el₁ B} C := by
      by_contra h
      exact hDQ ((ghost_of_no_best h _).symm.trans h₁)
    have h0 := hstep 0 (Nat.succ_pos f)
    simp only [ghost] at h0
    rw [ghost_of_best (h0 hDQ C hC)]
    refine ih C ((ghost_of_best hC f).symm.trans h₁) fun k hk => ?_
    have := hstep (k + 1) (Nat.succ_lt_succ hk)
    rwa [ghost_of_best hC] at this

/-- One step of a walk that has a best child. -/
theorem ghost_succ_of_best {T : Set (Blk sp.n FGP)} {sc : Blk sp.n FGP → Nat}
    {el : Blk sp.n FGP → Prop} (m : Nat) (a : Blk sp.n FGP) {C : Blk sp.n FGP}
    (hC : IsBest sp sc {B | B ∈ T ∧ B.parent = some (ghost sp T sc el m a).root ∧ el B} C) :
    ghost sp T sc el (m + 1) a = C := by
  rw [ghost_add m 1, ghost_of_best hC, ghost]

/-- **A walk with at least as many steps as its tree has blocks has stopped**: its end has no best
child (each step goes to a child of a larger slot in the tree). -/
theorem ghost_stopped {S T : Set (Blk sp.n FGP)} (hS : Coherent S) (hT : T ⊆ S) (hfin : T.Finite)
    {sc : Blk sp.n FGP → Nat} {el : Blk sp.n FGP → Prop} {f : Nat} (hf : T.ncard ≤ f)
    (a : Blk sp.n FGP) :
    ¬ ∃ C, IsBest sp sc {B | B ∈ T ∧ B.parent = some (ghost sp T sc el f a).root ∧ el B} C := by
  -- `M` holds the children of `a` and the blocks of a slot above such a child's
  have key : ∀ f a, ∀ M ⊆ T, M.ncard ≤ f → (∀ C ∈ T, C.parent = some a.root →
      C ∈ M ∧ {X | X ∈ T ∧ C.slot < X.slot} ⊆ M) →
      ¬ ∃ C, IsBest sp sc {B | B ∈ T ∧ B.parent = some (ghost sp T sc el f a).root ∧ el B} C := by
    intro f
    induction f using Nat.strong_induction_on with
    | _ f ih =>
      intro a M hMT hMf hM
      by_cases h : ∃ C, IsBest sp sc {B | B ∈ T ∧ B.parent = some a.root ∧ el B} C
      swap
      · rwa [ghost_of_no_best h]
      obtain ⟨C, hC⟩ := h
      obtain ⟨hCM, hsub⟩ := hM C hC.1.1 hC.1.2.1
      have hlt := Set.ncard_lt_ncard ⟨hsub, fun h => lt_irrefl _ (h hCM).2⟩ (hfin.subset hMT)
      cases f with
      | zero => omega
      | succ f =>
        rw [ghost_of_best hC]
        refine ih f (Nat.lt_succ_self f) C {X | X ∈ T ∧ C.slot < X.slot} (fun X hX => hX.1)
          (by omega) fun D hD hp => ?_
        have hs := hS.2 C (hT hC.1.1) D (hT hD) hp
        exact ⟨⟨hD, hs⟩, fun X hX => ⟨hX.1, hs.trans hX.2⟩⟩
  exact key f a T subset_rfl hf fun C hC _ => ⟨hC, fun X hX => hX.1⟩

/-- **A walk visits every block between its start and its end** (in a coherent `S ⊇ tree`). -/
theorem ghost_visits {S tree : Set (Blk sp.n FGP)} (hS : Coherent S) (hT : tree ⊆ S)
    {sc : Blk sp.n FGP → Nat} {el : Blk sp.n FGP → Prop} (f : Nat) {a X : Blk sp.n FGP}
    (haX : Anc S a X) (hX : Anc S X (ghost sp tree sc el f a)) :
    ∃ k ≤ f, ghost sp tree sc el k a = X := by
  induction f generalizing a with
  | zero => exact ⟨0, le_rfl, by simp only [ghost] at hX ⊢; exact Anc.antisymm hS haX hX⟩
  | succ f ih =>
    by_cases hXa : X = a
    · exact ⟨0, Nat.zero_le _, hXa.symm⟩
    have ha : a ∈ S := (Anc.mem haX (Ne.symm hXa)).1
    by_cases h : ∃ C, IsBest sp sc {B | B ∈ tree ∧ B.parent = some a.root ∧ el B} C
    swap
    · rw [ghost_of_no_best h] at hX
      exact absurd (Anc.antisymm hS haX hX) (Ne.symm hXa)
    obtain ⟨C, hC⟩ := h
    rw [ghost_of_best hC] at hX
    have hCX : Anc S C X := by
      rcases Anc.total hS hX (anc_ghost hT f (hT hC.1.1)) with h | h
      · obtain rfl | ⟨Z, hXZ, hZC⟩ := (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h
        · exact Relation.ReflTransGen.refl
        · obtain rfl : Z = a := hS.1 hZC.1 ha (Option.some.inj (hZC.2.2.symm.trans hC.1.2.1))
          exact absurd (Anc.antisymm hS haX hXZ) (Ne.symm hXa)
      · exact h
    obtain ⟨k, hk, hg⟩ := ih hCX hX
    exact ⟨k + 1, Nat.succ_le_succ hk, (ghost_of_best hC k).trans hg⟩

end Consensus.Goldilocks.AC

end
