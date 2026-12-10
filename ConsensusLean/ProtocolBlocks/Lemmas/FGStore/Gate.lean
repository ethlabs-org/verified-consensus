module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

public section

/-! # The gate holds for every block of `K`

A block enters `K` (by `fg_on_block` or by `keep`) only when every root that its gate names
(`gated`: the timeouts at its parent state's height) is kept, and `K` and the states of its
roots never change afterwards. So on a reachable store the gate of every kept block still holds
(`Reachable.kept_gate`), and for a held block read against its parent's `Σ.σ`
(`Reachable.tree_gate`): the witness of a progress-counting timeout on a held chain is kept. -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type}

/-- A root kept before an admission under a new root stays kept. -/
private theorem isSome_update {k : Nat → Option (NodeBlock P ACP)} {r w : Nat}
    {B : NodeBlock P ACP} (h : (k w).isSome) : (Function.update k r (some B) w).isSome := by
  rw [Function.update_apply]
  split_ifs
  · rfl
  · exact h

/-- **The gate of a kept block holds.** -/
theorem Reachable.kept_gate {acp₀ : ACP} {st : Store P ACP} (hr : st.Reachable acp₀) :
    ∀ B ∈ st.keptSet, ∀ pr, B.parent = some pr →
      ∀ w ∈ gated (st.keptσ pr) B.fgView, (st.kept w).isSome := by
  induction hr with
  | refl =>
    intro B hB pr hp
    rw [mem_init_keptSet.1 hB] at hp
    cases hp
  | @tail s s' hs hstep ih =>
    -- the roots kept before a step keep their state
    have keptσ_old : ∀ {B₀ : NodeBlock P ACP} {σ₀ : FG.ChainState P.n} {r : Nat},
        s.kept B₀.root = none → (s.kept r).isSome →
        Function.update s.keptσ B₀.root σ₀ r = s.keptσ r := fun h0 hr' => by
      rw [Function.update_of_ne]
      rintro rfl
      rw [h0] at hr'
      cases hr'
    -- an old kept block's parent is kept
    have parent_kept : ∀ B ∈ s.keptSet, ∀ pr, B.parent = some pr → (s.kept pr).isSome := by
      intro B hB pr hp
      rcases Reachable.kept_step hs hB with rfl | ⟨A, hA, hpA, -⟩
      · cases hp
      · rw [hpA] at hp
        cases hp
        exact Option.isSome_iff_exists.2 ⟨A, hA⟩
    rcases hstep with ⟨B₀, hon⟩ | ⟨B₀, -, hkp⟩ | ⟨a, rfl⟩
    · obtain ⟨pr₀, σ₀, hp₀, -, hpr₀, -, -, -⟩ := onBlock_eq_some hon
      obtain ⟨hnew, hprk, hgate⟩ := onBlock_kept_guards hon hp₀
      obtain ⟨hk, hkσ⟩ := onBlock_kept hon
      rw [onBlock_keptSet hon]
      rintro B (rfl | hB) pr hp
      · rw [hp₀] at hp
        cases hp
        intro w hw
        rw [hkσ, keptσ_old hnew hprk] at hw
        obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 hpr₀
        rw [Reachable.keptσ_eq hs hX] at hw
        rw [hk]
        exact isSome_update (hgate w hw)
      · intro w hw
        rw [hkσ, keptσ_old hnew (parent_kept B hB pr hp)] at hw
        rw [hk]
        exact isSome_update (ih B hB pr hp w hw)
    · obtain ⟨pr₀, σ₀, hp₀, hnew, hprk, hgate, -, rfl⟩ := keep_eq_some hkp
      rw [keptSet_update hnew rfl]
      rintro B (rfl | hB) pr hp
      · rw [hp₀] at hp
        cases hp
        intro w hw
        dsimp only at hw ⊢
        rw [keptσ_old hnew hprk] at hw
        exact isSome_update (hgate w hw)
      · intro w hw
        dsimp only at hw ⊢
        rw [keptσ_old hnew (parent_kept B hB pr hp)] at hw
        exact isSome_update (ih B hB pr hp w hw)
    · obtain ⟨atts, he⟩ := s.onAttestation_eq a
      rw [he]
      exact ih

/-- **The gate of a held block holds against its parent's `Σ.σ`**: every timeout at the parent
state's height on a held block names a kept root. -/
theorem Reachable.tree_gate {acp₀ : ACP} {st : Store P ACP} (hr : st.Reachable acp₀)
    {A B : NodeBlock P ACP} (hB : B ∈ st.tree) (hA : A ∈ st.tree) (hp : B.parent = some A.root) :
    ∀ w ∈ gated (st.σ A.root) B.fgView, (st.kept w).isSome := by
  rw [← hr.keptσ_eq (r := A.root) hA]
  exact hr.kept_gate B (hr.tree_subset_kept hB) A.root hp

end Consensus.Goldilocks.Store

end
