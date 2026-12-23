module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote

public section

/-! # Goldilocks AC: where a saved result comes from

`saved[j]` is written only by the update of slot `j` (`update_confirmation`, at `t_j + 6Δ`, from
a joined state), with the root of its result, and a restart clears it: a saved root at an honest
node is the root of the result of that node's update of slot `j` at an earlier cut
(`saved_result`). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {ini : Fin sp.n → ACState sp.n}

/-- `update_confirmation` of slot `s` writes `saved[s]` with the root of its result and keeps
the other saved results. -/
private theorem sv_update (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) (s : Nat) :
    (updateConfirmation sp A Φ t s).saved =
      Function.update A.saved s ((getConfirmation sp A Φ s).map Block.root) := by
  unfold updateConfirmation
  dsimp only
  split
  · rfl
  · split_ifs <;> first | rfl | rw [updateLatestConfirmed_state]

/-- The state after a call of an honest node. -/
private theorem post_step (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt x i ℓ) :
    tr.state x (i + 1) =
      ((goldilocksAC sp FGP).step x (tr.state x i) ℓ.frame (tr.time i) ℓ.call).1 := by
  obtain ⟨rfl, hℓ⟩ := hc
  rw [hr.exec i ℓ hℓ hx]
  simp [Trace.state, hℓ]

/-- One cut keeps `saved[j]`, or is a restart, which clears it, or is the update of slot `j`,
which writes its result. -/
private theorem saved_step (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {x : Fin sp.n} (hx : x ∈ H) (i j : Nat) :
    (tr.state x (i + 1)).saved j = (tr.state x i).saved j ∨
      (tr.RestartAt x i ∧ (tr.state x (i + 1)).saved j = none) ∨
      ∃ ℓ, UpdateAt tr x i j ℓ ∧ (tr.state x (i + 1)).saved j =
        (getConfirmation sp (tr.state x i) ℓ.frame j).map Block.root := by
  by_cases hn : tr.node i = x ∧ tr.label i ≠ none
  swap
  · rw [Trace.state, ite_eq_right hn]
    exact Or.inl rfl
  obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hn.2
  have hc : tr.CallAt x i ℓ := ⟨hn.1, hℓ⟩
  rw [post_step hr hx hc]
  cases hcall : ℓ.call with
  | tick =>
    change (acOnTick sp x _ ℓ.frame _).1.saved j = _ ∨ _ ∨ ∃ ℓ', _ ∧
      (acOnTick sp x _ ℓ.frame _).1.saved j = _
    rw [acOnTick_state_eq_phases]
    dsimp only
    split_ifs with hj hu hv hv
    · linarith [hu.1.symm.trans hv, sp.toParams.hΔ]
    · rw [sv_update]
      by_cases hjσ : j = sp.slot (tr.time i) - 1
      · subst hjσ
        refine Or.inr (Or.inr ⟨ℓ, ⟨hc, hcall, ?_, hj⟩, Function.update_self ..⟩)
        have e := hu.1
        simp only [ACParams.ts] at e ⊢
        rw [show ((sp.slot (tr.time i) - 1 : Nat) : Int) = (sp.slot (tr.time i) : Int) - 1 by omega]
        linarith
      · exact Or.inl (Function.update_of_ne (by exact_mod_cast hjσ) _ _)
    · rw [tryVote_state]
      exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  | proposal =>
    exact Or.inl (congrArg (ACState.saved · (j : Int)) (acProposal_state sp _ ℓ.frame (tr.time i)))
  | toFG => exact Or.inl (congrArg (ACState.saved · (j : Int)) (acToFG_state _ ℓ.frame (tr.time i)))
  | message m =>
    left
    change (tryVote sp x _ ℓ.frame _).1.saved j = _
    rw [tryVote_state, optimisticConfirmation_state, admitVote_state]
  | block B =>
    left
    change (tryVote sp x _ ℓ.frame _).1.saved j = _
    rw [tryVote_state, optimisticConfirmation_state]
    rfl
  | restart => exact Or.inr (Or.inl ⟨⟨ℓ, hc, hcall⟩, rfl⟩)

/-- **A saved result comes from the node's update.** When the state of an honest node before cut `i`
has `saved[j] = r`, the node's update of slot `j` at an earlier cut had a result with root `r`; from
starts up to the vote permission. -/
theorem saved_result
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {x : Fin sp.n}
    (hx : x ∈ H) (i j : Nat) {r : Nat} (h : (tr.state x i).saved j = some r) :
    ∃ k < i, ∃ C CV, ResultAt tr x k j C CV ∧ C.root = r := by
  induction i with
  | zero =>
    change (tr.init x).saved j = some r at h
    obtain ⟨m, hm⟩ := voteStart_iff.1 (hini x)
    rw [hr.init x hx, hm] at h
    cases h
  | succ i ih =>
    rcases saved_step hr hx i j with hs | ⟨-, hs⟩ | ⟨ℓ, hu, hs⟩ <;> rw [hs] at h
    · obtain ⟨k, hk, hk'⟩ := ih h
      exact ⟨k, hk.trans (Nat.lt_succ_self i), hk'⟩
    · cases h
    · obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨i, Nat.lt_succ_self i, C, _, ⟨ℓ, hu, hC, rfl⟩, rfl⟩

/-- **The state after an update** of slot `j` at cut `i` is `update_confirmation` of slot `j` on
the state before it. -/
theorem state_after_update (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {i j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hu : UpdateAt tr x i j ℓ) :
    tr.state x (i + 1) = updateConfirmation sp (tr.state x i) ℓ.frame (tr.time i) j := by
  obtain ⟨hc, hcall, ht, hj⟩ := hu
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  have h6 : tr.time i = sp.ts ((j + 1 : Nat) : Int) + 2 * sp.Δ := by
    rw [ht]; simp only [ACParams.ts]; push_cast; ring
  have hsl : sp.slot (tr.time i) = j + 1 := slot_of_mem sp (j + 1) (by rw [h6]; linarith)
    (by rw [h6]; simp only [ACParams.ts]; push_cast; linarith)
  have hne : ¬ tr.time i = sp.ts ((j + 1 : Nat) : Int) + sp.Δ := by rw [h6]; intro h; linarith
  rw [post_step hr hx hc, hcall]
  change (acOnTick sp x (tr.state x i) ℓ.frame (tr.time i)).1 = _
  rw [acOnTick_state_eq_phases]
  rw [ite_eq_right (not_not.2 hj)]
  simp only [hsl]
  rw [ite_eq_right hne, ite_eq_left ⟨h6, Nat.succ_pos j⟩, Nat.add_sub_cancel]

/-- **The update writes its slot's saved result.** After the update of slot `j` at cut `i`,
`saved[j]` is the root of its result, the other saved results unchanged. -/
theorem saved_after_update (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {i j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hu : UpdateAt tr x i j ℓ) :
    (tr.state x (i + 1)).saved =
      Function.update (tr.state x i).saved j
        ((getConfirmation sp (tr.state x i) ℓ.frame j).map Block.root) := by
  rw [state_after_update hr hx hu, sv_update]

/-- **Without a restart, `saved[j]` changes only at an update of slot `j`.** -/
theorem saved_step_of_not_restart (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {x : Fin sp.n} (hx : x ∈ H) (i j : Nat) (hnr : ¬ tr.RestartAt x i) :
    (tr.state x (i + 1)).saved j = (tr.state x i).saved j ∨
      ∃ ℓ, UpdateAt tr x i j ℓ ∧ (tr.state x (i + 1)).saved j =
        (getConfirmation sp (tr.state x i) ℓ.frame j).map Block.root := by
  exact (saved_step hr hx i j).imp_right fun h => h.resolve_left fun h => hnr h.1

end Consensus.Goldilocks.AC

end
