module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockKeepStep
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.UnlockTargetSelf
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt

public section

/-! # Goldilocks AC: the opponents of the view that `unlock` reads

The O-form of the unlock premise of `mem_step_locks_of_keep_view`.
The view `unlockView A Φ t c` of an AC call `c` is built from votes of pools and
from the votes and support entries of the blocks of `Φ.tree`. So, for a vote set `S` that holds
these votes, its votes and its support lie in `S`, and its opponents lie in the opponents of the
view `⟨S, S⟩`.
`unlockView_subset_post`: `S` holds the pools of `A` and of the state after the call, and the
counted declarations of the blocks of `Φ.tree` whose validator equivocates in one of these pools
(a declaration counts only when its pool holds it or its validator equivocates there).
`heldVotes A A' Φ` holds these, except the declarations of validators equivocating only in the
pool of `A`; `unlockTarget_unlockView_held_of_honest_slot` handles those for honest voters.

Then `2 · |O| < n` and `opponents(Φ, ⟨S, S⟩, s, B) ⊆ O` give `unlockTarget = B` (for honest
voters, `unlockTarget_unlockView_held_of_honest_slot` in `OpponentsHonest`). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {Φ : Frm sp.n FGP} {t : Time}

/-- The votes and the support of a pool view lie in a set that holds the pools. -/
private theorem voteViewList_subset {A : ACState sp.n} {σ : Int} {cutoff : ETime}
    {S : Set (Vote sp.n)} (hpool : ∀ τ, ∀ v ∈ A.pool τ, v ∈ S) :
    (View.ofLists (voteViewList A Φ σ cutoff)).votes ⊆ S ∧
      (View.ofLists (voteViewList A Φ σ cutoff)).support ⊆ S := by
  have hp : ∀ v ∈ A.poolAt σ, v ∈ S := by
    intro v hv
    unfold ACState.poolAt at hv
    split_ifs at hv
    · exact absurd hv List.not_mem_nil
    · exact hpool _ v hv
  have hv : (View.ofLists (voteViewList A Φ σ cutoff)).votes ⊆ S :=
    fun v hv => hp v (List.mem_of_mem_filter hv)
  exact ⟨hv, fun v h => hv (List.mem_of_mem_filter h)⟩

/-- The votes and the support of the merged vote view lie in a set that holds the pools of `A`
and the counted declarations of the slot-`s` blocks of `Φ.tree` whose validator equivocates in
the pool of `A` (a counted declaration that the pool holds is a pool vote). -/
private theorem mergedVoteView_subset {A : ACState sp.n} {s : Nat} {S : Set (Vote sp.n)}
    (hpool : ∀ τ, ∀ v ∈ A.pool τ, v ∈ S)
    (htree : ∀ C ∈ Φ.tree, C.slot = s → ∀ v ∈ declaredHeadVotes C,
      v.val ∈ equivocators {w | w ∈ A.pool v.slot} → v ∈ S) :
    (mergedVoteView sp A Φ s).votes ⊆ S ∧ (mergedVoteView sp A Φ s).support ⊆ S := by
  have hb := voteViewList_subset (Φ := Φ) (σ := (s : Int) - 1)
    (cutoff := ETime.of (freeze sp s)) hpool
  have hv : (mergedVoteView sp A Φ s).votes ⊆ S := by
    rintro v (hv | ⟨C, hC, hCs, hv, hcount⟩)
    · exact hb.1 hv
    · simp only [ShouldCountDeclaredVote, ACState.poolAt_natCast] at hcount
      exact hcount.elim (hpool _ v) (htree C hC hCs v hv)
  refine ⟨hv, ?_⟩
  rintro v (h | ⟨C, hC, hCs, -, hc, -⟩)
  · exact hb.2 h
  · exact hv (Or.inr ⟨C, hC, hCs, hc⟩)

/-- **The view of a call lies in the votes held before and after it.** The votes and the support
of `unlockView A Φ t c` lie in a set `S` that holds the pools of `A`, the pools of the state
after the call, and the counted declarations of the slot-`slot(t)` blocks of `Φ.tree` whose
validator equivocates in the pool before or after the call. -/
theorem unlockView_subset_post (self : Fin sp.n) {A : ACState sp.n}
    (c : (goldilocksAC sp FGP).Call) {S : Set (Vote sp.n)}
    (hpre : ∀ τ, ∀ v ∈ A.pool τ, v ∈ S)
    (hpost : ∀ τ, ∀ v ∈ ((goldilocksAC sp FGP).step self A Φ t c).1.pool τ, v ∈ S)
    (htree : ∀ C ∈ Φ.tree, C.slot = sp.slot t → ∀ v ∈ declaredHeadVotes C,
      v.val ∈ equivocators {w | w ∈ A.pool v.slot} ∨
        v.val ∈ equivocators {w | w ∈ ((goldilocksAC sp FGP).step self A Φ t c).1.pool v.slot} →
      v ∈ S) :
    (unlockView A Φ t c).votes ⊆ S ∧ (unlockView A Φ t c).support ⊆ S := by
  have hpre' := fun C hC hCs v hv he => htree C hC hCs v hv (Or.inl he)
  -- the input `P` of a call's `try_vote` holds only votes held after the call
  have hpost' (P : ACState sp.n) (hP : (tryVote sp self P Φ t).1 =
      ((goldilocksAC sp FGP).step self A Φ t c).1) :
      (mergedVoteView sp P Φ (sp.slot t)).votes ⊆ S ∧
        (mergedVoteView sp P Φ (sp.slot t)).support ⊆ S := by
    have hg := grows_tryVote (sp := sp) self P Φ t
    rw [hP] at hg
    exact mergedVoteView_subset (fun τ x hx => hpost τ x (hg.mem hx)) fun C hC hCs v hv he =>
      htree C hC hCs v hv (Or.inr (equivocators_mono (fun w hw => hg.mem hw) he))
  cases c with
  | tick => rw [unlockView_tick]; exact mergedVoteView_subset hpre hpre'
  | proposal => rw [unlockView_proposal]; exact voteViewList_subset hpre
  | toFG => rw [unlockView_toFG]; exact mergedVoteView_subset hpre hpre'
  | restart => rw [unlockView_restart]; exact mergedVoteView_subset hpre hpre'
  | message v => rw [unlockView_message]; exact hpost' _ rfl
  | block C => rw [unlockView_block]; exact hpost' _ rfl

/-- The votes held across a call from `A` to `A'` with frame `Φ`: the votes of the pools of `A`
and of `A'`, and the declarations of the blocks of `Φ.tree` whose validator
equivocates in the pool of `A'` of the entry's slot. -/
def heldVotes (A A' : ACState sp.n) (Φ : Frm sp.n FGP) : Set (Vote sp.n) :=
  {v | (∃ τ, v ∈ A.pool τ) ∨ (∃ τ, v ∈ A'.pool τ) ∨
    ((∃ C ∈ Φ.tree, v ∈ declaredHeadVotes C) ∧
      v.val ∈ equivocators {w | w ∈ A'.pool v.slot})}

theorem mem_heldVotes {A A' : ACState sp.n} {v : Vote sp.n} : v ∈ heldVotes A A' Φ ↔
    (∃ τ, v ∈ A.pool τ) ∨ (∃ τ, v ∈ A'.pool τ) ∨
      ((∃ C ∈ Φ.tree, v ∈ declaredHeadVotes C) ∧
        v.val ∈ equivocators {w | w ∈ A'.pool v.slot}) :=
  Iff.rfl

end Consensus.Goldilocks.AC

end
