module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote

public section

/-! # Goldilocks AC: a lock that every lock function keeps in place

The "keep" half of the AC lock step. Take a lock `l` held before
a call at time `t` with frame `Φ`, on a block `B` of the tree, with these conditions:

* `l` does not expire at `t`: `slot(t) ≤ l.expiry` (`Lock.LiveAt`, `live_locks`);
* `B` is its own viable ancestor in `Φ` (`live_locks` moves it to `B`);
* `unlock` does not move it: `slot(t) − 1 ≤ l.slot`, or `unlockTarget(Φ, V, slot(t) − 1, B) = B`
  for the view `V` that the call reads (`unlock` moves only locks of a slot below `slot(t) − 1`, to
  their `unlockTarget`).

Then `l` itself is held after the call (`mem_step_locks_of_keep_view`): the optimistic
confirmation, the confirmation update and `try_vote` keep it, and a restart keeps all locks (A0.7).

`opponents` contains the equivocators of the view, so `unlockTarget … B = B` for every view holds in
general only for `B = Φ.F`. `unlockView` names the view that the call passes to `unlock`: the merged
vote view of the state that `try_vote` receives, and the slot-`(slot(t) − 1)` pool view in
`ac_proposal`. A bound on its opponents (`unlockTarget_eq_self_of_subset`) then discharges the
premise. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {Φ : Frm sp.n FGP} {t : Time} {l : Lock}
  {B : Blk sp.n FGP}

/-- `ac_to_fg` keeps the locks. -/
theorem acToFG_locks_eq (A : ACState sp.n) : (acToFG sp A Φ t).1.locks = A.locks := by
  rw [acToFG_state]

/-- The view that an AC call `c` passes to `unlock` at time `t` from state `A` with frame `Φ`
(the merged vote view of the state `try_vote` receives; the pool view in `ac_proposal`; for
`ac_to_fg` and `ac_restart`, which do not unlock, the merged vote view of `A`). -/
noncomputable def unlockView (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (goldilocksAC sp FGP).Call → View sp.n
  | .proposal => View.ofLists (voteViewList A Φ ((sp.slot t : Int) - 1) ⊤)
  | .message v =>
    mergedVoteView sp (optimisticConfirmation sp (admitVote sp A t v) Φ t) Φ (sp.slot t)
  | .block C =>
    mergedVoteView sp (optimisticConfirmation sp (blockReceipt sp A t C) Φ t) Φ (sp.slot t)
  | _ => mergedVoteView sp A Φ (sp.slot t)

section unlockView
variable (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)

theorem unlockView_tick :
    unlockView A Φ t .tick = mergedVoteView sp A Φ (sp.slot t) := by
  unfold unlockView; rfl

theorem unlockView_proposal : unlockView A Φ t .proposal =
    View.ofLists (voteViewList A Φ ((sp.slot t : Int) - 1) ⊤) := by
  unfold unlockView; rfl

theorem unlockView_message (v : Vote sp.n) : unlockView A Φ t (.message v) =
    mergedVoteView sp (optimisticConfirmation sp (admitVote sp A t v) Φ t) Φ (sp.slot t) := by
  unfold unlockView; rfl

theorem unlockView_block (C : Blk sp.n FGP) : unlockView A Φ t (.block C) =
    mergedVoteView sp (optimisticConfirmation sp (blockReceipt sp A t C) Φ t) Φ (sp.slot t) := by
  unfold unlockView; rfl

theorem unlockView_toFG :
    unlockView A Φ t .toFG = mergedVoteView sp A Φ (sp.slot t) := by
  unfold unlockView; rfl

theorem unlockView_restart :
    unlockView A Φ t .restart = mergedVoteView sp A Φ (sp.slot t) := by
  unfold unlockView; rfl

end unlockView

/-- **The keep lemma of an AC call, with the view of the call.** A live lock whose block is its own
viable ancestor is kept when `unlock` does not move it against the view `unlockView A Φ t c` that
the call reads. -/
theorem mem_step_locks_of_keep_view (self : Fin sp.n)
    {A : ACState sp.n} (c : (goldilocksAC sp FGP).Call) (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    (hl : l ∈ A.locks) (hk : l.LiveAt sp t) (hB : B ∈ Φ.tree)
    (hBr : B.root = l.block) (hva : Φ.viableAncestor B = B)
    (hu : (sp.slot t : Int) - 1 ≤ l.slot ∨
      unlockTarget sp Φ (unlockView A Φ t c) ((sp.slot t : Int) - 1) B = B) :
    l ∈ ((goldilocksAC sp FGP).step self A Φ t c).1.locks := by
  have live {L : Set Lock} (hl : l ∈ L) : l ∈ liveLocks sp L Φ t :=
    ⟨l, hl, B, hB, hBr, hk, by rw [hva, hBr]⟩
  have optimistic {A : ACState sp.n} (hl : l ∈ A.locks) :
      l ∈ (optimisticConfirmation sp A Φ t).locks := by
    cases hsel : optimisticSelect sp A Φ t with
    | none => rwa [optimisticConfirmation_locks_of_none hsel]
    | some C => exact optimisticConfirmation_locks_of_some hsel ▸ live (Or.inl hl)
  have update {A : ACState sp.n} (s : Nat) (hl : l ∈ A.locks) :
      l ∈ (updateConfirmation sp A Φ t s).locks := by
    cases hC : getConfirmation sp A Φ s with
    | none => rwa [updateConfirmation_locks_of_none hC]
    | some C => exact updateConfirmation_locks_of_some hC ▸ live (Or.inl hl)
  have vote {A : ACState sp.n} (hl : l ∈ A.locks) (hu : (sp.slot t : Int) - 1 ≤ l.slot ∨
      unlockTarget sp Φ (mergedVoteView sp A Φ (sp.slot t)) ((sp.slot t : Int) - 1) B = B) :
      l ∈ (tryVote sp self A Φ t).1.locks := by
    have hp {L} (hL : L = voteUnlock sp A Φ t) : l ∈ (votePoint sp L A (sp.slot t)).locks := by
      rw [votePoint_locks, hL]
      split_ifs
      · refine ⟨l, live hl, B, hB, hBr, ?_⟩
        split_ifs with h
        · rw [hu.resolve_left h.not_ge, hBr]
        · rfl
      · exact hl
    exact tryVote_ind (P := fun r => l ∈ r.1.locks) hl (fun _ hL _ _ => hp hL)
      fun _ hL _ _ => optimistic (by rw [admitVote_locks_eq]; exact hp hL)
  cases c with
  | tick =>
    have hv := vote hl hu
    change l ∈ (acOnTick sp self A Φ t).1.locks
    rw [acOnTick_state_eq_phases]
    dsimp only
    split_ifs
    · exact update _ hv
    · exact update _ hl
    · exact hv
    · exact hl
    · exact hl
  | proposal => exact (acProposal_state sp A Φ t).symm ▸ hl
  | toFG => exact (acToFG_locks_eq (Φ := Φ) (t := t) A).symm ▸ hl
  | message v => exact vote (optimistic ((admitVote_locks_eq A t v).symm ▸ hl)) hu
  | block C => exact vote (optimistic hl) hu
  | restart => exact ((restart_state sp) FGP self A Φ t hΦ ht).2.1.symm ▸ hl

end Consensus.Goldilocks.AC

end
