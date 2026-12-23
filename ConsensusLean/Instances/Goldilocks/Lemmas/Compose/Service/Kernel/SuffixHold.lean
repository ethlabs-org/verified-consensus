module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixRelay
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.ParentStop

public section

/-! # No old child at the proposal's stopped head

The argument uses only AC execution, bounded service and catch windows, and
the supplied frame geometry. It applies before and after a drain alike.
-/

namespace Consensus.Goldilocks.Compose.ServiceKernel

open AC (ACParams Payload)

/-- At the vote deadline, an old child of the proposal's head cannot be eligible.
Freeze relay reflects such a child into the proposal frame; the stopped walk
and agreement of the merged views exclude its majority. -/
theorem ProposalVote.old_child_ineligible {sp : ACParams}
    {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    {tr : AC.GTrace sp (List (FG.Att sp.n))} {proposer : Nat → Fin sp.n}
    {ini : Fin sp.n → AC.ACState sp.n} {a κ b : Time} {s : Nat} {p y : Fin sp.n} {i j : Nat}
    {ℓp ℓy : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    {e : AC.Em sp (List (FG.Att sp.n))} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : ProposalVote proposer tr H U a κ b s p y i j ℓp ℓy d pay e P)
    (run : AC.ACRun proposer tr H U ini)
    (hQp : d.head ∈ ℓp.frame.viableHeads) (hQy : d.head ∈ ℓy.frame.viableHeads)
    (hdesc : ∀ X B, X ∈ ℓp.frame.viableHeads → B ∈ ℓp.frame.tree → Anc U X B →
      B ∈ ℓp.frame.viableHeads) :
    ∀ B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s),
      B.parent = some d.head.root → B.slot < s →
      ¬ AC.headEligible sp ℓy.frame (tr.time j)
        (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B := by
  have hr := run.localRun
  obtain ⟨hΦp, hΦpU⟩ := AC.frameIn_of_callAt hr h.proposer_mem h.call
  have hQt := hΦp.viableHeads_subset hQp
  obtain ⟨heq, hvot, hsup⟩ := h.views_agree run
  intro B hB hBQ hBs
  have hQB : Anc U d.head B :=
    .single ⟨hΦpU hQt, (AC.frameIn_of_callAt hr h.voter_mem h.cast.1).2 hB.1.1, hBQ⟩
  have hBt := h.old_mem run hB.1 (by rintro rfl; have := h.slot; omega)
    (((hΦp.rooted.2 _ hQt).mono hΦpU).trans hQB)
  have hBv : B ∈ ℓp.frame.viableTree ℓp.frame.tree := Frame.mem_viableTree_iff.mpr
    ⟨hBt, hΦp.rooted.2 B hBt, B, hBt, hdesc _ _ hQp hBt hQB, .refl⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hcast : (((s' + 1 : Nat) : Int) - 1) = (s' : Int) := by omega
  rw [hcast] at hsup ⊢
  exact Healing.old_child_ineligible_of_views hΦp h.result h.call_slot heq hvot hsup
    ((AC.castAt_spec hr h.voter_mem h.cast).2.1.symm.trans h.cast_slot) hQy hBv hB.1.1 hBQ hBs

end Consensus.Goldilocks.Compose.ServiceKernel

end
