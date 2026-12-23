module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Nodes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote

public section

/-! # Goldilocks AC: the locks at a vote's read point

At an honest vote, a read-point lock of a slot other than the vote's sits below a stored lock of
the same slot (`readPoint_locks_below_stored`). Public AC-level copies of private lemmas of
`Lemmas/Compose/Sleepy/Transfer`, for H.1's transfer steps. Every read-point lock, of any slot, sits
below a stored lock or below the block of the receipt's optimistic confirmation at the same cut, the
optimistic arm with its cut bound (`readPoint_locks_provenance_strict`). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {ini : Fin sp.n → ACState sp.n}

/-- At an honest vote of a slot `> 0`, the block of a read-point lock is (in the frame) below the
block of a stored lock of the same slot, or below the block that the optimistic check of the call's
receipt selects, with the slot of the cut. -/
private theorem readPoint_lock_cases (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {e : Em sp FGP} (hc : CastAt tr y i ℓ e) (hpos : 0 < sp.slot (tr.time i))
    {l' : Lock} (hl' : l' ∈ e.readPoint.locks) :
    ∃ B' ∈ ℓ.frame.tree, B'.root = l'.block ∧
      ((∃ l ∈ (tr.state y i).locks, l'.slot = l.slot ∧
          ∃ B ∈ ℓ.frame.tree, B.root = l.block ∧ ℓ.frame.Anc B' B) ∨
        l'.slot = sp.slot (tr.time i) ∧ ∃ A B,
          ((∃ m, ℓ.call = .message m ∧ A = admitVote sp (tr.state y i) (tr.time i) m) ∨
            ∃ C, ℓ.call = .block C ∧ A = blockReceipt sp (tr.state y i) (tr.time i) C) ∧
          optimisticSelect sp A ℓ.frame (tr.time i) = some B ∧ ℓ.frame.Anc B' B) := by
  have hΦ := (frameIn_of_callAt hr hy hc.1).1
  rw [(voteBranchAt_input hr hy (voteBranchAt_of_castAt hr hy hc)).1, votePoint_locks,
    ite_eq_left hpos] at hl'
  obtain ⟨l₁, hl₁, hs₁, -, -, B₁, hB₁, hB₁r, B', hB', hB'r, hA⟩ :=
    ((locks_move_back sp) FGP _ _ _ hΦ).2.2 _ _ l' hl'
  refine ⟨B', hB', hB'r, ?_⟩
  rcases callInput_cases (tr.state y i) ℓ.frame (tr.time i) ℓ.call with h | ⟨A, hrcpt, h, hAl⟩ <;>
    rw [h] at hl₁
  · exact Or.inl ⟨l₁, hl₁, hs₁, B₁, hB₁, hB₁r, hA⟩
  rcases hsel : optimisticSelect sp A ℓ.frame (tr.time i) with _ | B
  · rw [optimisticConfirmation_locks_of_none hsel] at hl₁
    exact Or.inl ⟨l₁, hAl ▸ hl₁, hs₁, B₁, hB₁, hB₁r, hA⟩
  rw [optimisticConfirmation_locks_of_some hsel] at hl₁
  obtain ⟨l₂, hl₂, hs₂, -, -, B₂, hB₂, hB₂r, B₁', hB₁', hB₁'r, hA'⟩ :=
    ((locks_move_back sp) FGP ℓ.frame A.locks (tr.time i) hΦ).2.1 _ _ l₁ hl₁
  obtain rfl : B₁' = B₁ := hΦ.coherent.1 hB₁' hB₁ (hB₁'r.trans hB₁r.symm)
  rcases hl₂ with hl₂ | ⟨p, rfl, rfl⟩
  · exact Or.inl ⟨l₂, hAl ▸ hl₂, hs₁.trans hs₂, B₂, hB₂, hB₂r, hA.trans hA'⟩
  · obtain rfl : B₂ = B := hΦ.coherent.1 hB₂ (optimisticSelect_mem_tree hsel) hB₂r
    exact Or.inr ⟨hs₁.trans hs₂, A, B₂, hrcpt, hsel, hA.trans hA'⟩

/-- **The read point's locks come from the stored ones.** At an honest vote of a slot `> 0`,
a lock of the read point of a slot other than the vote's sits (in the frame) below a stored
lock of the same slot: `try_vote`'s unlocking and the receipt's optimistic check only move
locks back, and the optimistic check writes locks of the vote's slot. -/
theorem readPoint_locks_below_stored
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {e : Em sp FGP} (hc : CastAt tr y i ℓ e) (hpos : 0 < sp.slot (tr.time i)) :
    ∀ l' ∈ e.readPoint.locks, l'.slot ≠ sp.slot (tr.time i) →
      ∃ l ∈ (tr.state y i).locks, l'.slot = l.slot ∧ ∃ B ∈ ℓ.frame.tree, B.root = l.block ∧
        ∃ B' ∈ ℓ.frame.tree, B'.root = l'.block ∧ ℓ.frame.Anc B' B := by
  intro l' hl' hne
  obtain ⟨B', hB', hB'r, ⟨l, hl, hs, B, hB, hBr, hA⟩ | ⟨hs, -⟩⟩ :=
    readPoint_lock_cases hr hy hc hpos hl'
  · exact ⟨l, hl, hs, B, hB, hBr, B', hB', hB'r, hA⟩
  · exact absurd hs hne

/-- The provenance of a read-point lock, with the cut bound of the optimistic arm: the read point's
optimistic lock is written by the receipt's check (`on_message`/`on_block`, before the own vote of
the call), so its counted honest votes were cast at cuts before `i`.
From starts up to the vote permission. -/
theorem readPoint_locks_provenance_strict {proposer : Nat → Fin sp.n}
    (hrun : ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hc : CastAt tr y i ℓ e)
    (hpos : 0 < sp.slot (tr.time i)) :
    ∀ l' ∈ e.readPoint.locks, ∃ B' ∈ ℓ.frame.tree, B'.root = l'.block ∧
      ((∃ l ∈ (tr.state y i).locks, ∃ B ∈ ℓ.frame.tree, B.root = l.block ∧ ℓ.frame.Anc B' B) ∨
       ∃ B CV, OptimisticLockAt tr y i (sp.slot (tr.time i)) B CV ∧
         (∀ v ∈ CV, v.val ∈ H → ∃ j < i, ∃ e', VoteAt tr v.val j e' ∧ e'.msg = v) ∧
         ℓ.frame.Anc B' B) := by
  intro l' hl'
  obtain ⟨B', hB', hB'r, ⟨l, hl, -, h⟩ | ⟨-, A, B, hrcpt, hsel, hA⟩⟩ :=
    readPoint_lock_cases hrun.localRun hy hc hpos hl'
  · exact ⟨B', hB', hB'r, Or.inl ⟨l, hl, h⟩⟩
  · exact ⟨B', hB', hB'r, Or.inr ⟨B, _, ⟨ℓ, A, ⟨hc.1, hrcpt.imp_right Or.inl⟩, rfl, hsel, rfl⟩,
      fun v hv hvH => receipt_pool_vote hrun hy hc.1 hrcpt hv.1 hvH, hA⟩⟩

end Consensus.Goldilocks.AC

end
