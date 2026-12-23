module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockKeepStep
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Locks
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote

public section

/-! # Goldilocks AC: a lock floor that every lock function keeps

The floor form of the AC lock step. Fix a block `B₀` of the tree
that is its own viable ancestor, and a slot `j`. The floor of a lock set `L` is a lock `l ∈ L`
of slot `j` with expiry `≥ m` on a block `B ⪰ B₀` of the tree. Locks may move:
`live_locks` moves `l` to the viable ancestor of `B`, which is still `⪰ B₀`
(`anc_viableAncestor_of_floor`); `unlock` moves `l` to the `unlockTarget` of its block, which is
still `⪰ B₀` when `unlockTarget` keeps `B₀` (`floorWith_unlock`). Both keep the slot
and the expiry. So when `slot(t) ≤ m` (the floor lock is live) and `unlock` at the call's
view keeps `B₀` (or `slot(t) − 1 ≤ j`), every AC call keeps the floor
(`exists_step_locks_floor`), and the read point of a cast holds a live lock block `⪰ B₀`
(`exists_readPoint_liveLockBlocks_floor`). -/

namespace Consensus.Goldilocks.AC

/-- **`viable_ancestor` is monotone above a candidate.** In a well-formed frame, if `B₀` is its
own viable ancestor and `B₀ ⪯ B ∈ Φ.tree`, then `B₀ ⪯ viable_ancestor(Φ, B)`. -/
theorem anc_viableAncestor_of_floor {n : Nat} {FGP : Type} {Φ : Frm n FGP} (hΦ : FrameOK Φ)
    {B₀ B : Blk n FGP} (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀)
    (hB : B ∈ Φ.tree) (h : Φ.Anc B₀ B) : Φ.Anc B₀ (Φ.viableAncestor B) := by
  have hc := (viableAncestor_spec hΦ hB0).2.1
  rw [hva0] at hc
  exact (viableAncestor_spec hΦ hB).2.2 B₀ h hc

variable {FGP : Type} {sp : ACParams} {Φ : Frm sp.n FGP} {t : Time} {j m : Nat}
  {B₀ : Blk sp.n FGP} {ini : Fin sp.n → ACState sp.n}

/-- `L` has a lock of slot `j` and expiry `≥ m`, with `P` for its fast bit, on a block of the tree
that extends `B₀`. -/
private abbrev FloorWith (P : Bool → Prop) (Φ : Frm sp.n FGP) (B₀ : Blk sp.n FGP)
    (j m : Nat) (L : Set Lock) : Prop :=
  ∃ l ∈ L, l.slot = j ∧ P l.fast ∧ m ≤ l.expiry ∧
    ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B

section preservation
variable {P : Bool → Prop} (hΦ : FrameOK Φ) (hB0 : B₀ ∈ Φ.tree)
  (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
include hΦ hB0 hva0 hk

private theorem floorWith_liveLocks {L : Set Lock} (h : FloorWith P Φ B₀ j m L) :
    FloorWith P Φ B₀ j m (liveLocks sp L Φ t) := by
  obtain ⟨l, hl, hj, hf, he, B, hB, hBr, hB0B⟩ := h
  exact ⟨_, ⟨l, hl, B, hB, hBr, hk.trans he, rfl⟩, hj, hf, he, _,
    (viableAncestor_anc hΦ hB).1, rfl, anc_viableAncestor_of_floor hΦ hB0 hva0 hB hB0B⟩

private theorem floorWith_addLocks {L : Set Lock} {s : Nat} {N : Set (Nat × Bool × Nat)}
    (h : FloorWith P Φ B₀ j m L) : FloorWith P Φ B₀ j m (addLocks sp L Φ t s N) := by
  obtain ⟨l, hl, h⟩ := h
  exact floorWith_liveLocks hΦ hB0 hva0 hk ⟨l, Set.subset_union_left hl, h⟩

/-- A kept `B₀` is `Φ.F` or has fewer than half of the committee as opponents, so the unlock target
of every block above it extends it. -/
private theorem floorWith_unlock {L : Set Lock} {s : Int} {V : View sp.n}
    (hu : s ≤ j ∨ unlockTarget sp Φ V s B₀ = B₀) (h : FloorWith P Φ B₀ j m L) :
    FloorWith P Φ B₀ j m (unlock sp L Φ t s V) := by
  obtain ⟨l, hl, rfl, hf, he, B, hB, hBr, hB0B⟩ := floorWith_liveLocks hΦ hB0 hva0 hk h
  by_cases hs : (l.slot : Int) < s
  · have ht := (unlockTarget_anc sp hΦ V s hB).1
    refine ⟨⟨(unlockTarget sp Φ V s B).root, l.slot, l.fast, l.expiry⟩,
      ⟨l, hl, B, hB, hBr, by simp only [hs, ↓reduceIte]⟩, rfl, hf, he, _, ht, rfl, ?_⟩
    have key := unlockTarget_eq_F_or_few sp Φ V s B₀
    rw [hu.resolve_left hs.not_ge] at key
    rcases key with rfl | hopp
    · exact hΦ.rooted.2 _ ht
    · exact anc_unlockTarget_of_few hΦ hB0 hB0B hopp
  · exact ⟨l, ⟨l, hl, B, hB, hBr, by simp only [hs, ↓reduceIte]⟩, rfl, hf, he, B, hB, hBr, hB0B⟩

private theorem floorWith_optimisticConfirmation {A : ACState sp.n}
    (h : FloorWith P Φ B₀ j m A.locks) :
    FloorWith P Φ B₀ j m (optimisticConfirmation sp A Φ t).locks := by
  cases hsel : optimisticSelect sp A Φ t with
  | none => rwa [optimisticConfirmation_locks_of_none hsel]
  | some B =>
    rw [optimisticConfirmation_locks_of_some hsel]
    exact floorWith_addLocks hΦ hB0 hva0 hk h

private theorem floorWith_updateConfirmation {A : ACState sp.n} {s : Nat}
    (h : FloorWith P Φ B₀ j m A.locks) :
    FloorWith P Φ B₀ j m (updateConfirmation sp A Φ t s).locks := by
  rcases hC : getConfirmation sp A Φ s with _ | C
  · rwa [updateConfirmation_locks_of_none hC]
  · rw [updateConfirmation_locks_of_some hC]
    exact floorWith_addLocks hΦ hB0 hva0 hk h

/-- The read point of `try_vote` from `A` keeps the floor. -/
private theorem floorWith_votePoint {A : ACState sp.n}
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (mergedVoteView sp A Φ (sp.slot t)) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : FloorWith P Φ B₀ j m A.locks) :
    FloorWith P Φ B₀ j m (votePoint sp (voteUnlock sp A Φ t) A (sp.slot t)).locks := by
  rw [votePoint_locks]
  split
  · exact floorWith_unlock hΦ hB0 hva0 hk hu h
  · exact h

private theorem floorWith_tryVote (self : Fin sp.n) {A : ACState sp.n}
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (mergedVoteView sp A Φ (sp.slot t)) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : FloorWith P Φ B₀ j m A.locks) : FloorWith P Φ B₀ j m (tryVote sp self A Φ t).1.locks := by
  have hp := floorWith_votePoint hΦ hB0 hva0 hk hu h
  exact tryVote_ind (P := fun r => FloorWith P Φ B₀ j m r.1.locks) h (fun _ hL _ _ => hL ▸ hp)
    fun _ hL _ _ => floorWith_optimisticConfirmation hΦ hB0 hva0 hk
      (by rw [admitVote_locks_eq]; exact hL ▸ hp)

end preservation

/-- An AC call preserves the floor with any predicate on the carried lock's fast bit. -/
private theorem exists_step_locks_floorWith (P : Bool → Prop) (self : Fin sp.n)
    {A : ACState sp.n} (c : (goldilocksAC sp FGP).Call) (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (unlockView A Φ t c) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : FloorWith P Φ B₀ j m A.locks) :
    FloorWith P Φ B₀ j m ((goldilocksAC sp FGP).step self A Φ t c).1.locks := by
  cases c with
  | tick =>
    rw [unlockView_tick] at hu
    have hv := floorWith_tryVote hΦ hB0 hva0 hk self hu h
    change FloorWith P Φ B₀ j m (acOnTick sp self A Φ t).1.locks
    rw [acOnTick_state_eq_phases]
    dsimp only
    split_ifs
    · exact floorWith_updateConfirmation hΦ hB0 hva0 hk hv
    · exact floorWith_updateConfirmation hΦ hB0 hva0 hk h
    · exact hv
    · exact h
    · exact h
  | proposal => rwa [show ((goldilocksAC sp FGP).step self A Φ t .proposal).1.locks = A.locks from
      congrArg ACState.locks (acProposal_state sp A Φ t)]
  | toFG => rwa [show ((goldilocksAC sp FGP).step self A Φ t .toFG).1.locks = A.locks from
      acToFG_locks_eq A]
  | message v =>
    rw [unlockView_message] at hu
    exact floorWith_tryVote hΦ hB0 hva0 hk self hu (floorWith_optimisticConfirmation hΦ hB0 hva0 hk
      ((admitVote_locks_eq A t v).symm ▸ h))
  | block C =>
    rw [unlockView_block] at hu
    exact floorWith_tryVote hΦ hB0 hva0 hk self hu (floorWith_optimisticConfirmation hΦ hB0 hva0 hk
      ((blockReceipt_locks A t C).symm ▸ h))
  | restart => rwa [show ((goldilocksAC sp FGP).step self A Φ t .restart).1.locks = A.locks from
      ((restart_state sp) FGP self A Φ t hΦ ht).2.1]

/-- **The floor lemma of an AC call.** A call of the AC at time `t ≥ 0` with a well-formed frame
`Φ` keeps the floor: if `A.locks` holds a lock of slot `j` and expiry `≥ m` on a block `⪰ B₀`
of the tree, with
`B₀ ∈ Φ.tree` its own viable ancestor, `slot(t) ≤ m`, and `unlock` at the call's view
keeping `B₀` (or `slot(t) − 1 ≤ j`), then the new locks hold a lock of slot `j` on a block
`⪰ B₀` of the tree (the moved lock), which keeps its expiry `≥ m`. -/
theorem exists_step_locks_floor (self : Fin sp.n)
    {A : ACState sp.n} (c : (goldilocksAC sp FGP).Call) (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (unlockView A Φ t c) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ A.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ ((goldilocksAC sp FGP).step self A Φ t c).1.locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B := by
  simpa only [FloorWith, true_and] using exists_step_locks_floorWith (fun _ => True) self c hΦ ht
    hB0 hva0 hk hu (by simpa only [FloorWith, true_and] using h)

/-- **The fast floor lemma of an AC call**: `exists_step_locks_floor` with the fast bit kept. -/
theorem exists_step_locks_fastFloor (self : Fin sp.n)
    {A : ACState sp.n} (c : (goldilocksAC sp FGP).Call) (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    (hB0 : B₀ ∈ Φ.tree) (hva0 : Φ.viableAncestor B₀ = B₀) (hk : sp.slot t ≤ m)
    (hu : (sp.slot t : Int) - 1 ≤ j ∨
      unlockTarget sp Φ (unlockView A Φ t c) ((sp.slot t : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ A.locks, l.slot = j ∧ l.fast = true ∧ m ≤ l.expiry ∧
      ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B) :
    ∃ l ∈ ((goldilocksAC sp FGP).step self A Φ t c).1.locks, l.slot = j ∧ l.fast = true ∧
      m ≤ l.expiry ∧ ∃ B ∈ Φ.tree, B.root = l.block ∧ Φ.Anc B₀ B :=
  exists_step_locks_floorWith (· = true) self c hΦ ht hB0 hva0 hk hu h

/-! ## The read point of a cast -/

section readPoint
variable {H : Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
  {tr : GTrace sp FGP}

/-- **The read point of a cast holds a live lock block `⪰ B₀`.** -/
theorem exists_readPoint_liveLockBlocks_floor
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hc : CastAt tr y i ℓ e)
    (hB0 : B₀ ∈ ℓ.frame.tree) (hva0 : ℓ.frame.viableAncestor B₀ = B₀)
    (hk : sp.slot (tr.time i) ≤ m)
    (hu : (sp.slot (tr.time i) : Int) - 1 ≤ j ∨
      unlockTarget sp ℓ.frame (unlockView (tr.state y i) ℓ.frame (tr.time i) ℓ.call)
        ((sp.slot (tr.time i) : Int) - 1) B₀ = B₀)
    (h : ∃ l ∈ (tr.state y i).locks, l.slot = j ∧ m ≤ l.expiry ∧
      ∃ B ∈ ℓ.frame.tree, B.root = l.block ∧ ℓ.frame.Anc B₀ B) :
    ∃ C ∈ liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i), ℓ.frame.Anc B₀ C := by
  have hΦ := (frameIn_of_callAt hr hy hc.1).1
  have hb := voteBranchAt_of_castAt hr hy hc
  replace h : FloorWith (fun _ => True) ℓ.frame B₀ j m (tr.state y i).locks := by
    simpa only [FloorWith, true_and] using h
  -- the read point is the vote point of the call's unlock input, which keeps the floor
  have hR : FloorWith (fun _ => True) ℓ.frame B₀ j m e.readPoint.locks := by
    rw [(voteBranchAt_input hr hy hb).1]
    obtain ⟨-, ⟨hcall, -⟩ | ⟨v, hcall⟩ | ⟨C, hcall⟩, -⟩ := voteBranchAt_iff.1 hb <;>
      rw [hcall] at hu ⊢
    · rw [unlockView_tick] at hu
      exact floorWith_votePoint hΦ hB0 hva0 hk hu h
    · rw [unlockView_message] at hu
      exact floorWith_votePoint hΦ hB0 hva0 hk hu (floorWith_optimisticConfirmation hΦ hB0 hva0 hk
        ((admitVote_locks_eq _ _ v).symm ▸ h))
    · rw [unlockView_block] at hu
      exact floorWith_votePoint hΦ hB0 hva0 hk hu (floorWith_optimisticConfirmation hΦ hB0 hva0 hk
        ((blockReceipt_locks _ _ C).symm ▸ h))
  obtain ⟨l, hl, -, -, -, B, hB, hBr, hB0B⟩ := floorWith_liveLocks hΦ hB0 hva0 hk hR
  exact ⟨B, ⟨hB, l, hl, hBr.symm⟩, hB0B⟩

end readPoint

end Consensus.Goldilocks.AC

end
