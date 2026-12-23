module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote

public section

/-! # Goldilocks AC: the stored locks sit below the record

The invariant behind A0.4 (a), (b), (f) and A0.5: at a reachable state with frame `Φ` inside
`U`, the stored record `latest_confirmed` names a block `E` of `U`, the block of every stored
lock is an ancestor of `E` inside `U`, and `E` is in the tree whenever it extends `Φ.F`. The lock
functions only move locks back; a new lock is on an ancestor of the block that the record then
names, and that block does not conflict with any live lock, so a live lock that the record
leaves behind would put the old record, and with it the new block, below it. Frame steps keep
the invariant, since a block that extends the new `Φ.F` stays in the tree. -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- **The lock invariant** of a state `A` with frame `Φ` inside `U`. -/
def LockInv (U : Set (Blk sp.n FGP)) (A : ACState sp.n) (Φ : Frm sp.n FGP) : Prop :=
  ∃ E ∈ U, E.root = A.latestConfirmed ∧ (Anc U Φ.F E → E ∈ Φ.tree) ∧
    ∀ l ∈ A.locks, ∀ X ∈ U, X.root = l.block → Anc U X E

variable {U : Set (Blk sp.n FGP)}

theorem lockInv_iff {A : ACState sp.n} {Φ : Frm sp.n FGP} :
    LockInv U A Φ ↔ ∃ E ∈ U, E.root = A.latestConfirmed ∧ (Anc U Φ.F E → E ∈ Φ.tree) ∧
      ∀ l ∈ A.locks, ∀ X ∈ U, X.root = l.block → Anc U X E :=
  Iff.rfl

/-- Locks that move back stay below the record. -/
theorem LockInv.movesBack (hU : Coherent U) {Φ : Frm sp.n FGP} (hΦU : Φ.tree ⊆ U)
    {A A' : ACState sp.n} (h : LockInv U A Φ) (hm : MovesBack sp Φ A.locks A'.locks)
    (hl : A'.latestConfirmed = A.latestConfirmed) : LockInv U A' Φ := by
  obtain ⟨E, hE, hEr, hEt, hlE⟩ := h
  refine ⟨E, hE, hEr.trans hl.symm, hEt, fun l' hl' X hX hXr => ?_⟩
  obtain ⟨l, hl, -, -, -, B, hB, hBr, B', hB', hB'r, hA⟩ := hm l' hl'
  obtain rfl : X = B' := hU.1 hX (hΦU hB') (hXr.trans hB'r.symm)
  exact (Anc.mono hΦU hA).trans (hlE l hl B (hΦU hB) hBr)

/-- A conflicting member of a chain of live lock blocks witnesses a lock conflict. -/
private theorem conflictsWithLock_of_mem {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    {L : Set Lock} {t : Time}
    (hch : ∀ B ∈ liveLockBlocks sp L Φ t, ∀ D ∈ liveLockBlocks sp L Φ t,
      Compatible Φ.tree B D) {C B : Blk sp.n FGP}
    (hB : B ∈ liveLockBlocks sp L Φ t) (hCB : ¬ Compatible Φ.tree C B) :
    conflictsWithLock sp L Φ t C := by
  obtain ⟨D, hD⟩ := exists_deepest hΦ (fun _ h => h.1) ⟨B, hB⟩
  have hd := deepest_mem hD
  have hBD : Φ.Anc B D := by
    rcases hch B hB D hd.1 with h | h
    · exact h
    · by_cases he : D = B
      · exact he ▸ Relation.ReflTransGen.refl
      · have hlt := depth_lt_of_anc hΦ h he hB.1
        rcases hd.2 B hB (Ne.symm he) with hb | ⟨hb, -⟩ <;> omega
  refine ⟨D, hD, fun hc => hCB ?_⟩
  rcases hc with hCD | hDC
  · exact anc_total hΦ.coherent hCD hBD
  · exact Or.inr (hBD.trans hDC)

/-- A live lock block is below `E` in `U` when the blocks of the stored locks are. -/
private theorem liveLockBlocks_anc {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U)
    {L : Set Lock} {t : Time} {E B : Blk sp.n FGP}
    (hlE : ∀ l ∈ L, ∀ X ∈ U, X.root = l.block → Anc U X E) (hB : B ∈ liveLockBlocks sp L Φ t) :
    Anc U B E := by
  obtain ⟨hBt, _, ⟨l, hl, B₀, hB₀, hB₀r, -, rfl⟩, hBr⟩ := hB
  obtain ⟨hvt, hva⟩ := viableAncestor_anc hΦ hB₀
  obtain rfl : B = Φ.viableAncestor B₀ := hΦ.coherent.1 hBt hvt hBr.symm
  exact (Anc.mono hΦU hva).trans (hlE l hl B₀ (hΦU hB₀) hB₀r)

/-- The block of a lock of `add_locks` is in the tree: a live lock block, or below the block of a
new lock. -/
private theorem addLocks_block (hU : Coherent U) {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    (hΦU : Φ.tree ⊆ U) {L : Set Lock} {t : Time} {s : Nat} {N : Set (Nat × Bool × Nat)} {l : Lock}
    (hl : l ∈ AC.addLocks sp L Φ t s N) {X : Blk sp.n FGP} (hX : X ∈ U) (hXr : X.root = l.block) :
    X ∈ Φ.tree ∧ (X ∈ liveLockBlocks sp L Φ t ∨
      ∃ p ∈ N, ∀ Y ∈ Φ.tree, Y.root = p.1 → Φ.Anc X Y) := by
  obtain ⟨l₀, hl₀, B, hB, hBr, hlive, rfl⟩ := hl
  obtain ⟨hvt, hva⟩ := viableAncestor_anc hΦ hB
  obtain rfl : X = Φ.viableAncestor B := hU.1 hX (hΦU hvt) hXr
  refine ⟨hvt, hl₀.imp (fun hl₀ => ⟨hvt, _, ⟨l₀, hl₀, B, hB, hBr, hlive, rfl⟩, rfl⟩) ?_⟩
  rintro ⟨p, hp, rfl⟩
  exact ⟨p, hp, fun Y hY hYr => hΦ.coherent.1 hB hY (hBr.trans hYr.symm) ▸ hva⟩

open Classical in
/-- **New locks below a new record.** The record moves to `C` (unless `C` is below it), and the
stored locks become the live locks of the old ones with new ones on ancestors of `C`; when `C` is
in the tree and conflicts with no live lock, the invariant holds after. -/
theorem LockInv.addLocks (hU : Coherent U) {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    (hΦU : Φ.tree ⊆ U) {A A' : ACState sp.n} (h : LockInv U A Φ) {t : Time} {s : Nat}
    {N : Set (Nat × Bool × Nat)} {C : Blk sp.n FGP} (hC : C ∈ Φ.tree)
    (hconf : ¬ conflictsWithLock sp A.locks Φ t C)
    (hlocks : A'.locks = AC.addLocks sp A.locks Φ t s N)
    (hN : ∀ p ∈ N, ∃ Y ∈ Φ.tree, Y.root = p.1 ∧ Φ.Anc Y C)
    (hrec : A'.latestConfirmed =
      if AncR Φ C A.latestConfirmed then A.latestConfirmed else C.root) :
    LockInv U A' Φ := by
  obtain ⟨E, hE, hEr, hEt, hlE⟩ := h
  -- a live lock block is below `E`, which is then in the tree
  have hlive : ∀ B ∈ liveLockBlocks sp A.locks Φ t, E ∈ Φ.tree ∧ Φ.Anc B E := by
    intro B hB
    have hBE := liveLockBlocks_anc hΦ hΦU hlE hB
    have hEt' := hEt ((Anc.mono hΦU (hΦ.rooted.2 B hB.1)).trans hBE)
    exact ⟨hEt', ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hB.1 hBE hEt'⟩
  have key : ∀ l' ∈ A'.locks, ∀ X ∈ U, X.root = l'.block →
      X ∈ liveLockBlocks sp A.locks Φ t ∨ Φ.Anc X C := by
    intro l' hl' X hX hXr
    refine (addLocks_block hU hΦ hΦU (hlocks ▸ hl') hX hXr).2.imp_right fun ⟨p, hp, h⟩ => ?_
    obtain ⟨Y, hY, hYr, hYC⟩ := hN p hp
    exact (h Y hY hYr).trans hYC
  by_cases hA : AncR Φ C A.latestConfirmed
  · rw [ite_eq_left hA] at hrec
    obtain ⟨R, hR, hRr, hCR⟩ := hA
    obtain rfl : R = E := hU.1 (hΦU hR) hE (hRr.trans hEr.symm)
    exact ⟨R, hE, hEr.trans hrec.symm, hEt, fun l' hl' X hX hXr => Anc.mono hΦU
      ((key l' hl' X hX hXr).elim (fun h => (hlive X h).2) fun h => h.trans hCR)⟩
  · rw [ite_eq_right hA] at hrec
    refine ⟨C, hΦU hC, hrec.symm, fun _ => hC, fun l' hl' X hX hXr => Anc.mono hΦU ?_⟩
    refine (key l' hl' X hX hXr).elim (fun hXl => ?_) id
    -- `C` is compatible with the live lock block `X`; `C ⪯ X ⪯ E` would keep the old record
    have hcomp : Compatible Φ.tree C X := by
      by_contra hnc
      exact hconf (conflictsWithLock_of_mem hΦ (fun B hB D hD =>
        anc_total hΦ.coherent (hlive B hB).2 (hlive D hD).2) hXl hnc)
    exact hcomp.resolve_left fun hCX =>
      hA ⟨E, (hlive X hXl).1, hEr, hCX.trans (hlive X hXl).2⟩

/-- **New locks below a live lock, the record kept.** When every new lock is on a block below a
live lock block, and the record does not move, the invariant holds after: the live lock blocks are
below the record. -/
private theorem LockInv.addLocks_below (hU : Coherent U) {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    (hΦU : Φ.tree ⊆ U) {A A' : ACState sp.n} (h : LockInv U A Φ) {t : Time} {s : Nat}
    {N : Set (Nat × Bool × Nat)} (hlocks : A'.locks = AC.addLocks sp A.locks Φ t s N)
    (hN : ∀ p ∈ N, ∃ Y ∈ Φ.tree, Y.root = p.1 ∧
      ∃ L ∈ liveLockBlocks sp A.locks Φ t, Φ.Anc Y L)
    (hrec : A'.latestConfirmed = A.latestConfirmed) : LockInv U A' Φ := by
  obtain ⟨E, hE, hEr, hEt, hlE⟩ := h
  refine ⟨E, hE, hEr.trans hrec.symm, hEt, fun l' hl' X hX hXr => ?_⟩
  rcases (addLocks_block hU hΦ hΦU (hlocks ▸ hl') hX hXr).2 with hX | ⟨p, hp, h⟩
  · exact liveLockBlocks_anc hΦ hΦU hlE hX
  · obtain ⟨Y, hY, hYr, L, hL, hYL⟩ := hN p hp
    exact (Anc.mono hΦU ((h Y hY hYr).trans hYL)).trans (liveLockBlocks_anc hΦ hΦU hlE hL)

/-! ### Each AC function keeps the invariant -/

theorem LockInv.of_eq {Φ : Frm sp.n FGP} {A A' : ACState sp.n} (h : LockInv U A Φ)
    (hl : A'.locks = A.locks) (hr : A'.latestConfirmed = A.latestConfirmed) : LockInv U A' Φ := by
  obtain ⟨E, hE, hEr, hEt, hlE⟩ := h
  exact ⟨E, hE, hEr.trans hr.symm, hEt, hl ▸ hlE⟩

/-- The lock invariant passes to the frame of a lawful next call. -/
theorem LockInv.callOK (hU : Coherent U) {A : ACState sp.n}
    {Φ Φ' : Frm sp.n FGP} {t : Time} {c : (goldilocksAC sp FGP).Call}
    (hin : (goldilocksAC sp FGP).FrameIn U Φ)
    (hok : (goldilocksAC sp FGP).CallOK U Φ t c Φ') (h : LockInv U A Φ) :
    LockInv U A Φ' := by
  obtain ⟨E, hE, hEr, hEt, hlE⟩ := h
  obtain ⟨hF, hX⟩ := callOK_retains sp hU hin hok
  exact ⟨E, hE, hEr, fun h => hX E (hEt (hF.trans h)) h, hlE⟩

variable (hU : Coherent U) {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U)
include hU hΦ hΦU

theorem LockInv.unlock {A : ACState sp.n} (h : LockInv U A Φ) (t : Time) (s : Int)
    (V : View sp.n) : LockInv U { A with locks := AC.unlock sp A.locks Φ t s V } Φ :=
  h.movesBack hU hΦU (((locks_move_back sp) FGP Φ A.locks t hΦ).2.2 s V) rfl

open Classical in
theorem LockInv.optimistic {A : ACState sp.n} (h : LockInv U A Φ) (t : Time) :
    LockInv U (optimisticConfirmation sp A Φ t) Φ := by
  unfold optimisticConfirmation
  rcases hsel : optimisticSelect sp A Φ t with _ | B
  · exact h
  · have hBt := optimisticSelect_mem_tree hsel
    have hconf := optimisticSelect_not_conflicts hsel
    refine h.addLocks hU hΦ hΦU hBt hconf
      (N := {(B.root, true, fastExpiry sp A.locks Φ t (sp.slot t))}) (s := sp.slot t) ?_
      (fun p hp => ⟨B, hBt, by rw [Set.mem_singleton_iff.1 hp], .refl⟩) ?_
    · dsimp only; unfold updateLatestConfirmed; split_ifs <;> rfl
    · dsimp only; unfold updateLatestConfirmed; split_ifs <;> rfl

open Classical in
private theorem LockInv.update {A : ACState sp.n} (h : LockInv U A Φ) (t : Time) (s : Nat) :
    LockInv U (updateConfirmation sp A Φ t s) Φ := by
  rcases hC : getConfirmation sp A Φ s with _ | C
  · exact h.of_eq (updateConfirmation_locks_of_none hC)
      (updateConfirmation_latestConfirmed_of_none hC)
  · have hw := updateConfirmation_locks_of_some (t := t) hC
    have path : ∀ p ∈ newLocks sp A Φ t s C,
        ∃ Y ∈ Φ.tree, Y.root = p.1 ∧ Φ.Anc Y C ∧ ¬ conflictsWithLock sp A.locks Φ t Y := by
      intro p hp
      rcases mem_newLocks.1 hp with ⟨Y, hY, rfl⟩ | ⟨Y, hY, rfl⟩ <;>
        obtain ⟨⟨⟨ht, -, ha⟩, hv⟩, -⟩ := (deepest_mem hY).1 <;> exact ⟨Y, ht, rfl, ha, hv⟩
    by_cases hconf : conflictsWithLock sp A.locks Φ t C
    · refine h.addLocks_below hU hΦ hΦU hw (fun p hp => ?_)
        (updateConfirmation_latestConfirmed_of_veto hC hconf)
      obtain ⟨L, hL, hCL⟩ := hconf
      obtain ⟨Y, hYt, hYr, hYC, hnc⟩ := path p hp
      refine ⟨Y, hYt, hYr, L, (deepest_mem hL).1, ?_⟩
      rcases (show Compatible Φ.tree Y L by by_contra h'; exact hnc ⟨L, hL, h'⟩) with hYL | hLY
      · exact hYL
      · exact absurd (Or.inr (hLY.trans hYC)) hCL
    · refine h.addLocks hU hΦ hΦU (deepest_mem hC).1.1 hconf hw (fun p hp => ?_) ?_
      · obtain ⟨Y, hYt, hYr, hYC, -⟩ := path p hp
        exact ⟨Y, hYt, hYr, hYC⟩
      · rw [updateConfirmation_latestConfirmed_of_some hC hconf]
        unfold updateLatestConfirmed; split_ifs <;> rfl

omit hU hΦ hΦU in
/-- `r` is the result of a call at `t` that keeps the lock invariant: its state has it, and so has
the read point of each emission, which has the block stamps of the state left and from which the
emission's duty head is the walk over the viable vote domain. -/
private def StepOK (U : Set (Blk sp.n FGP)) (Φ : Frm sp.n FGP) (t : Time)
    (r : ACState sp.n × List (Em sp FGP)) : Prop :=
  LockInv U r.1 Φ ∧ ∀ e ∈ r.2, LockInv U e.readPoint Φ ∧
    e.readPoint.blockStamp = r.1.blockStamp ∧ ∀ d, e.head = some d → ∃ (V : View sp.n) (σ : Int),
      d = ⟨getHead sp e.readPoint Φ t (Φ.viableTree (voteDomain sp e.readPoint Φ (sp.slot t))) V σ,
        getAnchor sp e.readPoint Φ t, voteDomain sp e.readPoint Φ (sp.slot t)⟩

private theorem LockInv.tryVote {A : ACState sp.n} (h : LockInv U A Φ) (x : Fin sp.n)
    (t : Time) : StepOK U Φ t (AC.tryVote sp x A Φ t) := by
  have hp {L} (hL : L = AC.unlock sp A.locks Φ t ((sp.slot t : Int) - 1)
      (AC.mergedVoteView sp A Φ (sp.slot t))) :
      LockInv U (AC.votePoint sp L A (sp.slot t)) Φ := by
    by_cases hs : 0 < sp.slot t
    · exact LockInv.of_eq (h.unlock hU hΦ hΦU t ((sp.slot t : Int) - 1)
        (AC.mergedVoteView sp A Φ (sp.slot t))) (by simp [hs, hL]) (by simp)
    · exact LockInv.of_eq h (by simp [hs]) (by simp)
  refine AC.tryVote_ind (P := StepOK U Φ t) ⟨h, by simp⟩ (fun _ hL _ _ => ⟨hp hL, by simp⟩)
    fun L hL _ _ => ⟨LockInv.optimistic hU hΦ hΦU (LockInv.of_eq (hp hL)
      (admitVote_keeps_locks _ _ _).1 (admitVote_keeps_locks _ _ _).2) _, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  rw [ownVote_readPoint, optimisticConfirmation_state, admitVote_state]
  refine ⟨hp hL, rfl, fun d hd => ?_⟩
  rw [ownVote_head, voterHead_eq] at hd
  exact ⟨_, _, (Option.some.inj hd).symm⟩

private theorem LockInv.step {A : ACState sp.n} (h : LockInv U A Φ)
    (x : Fin sp.n) (t : Time) (ht : 0 ≤ t) (c : (goldilocksAC sp FGP).Call) :
    StepOK U Φ t ((goldilocksAC sp FGP).step x A Φ t c) := by
  have hv := h.tryVote hU hΦ hΦU x t
  cases c with
  | tick =>
    change StepOK U Φ t (acOnTick sp x A Φ t)
    unfold acOnTick
    dsimp only
    split_ifs
    · refine ⟨hv.1.update hU hΦ hΦU _ _, fun e he => ?_⟩
      rw [updateConfirmation_state]
      exact hv.2 e he
    · exact ⟨h.update hU hΦ hΦU _ _, by simp⟩
    · exact hv
    · exact ⟨h, by simp⟩
    · exact ⟨h, by simp⟩
  | proposal => exact ⟨(acProposal_state sp A Φ t).symm ▸ h, by simp [ACInterface.step]⟩
  | toFG => exact ⟨(acToFG_state A Φ t).symm ▸ h, by simp [ACInterface.step]⟩
  | message m =>
    exact LockInv.tryVote hU hΦ hΦU (LockInv.optimistic hU hΦ hΦU
      (h.of_eq (admitVote_keeps_locks _ _ _).1 (admitVote_keeps_locks _ _ _).2) _) _ _
  | block B =>
    exact LockInv.tryVote hU hΦ hΦU (LockInv.optimistic hU hΦ hΦU
      (h.of_eq (blockReceipt_keeps_locks _ _ _).1 (blockReceipt_keeps_locks _ _ _).2) _) _ _
  | restart =>
    obtain ⟨he, hl, hr, -⟩ := (restart_state sp) FGP x A Φ t hΦ ht
    refine ⟨h.of_eq hl hr, ?_⟩
    rw [show ((goldilocksAC sp FGP).step x A Φ t .restart).2 = [] from he]
    simp

omit hU hΦ hΦU

/-- **The lock invariant at the states reachable from a start up to the vote permission.** -/
theorem lockInv_of_reachable {x : Fin sp.n} (hU : Coherent U)
    {s₀ : ACState sp.n} (h₀ : VoteStart sp.genesisRoot s₀)
    {A : (goldilocksAC sp FGP).State} {Φ : (goldilocksAC sp FGP).Frm} {t₀ : Time}
    (hr : (goldilocksAC sp FGP).ReachableAtFrom s₀ x U A Φ t₀) :
    (goldilocksAC sp FGP).FrameIn U Φ ∧ 0 ≤ t₀ ∧ LockInv U A Φ := by
  induction hr with
  | init Φ hinit hin =>
    obtain ⟨m, rfl⟩ := voteStart_iff.1 h₀
    obtain ⟨htree, hroot, -⟩ := hinit
    have hF : Φ.F ∈ Φ.tree := htree ▸ rfl
    refine ⟨hin, le_rfl, Φ.F, hin.2 hF, hroot, fun _ => hF, fun l hl => ?_⟩
    exact absurd hl (Set.notMem_empty l)
  | step c _ ht hok ih =>
    obtain ⟨hin, ht₀, h⟩ := ih
    exact ⟨hok.1, ht₀.trans ht,
      ((h.callOK hU hin hok).step hU hok.1.1 hok.1.2 x _ (ht₀.trans ht) c).1⟩

include hU hΦ hΦU

/-- **The emitted duty heads of a call** from a state with the lock invariant at the call's
frame. -/
theorem LockInv.step_emits {A : ACState sp.n} (h : LockInv U A Φ)
    (x : Fin sp.n) (t : Time) (ht : 0 ≤ t) (c : (goldilocksAC sp FGP).Call) :
    ∀ e ∈ ((goldilocksAC sp FGP).step x A Φ t c).2, ∀ d, e.head = some d →
      ∃ (A₁ : ACState sp.n) (V : View sp.n) (σ : Int), LockInv U A₁ Φ ∧
        A₁.blockStamp = ((goldilocksAC sp FGP).step x A Φ t c).1.blockStamp ∧
        d = ⟨getHead sp A₁ Φ t (Φ.viableTree (voteDomain sp A₁ Φ (sp.slot t))) V σ,
          getAnchor sp A₁ Φ t, voteDomain sp A₁ Φ (sp.slot t)⟩ := by
  intro e he d hd
  obtain ⟨hi, hs, hhead⟩ := (h.step hU hΦ hΦU x t ht c).2 e he
  obtain ⟨V, σ, hwalk⟩ := hhead d hd
  exact ⟨e.readPoint, V, σ, hi, hs, hwalk⟩

/-- **The read point of an emission keeps the lock invariant.** Every vote that a call emits from
a state with the lock invariant at the call's frame reads a state with the invariant: the
read point is the input of `try_vote`, after the optimistic check of a receipt and the
unlocking, with the same record. -/
theorem LockInv.step_readPoint {A : ACState sp.n}
    (h : LockInv U A Φ) (x : Fin sp.n) (t : Time) (ht : 0 ≤ t)
    (c : (goldilocksAC sp FGP).Call) :
    ∀ e ∈ ((goldilocksAC sp FGP).step x A Φ t c).2, LockInv U e.readPoint Φ :=
  fun e he => ((h.step hU hΦ hΦU x t ht c).2 e he).1

end Consensus.Goldilocks.AC

end
