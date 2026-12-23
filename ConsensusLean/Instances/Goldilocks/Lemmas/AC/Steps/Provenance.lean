module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks

public section

/-! # Goldilocks AC: where a node's fast locks come from

Every fast lock that an honest node holds sits below (inside `U`) the block of a fast lock of the
same slot that the node itself wrote at an earlier cut, by the fast test of an update
(`FastUpdateAt`) or by an optimistic confirmation (`OptimisticLockAt`): the AC's lock functions
only move locks back (A0.4 (c)), a restart keeps the locks (A0.7), and the only writers of fast
locks are those two events. A1.5 and A1.9 read this. Likewise every lock, fast or slow, sits below
a lock of its slot written by an optimistic confirmation or by the update of that slot
(`lock_provenance`, read by `Steps/Origin`). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}
  {ini : Fin sp.n → ACState sp.n}

/-! ## Locks that sit below others -/

/-- `add_locks` with new locks: the new locks are stored on the viable ancestors of the blocks of
`N`'s entries. -/
theorem FromP.of_addLocks {U : Set (Blk sp.n FGP)} (hU : Coherent U) {Φ : Frm sp.n FGP}
    (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U) {L : Set Lock} {t : Time} {s : Nat}
    {N : Set (Nat × Bool × Nat)} {New : Nat → Bool → Blk sp.n FGP → Prop} {L₀ : Set Lock}
      (hL : L₀ = L)
    (hN : ∀ r f e, (r, f, e) ∈ N → ∃ B ∈ Φ.tree,
      B.root = r ∧ New s f (Φ.viableAncestor B)) :
    FromP U L (addLocks sp L₀ Φ t s N) New := by
  subst hL
  refine fromP_iff.2 ?_
  rintro _ ⟨l, hl, B, hB, hBr, -, rfl⟩
  have hv := viableAncestor_anc hΦ hB
  rcases hl with hl | ⟨p, hp, rfl⟩
  · exact Or.inl ⟨l, hl, rfl, rfl, sitsBelow_iff.2 (Or.inr ⟨_, hΦU hv.1, rfl, B, hΦU hB, hBr,
      Goldilocks.Anc.mono hΦU hv.2⟩)⟩
  · obtain ⟨D, hD, hDr, hND⟩ := hN _ _ _ hp
    obtain rfl : B = D := hU.1 (hΦU hB) (hΦU hD) (hBr.trans hDr.symm)
    exact Or.inr ⟨_, hND, below_iff.2 ⟨_, hΦU hv.1, rfl, .refl⟩⟩

/-! ## What each AC function does to the locks -/

/-- Admitting a vote keeps the locks. -/
theorem admitVote_locks_eq (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    (admitVote sp A t v).locks = A.locks := by
  rw [admitVote_state]

/-- The receipt of a block keeps the locks. -/
theorem blockReceipt_locks (A : ACState sp.n) (t : Time) (B : Blk sp.n FGP) :
    (blockReceipt sp A t B).locks = A.locks :=
  rfl

variable {U : Set (Blk sp.n FGP)} {Φ : Frm sp.n FGP}

/-- An optimistic confirmation writes only fast locks of the current slot, stored on the viable
ancestor of its selection. -/
theorem FromP.of_optimistic (hU : Coherent U) (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U)
    (A : ACState sp.n) (t : Time) :
    FromP U A.locks (optimisticConfirmation sp A Φ t).locks
      (fun s f B => ∃ D ∈ Φ.tree, B = Φ.viableAncestor D ∧
        f = true ∧ s = sp.slot t ∧ optimisticSelect sp A Φ t = some D) := by
  rcases h : optimisticSelect sp A Φ t with _ | B
  · exact FromP.of_eq (optimisticConfirmation_locks_of_none h)
  · rw [optimisticConfirmation_locks_of_some h]
    refine FromP.of_addLocks hU hΦ hΦU rfl fun r f e hr => ?_
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, -⟩ := hr
    have hB := optimisticSelect_mem_tree h
    exact ⟨B, hB, rfl, B, hB, rfl, rfl, rfl, rfl⟩

/-- `FromP.of_optimistic` after admitting a vote, which keeps the locks. -/
theorem FromP.of_optimistic_admit (hU : Coherent U) (hΦ : FrameOK Φ)
    (hΦU : Φ.tree ⊆ U) {L : Set Lock} (A : ACState sp.n) (hL : A.locks = L) (t : Time)
    (v : Vote sp.n) :
    FromP U L (optimisticConfirmation sp (admitVote sp A t v) Φ t).locks
      (fun s f B => ∃ D ∈ Φ.tree, B = Φ.viableAncestor D ∧ f = true ∧ s = sp.slot t ∧
        optimisticSelect sp (admitVote sp A t v) Φ t = some D) :=
    by
  have := FromP.of_optimistic hU hΦ hΦU (admitVote sp A t v) t
  rwa [admitVote_locks_eq, hL] at this

/-- `try_vote` moves locks back (its unlock) and writes only the fast locks of its own vote's
optimistic confirmation. -/
theorem FromP.of_tryVote
    (hU : Coherent U) (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U)
    (x : Fin sp.n) (A : ACState sp.n) (t : Time) :
    FromP U A.locks (tryVote sp x A Φ t).1.locks
      (fun s f B => ∃ D ∈ Φ.tree, B = Φ.viableAncestor D ∧
        ∃ e ∈ (tryVote sp x A Φ t).2, f = true ∧ s = sp.slot t ∧
          optimisticSelect sp (admitVote sp e.readPoint t e.msg) Φ t = some D) := by
  have hp : FromP U A.locks (votePoint sp (voteUnlock sp A Φ t) A (sp.slot t)).locks
      (fun _ _ _ => False) := by
    rw [votePoint_locks]
    split
    · exact FromP.of_movesBack hΦU (((locks_move_back sp) FGP _ _ _ hΦ).2.2 _ _)
    · exact FromP.of_eq rfl
  refine tryVote_ind (P := fun r => FromP U A.locks r.1.locks
    (fun s f B => ∃ D ∈ Φ.tree, B = Φ.viableAncestor D ∧ ∃ e ∈ r.2, f = true ∧ s = sp.slot t ∧
      optimisticSelect sp (admitVote sp e.readPoint t e.msg) Φ t = some D))
    (FromP.of_eq rfl) (fun _ hL _ _ => hL ▸ hp.mono fun _ _ _ h => h.elim) fun L hL _ _ => ?_
  subst hL
  exact FromP.trans hU (hp.mono fun _ _ _ h => h.elim)
    (FromP.mono (FromP.of_optimistic_admit hU hΦ hΦU _ rfl t _)
      fun s f B ⟨D, hD, heq, h⟩ => ⟨D, hD, heq, _, List.mem_singleton_self _, by
        rwa [ownVote_readPoint]⟩)

/-- Confirmation updates attribute new locks to witnesses from the frame. -/
theorem FromP.of_updateConfirmation (hU : Coherent U) (hΦ : FrameOK Φ)
    (hΦU : Φ.tree ⊆ U) (A : ACState sp.n) (t : Time) (s : Nat) :
    FromP U A.locks (updateConfirmation sp A Φ t s).locks
      (fun s' f B => ∃ D ∈ Φ.tree, B = Φ.viableAncestor D ∧
        s' = s ∧ (f = true → ∃ C, getConfirmation sp A Φ s = some C ∧
          deepest Φ {X | X ∈ confirmationPath sp Φ C ∧ ¬ conflictsWithLock sp A.locks Φ t X ∧
            FastTest sp A Φ s X} = some D) ∧
        (f = false → ∃ C, getConfirmation sp A Φ s = some C ∧ Φ.Anc D C ∧
          ∀ m : Int, (s : Int) - sp.k < m → m < s →
            ∃ S ∈ Φ.tree, A.saved m = some S.root ∧ Φ.Anc D S) ∧
        (f = false → ∃ C, getConfirmation sp A Φ s = some C ∧
          deepest Φ {X | X ∈ confirmationPath sp Φ C ∧ ¬ conflictsWithLock sp A.locks Φ t X ∧
            ∀ m : Int, (s : Int) - sp.k < m → m < s →
              ∃ S ∈ Φ.tree, A.saved m = some S.root ∧ Φ.Anc X S} = some D)) := by
  rcases hC : getConfirmation sp A Φ s with _ | C
  · exact FromP.of_eq (updateConfirmation_locks_of_none hC)
  · rw [updateConfirmation_locks_of_some hC]
    refine FromP.of_addLocks hU hΦ hΦU rfl fun r f e hr => ?_
    simp only [mem_newLocks, and_assoc, Prod.mk.injEq] at hr
    rcases hr with ⟨D, hD, rfl, rfl, -⟩ | ⟨D, hD, rfl, rfl, -⟩
    · have hDt := (deepest_mem hD).1.1.1
      exact ⟨D, hDt, rfl, D, hDt, rfl, rfl, fun _ => ⟨C, rfl, hD⟩, by simp, by simp⟩
    · replace hD : deepest Φ {X | X ∈ confirmationPath sp Φ C ∧
          ¬ conflictsWithLock sp A.locks Φ t X ∧ ∀ m : Int, (s : Int) - sp.k < m → m < s →
            ∃ S ∈ Φ.tree, A.saved m = some S.root ∧ Φ.Anc X S} = some D := by
        rw [← hD]
        congr 1
        ext X
        refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun m =>
          imp_congr_right fun _ => imp_congr_right fun hm => ?_
        rw [Function.update_of_ne hm.ne]
      have hDm := (deepest_mem hD).1
      exact ⟨D, hDm.1.1, rfl, D, hDm.1.1, rfl, rfl, by simp,
        fun _ => ⟨C, rfl, hDm.1.2.2, hDm.2.2⟩, fun _ => ⟨C, rfl, hD⟩⟩

/-- `ac_on_tick` writes the locks of its vote (`FromP.of_tryVote`) or of its update
(`FromP.of_updateConfirmation`). -/
theorem FromP.of_onTick
    (hU : Coherent U) (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U)
    (x : Fin sp.n) (A : ACState sp.n) (t : Time) :
    FromP U A.locks (acOnTick sp x A Φ t).1.locks
      (fun s f B => ∃ D ∈ Φ.tree, B = Φ.viableAncestor D ∧
        ((∃ e ∈ (acOnTick sp x A Φ t).2, f = true ∧ s = sp.slot t ∧
        optimisticSelect sp (admitVote sp e.readPoint t e.msg) Φ t = some D) ∨
        (t = sp.ts (sp.slot t) + 2 * sp.Δ ∧ 0 < sp.slot t ∧ joined sp A t ∧
          s = sp.slot t - 1 ∧ (f = true → ∃ C, getConfirmation sp A Φ s = some C ∧
            deepest Φ {X | X ∈ confirmationPath sp Φ C ∧ ¬ conflictsWithLock sp A.locks Φ t X ∧
              FastTest sp A Φ s X} = some D) ∧
          (f = false → ∃ C, getConfirmation sp A Φ s = some C ∧ Φ.Anc D C ∧
            ∀ m : Int, (s : Int) - sp.k < m → m < s →
              ∃ S ∈ Φ.tree, A.saved m = some S.root ∧ Φ.Anc D S) ∧
          (f = false → ∃ C, getConfirmation sp A Φ s = some C ∧
            deepest Φ {X | X ∈ confirmationPath sp Φ C ∧ ¬ conflictsWithLock sp A.locks Φ t X ∧
              ∀ m : Int, (s : Int) - sp.k < m → m < s →
                ∃ S ∈ Φ.tree, A.saved m = some S.root ∧ Φ.Anc X S} = some D)))) := by
  unfold acOnTick
  dsimp only
  split_ifs with hj ht hv hv
  · linarith only [ht.1.symm.trans hv, sp.toParams.hΔ]
  · refine (FromP.of_updateConfirmation hU hΦ hΦU A t _).mono fun s f B h => ?_
    obtain ⟨D, hD, heq, rfl, h⟩ := h
    exact ⟨D, hD, heq, Or.inr ⟨ht.1, ht.2, hj, rfl, h⟩⟩
  · exact (FromP.of_tryVote hU hΦ hΦU x A t).mono
      fun s f B ⟨D, hD, heq, h⟩ => ⟨D, hD, heq, Or.inl h⟩
  · exact FromP.of_eq rfl
  · exact FromP.of_eq rfl

/-! ## Over an AC trace -/

variable {H : Set (Fin sp.n)} {tr : GTrace sp FGP}

/-- The frame of an honest node's call is well formed and inside `U`. -/
theorem frameIn_of_callAt
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt x i ℓ) :
    FrameOK ℓ.frame ∧ ℓ.frame.tree ⊆ U := by
  rcases hr.frameLaw x hx i ℓ hc with ⟨-, Φ₀, -, -, h⟩ | ⟨j, ℓ', -, -, -, h⟩ <;> exact h.1

/-- At cut `i`, `x` writes a lock of slot `s` and fast bit `f` whose selected block is `D`: a fast
lock, or the slow selection of its update of slot `s`. -/
private def WrittenAt (tr : GTrace sp FGP) (x : Fin sp.n) (i s : Nat) (f : Bool)
    (D : Blk sp.n FGP) : Prop :=
  (f = true ∧ ∃ CV, FastLockAt tr x i s D CV) ∨
    (f = false ∧ ∃ ℓ C, UpdateAt tr x i s ℓ ∧
      getConfirmation sp (tr.state x i) ℓ.frame s = some C ∧
      deepest ℓ.frame {X | X ∈ confirmationPath sp ℓ.frame C ∧
        ¬ conflictsWithLock sp (tr.state x i).locks ℓ.frame (tr.time i) X ∧
        ∀ m : Int, (s : Int) - sp.k < m → m < s →
          ∃ S ∈ ℓ.frame.tree, (tr.state x i).saved m = some S.root ∧ ℓ.frame.Anc X S} = some D)

/-- A written lock comes from an optimistic confirmation or from the update of its slot. -/
private theorem WrittenAt.origin {x : Fin sp.n} {i s : Nat} {f : Bool} {D : Blk sp.n FGP}
    (h : WrittenAt tr x i s f D) :
    (∃ CV, OptimisticLockAt tr x i s D CV) ∨ ∃ ℓ, UpdateAt tr x i s ℓ := by
  rcases h with ⟨-, CV, ⟨ℓ, -, hu, -⟩ | h⟩ | ⟨-, ℓ, -, hu, -⟩
  · exact Or.inr ⟨ℓ, hu⟩
  · exact Or.inl ⟨CV, h⟩
  · exact Or.inr ⟨ℓ, hu⟩

/-- A call of an honest node keeps its locks below earlier ones or writes locks of its own cut
(`WrittenAt`), stored on the viable ancestors of the selected blocks. -/
private theorem call_fromP
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt x i ℓ) :
    FromP U (tr.state x i).locks (tr.post i).locks
      (fun s f B => ∃ D ∈ ℓ.frame.tree, B = ℓ.frame.viableAncestor D ∧
        WrittenAt tr x i s f D) := by
  obtain ⟨hΦ, hΦU⟩ := frameIn_of_callAt hr hx hc
  have hU := hr.coherent
  have he := hr.exec i ℓ hc.2 (hc.1 ▸ hx)
  rw [hc.1] at he
  have opt {s f D A} (hp : OptimisticPoint tr x i ℓ A) (hf : f = true)
      (hs : s = sp.slot (tr.time i)) (hsel : optimisticSelect sp A ℓ.frame (tr.time i) = some D) :
      WrittenAt tr x i s f D := Or.inl ⟨hf, _, Or.inr ⟨ℓ, A, hp, hs.symm, hsel, rfl⟩⟩
  -- the optimistic check after a receipt, then `try_vote`
  have receipt {A : ACState sp.n} (hp : OptimisticPoint tr x i ℓ A)
      (hA : A.locks = (tr.state x i).locks) (htv : tryVote sp x
        (optimisticConfirmation sp A ℓ.frame (tr.time i)) ℓ.frame (tr.time i) =
          (tr.post i, ℓ.emits)) :
      FromP U (tr.state x i).locks (tr.post i).locks (fun s f B => ∃ D ∈ ℓ.frame.tree,
        B = ℓ.frame.viableAncestor D ∧ WrittenAt tr x i s f D) := by
    have hv := FromP.of_tryVote hU hΦ hΦU x
      (optimisticConfirmation sp A ℓ.frame (tr.time i)) (tr.time i)
    rw [htv] at hv
    rw [← hA]
    exact ((FromP.of_optimistic hU hΦ hΦU A _).mono fun s f B ⟨D, hD, hB, hf, hs, hsel⟩ =>
      ⟨D, hD, hB, opt hp hf hs hsel⟩).trans hU (hv.mono
        fun s f B ⟨D, hD, hB, e, he, hf, hs, hsel⟩ =>
          ⟨D, hD, hB, opt ⟨hc, Or.inr (Or.inr ⟨e, he, rfl⟩)⟩ hf hs hsel⟩)
  cases hcall : ℓ.call with
  | tick =>
    have ht := FromP.of_onTick hU hΦ hΦU x (tr.state x i) (tr.time i)
    rw [hcall] at he
    rw [show acOnTick sp x _ _ _ = _ from he] at ht
    refine ht.mono fun s f B ⟨D, hD, hB, h⟩ => ⟨D, hD, hB, ?_⟩
    rcases h with ⟨e, he, hf, hs, hsel⟩ | ⟨ht, hs0, hj, rfl, hfast, -, hslow⟩
    · exact opt ⟨hc, Or.inr (Or.inr ⟨e, he, rfl⟩)⟩ hf hs hsel
    have hu : UpdateAt tr x i (sp.slot (tr.time i) - 1) ℓ := by
      refine ⟨hc, hcall, ?_, hj⟩
      conv_lhs => rw [ht]
      simp only [ACParams.ts]
      push_cast [Nat.cast_sub hs0]
      ring
    cases f with
    | true =>
      obtain ⟨C, hC, hD⟩ := hfast rfl
      exact Or.inl ⟨rfl, _, Or.inl ⟨ℓ, C, hu, hC, hD, rfl⟩⟩
    | false => exact Or.inr ⟨rfl, ℓ, (hslow rfl).imp fun C h => ⟨hu, h⟩⟩
  | proposal =>
    rw [hcall] at he
    exact FromP.of_eq (congrArg ACState.locks
      ((congrArg Prod.fst he).symm.trans (acProposal_state sp _ _ _)))
  | toFG =>
    rw [hcall] at he
    exact FromP.of_eq ((congrArg (·.1.locks) he).symm.trans (toFG_locks _ _))
  | message m =>
    rw [hcall] at he
    exact receipt ⟨hc, Or.inl ⟨m, hcall, rfl⟩⟩ (admitVote_locks_eq _ _ _) he
  | block B =>
    rw [hcall] at he
    exact receipt ⟨hc, Or.inr (Or.inl ⟨B, hcall, rfl⟩)⟩ (blockReceipt_locks _ _ _) he
  | restart =>
    rw [hcall] at he
    exact FromP.of_eq ((congrArg (·.1.locks) he).symm.trans
      ((restart_state sp) FGP x _ ℓ.frame (tr.time i) hΦ (hr.time_nonneg i)).2.1)

/-- Between cuts `a ≤ b`, the locks of an honest node sit below locks of cut `a` or below the
viable ancestors of blocks it selected for locks written in `[a, b)`. -/
private theorem fromP_between
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {a b : Nat} (hab : a ≤ b) :
    FromP U (tr.state x a).locks (tr.state x b).locks fun s f B => ∃ j, a ≤ j ∧ j < b ∧
      ∃ ℓ, tr.CallAt x j ℓ ∧ ∃ D ∈ ℓ.frame.tree, B = ℓ.frame.viableAncestor D ∧
        WrittenAt tr x j s f D := by
  induction b, hab using Nat.le_induction with
  | base => exact FromP.of_eq rfl
  | succ b hab ih =>
    refine FromP.trans hr.coherent (ih.mono fun s f B ⟨j, h1, h2, h⟩ =>
      ⟨j, h1, h2.trans (Nat.lt_succ_self b), h⟩) ?_
    rw [Trace.state]
    split_ifs with hnode
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hnode.2
      exact (call_fromP hr hx ⟨hnode.1, hℓ⟩).mono fun s f B h =>
        ⟨b, hab, Nat.lt_succ_self b, ℓ, ⟨hnode.1, hℓ⟩, h⟩
    · exact FromP.of_eq rfl

/-- Same-write provenance, retaining the selected raw block and the stored candidate
together with its actual fast or slow selection. A slow lock's block is the slow selection
of its update over the path blocks that no live lock vetoes, vetoed result or not (the
predicate of `SlowLockAt` in `Statements/Healing/AC`, written out here to keep the AC layer
independent of the Healing statement layer). In particular, two independent provenance
traversals must not be used to identify the candidate. -/
theorem lock_selection_candidate_provenance
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y))
    {x : Fin sp.n} (hx : x ∈ H) (i : Nat) :
    ∀ l ∈ (tr.state x i).locks, ∃ j < i, ∃ ℓ D,
      tr.CallAt x j ℓ ∧ D ∈ ℓ.frame.tree ∧
      ((l.fast = true ∧ ∃ CV, FastLockAt tr x j l.slot D CV) ∨
        (l.fast = false ∧ ∃ ℓ' C, UpdateAt tr x j l.slot ℓ' ∧
          getConfirmation sp (tr.state x j) ℓ'.frame l.slot = some C ∧
          deepest ℓ'.frame {X | X ∈ confirmationPath sp ℓ'.frame C ∧
            ¬ conflictsWithLock sp (tr.state x j).locks ℓ'.frame (tr.time j) X ∧
            ∀ m : Int, (l.slot : Int) - sp.k < m → m < l.slot →
              ∃ S ∈ ℓ'.frame.tree, (tr.state x j).saved m = some S.root ∧
                ℓ'.frame.Anc X S} = some D)) ∧
      ∃ L ∈ U, L.root = l.block ∧ Anc U L (ℓ.frame.viableAncestor D) := by
  intro l hl
  rcases fromP_iff.1 (fromP_between hr hx i.zero_le) l hl with
    ⟨l₀, hl₀, -⟩ | ⟨_, ⟨j, -, hj, ℓ, hc, D, hD, rfl, h⟩, hB⟩
  · change l₀ ∈ (tr.init x).locks at hl₀
    obtain ⟨m, hm⟩ := hini x
    rw [hr.init x hx, hm] at hl₀
    exact absurd hl₀ (Set.notMem_empty l₀)
  · exact ⟨j, hj, ℓ, D, hc, hD, h, below_iff.1 hB⟩

/-- The write-time alternative for a stored lock. The current lock is below a candidate at a genuine
write cut, and that candidate is either below the write root or has a viable witness
in the write frame. No viability of the raw selected block is assumed. From starts up to the vote
permission. -/
theorem lock_write_witness (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y))
    {x : Fin sp.n} (hx : x ∈ H) {i : Nat} {l : Lock} (hl : l ∈ (tr.state x i).locks) :
    ∃ j < i, ∃ ℓ D A,
      tr.CallAt x j ℓ ∧ D ∈ ℓ.frame.tree ∧ A = ℓ.frame.viableAncestor D ∧
      ((∃ CV, OptimisticLockAt tr x j l.slot D CV) ∨ ∃ ℓ', UpdateAt tr x j l.slot ℓ') ∧
      (∃ L ∈ U, L.root = l.block ∧ Anc U L A) ∧
      (ℓ.frame.Anc A ℓ.frame.F ∨
        ∃ Q ∈ ℓ.frame.tree, Q ∈ ℓ.frame.viableHeads ∧ ℓ.frame.Anc A Q) := by
  obtain ⟨j, hj, ℓ, D, hc, hD, ho, hA⟩ := lock_selection_candidate_provenance hr hini hx i l hl
  exact ⟨j, hj, ℓ, D, _, hc, hD, rfl, WrittenAt.origin ho, hA,
    (Frame.ancestorCandidate_iff.mp (Frame.isViableAncestor_iff.mp
      (viableAncestor_spec (frameIn_of_callAt hr hx hc).1 hD)).2.1).imp_right
        Frame.viableTree_witness⟩

/-- The viable ancestor of a block of an honest call's frame is below it in `U`. -/
private theorem anc_of_candidate (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} (hc : tr.CallAt x j ℓ)
    {D : Blk sp.n FGP} (hD : D ∈ ℓ.frame.tree) : Anc U (ℓ.frame.viableAncestor D) D :=
  have hΦ := frameIn_of_callAt hr hx hc
  (viableAncestor_anc hΦ.1 hD).2.mono hΦ.2

/-- `lock_selection_candidate_provenance` for the selected block itself. -/
private theorem provenance
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {x : Fin sp.n}
    (hx : x ∈ H) (i : Nat) :
    ∀ l ∈ (tr.state x i).locks, ∃ j < i, ∃ D, WrittenAt tr x j l.slot l.fast D ∧
      ∃ L ∈ U, L.root = l.block ∧ Anc U L D := by
  intro l hl
  obtain ⟨j, hj, ℓ, D, hc, hD, h, L, hL, hLr, hLD⟩ :=
    lock_selection_candidate_provenance hr hini hx i l hl
  exact ⟨j, hj, D, h, L, hL, hLr, hLD.trans (anc_of_candidate hr hx hc hD)⟩

/-- **Lock provenance from a cut.** Every lock that an honest node holds at cut `b` sits below a
lock of its slot that it held at cut `a ≤ b`, or below the block of a lock of its slot that the node
wrote at a cut in `[a, b)`. -/
theorem lock_provenance_from
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {a b : Nat} (hab : a ≤ b) :
    ∀ l ∈ (tr.state x b).locks,
      (∃ l' ∈ (tr.state x a).locks, l'.slot = l.slot ∧
        (l' = l ∨ ∃ L ∈ U, L.root = l.block ∧ ∃ L' ∈ U, L'.root = l'.block ∧ Anc U L L')) ∨
      ∃ j, a ≤ j ∧ j < b ∧ ∃ B,
        ((∃ CV, OptimisticLockAt tr x j l.slot B CV) ∨ ∃ ℓ, UpdateAt tr x j l.slot ℓ) ∧
        ∃ L ∈ U, L.root = l.block ∧ Anc U L B := by
  intro l hl
  rcases fromP_iff.1 (fromP_between hr hx hab) l hl with
    ⟨l', hl', -, hs, hb⟩ | ⟨_, ⟨j, h1, h2, ℓ, hc, D, hD, rfl, h⟩, hB⟩
  · exact Or.inl ⟨l', hl', hs.symm, (sitsBelow_iff.1 hb).imp Eq.symm id⟩
  · obtain ⟨L, hL, hLr, hLD⟩ := below_iff.1 hB
    exact Or.inr ⟨j, h1, h2, D, h.origin, L, hL, hLr,
      hLD.trans (anc_of_candidate hr hx hc hD)⟩

/-- `fast_lock_provenance`, from starts up to the vote permission. -/
theorem fast_lock_provenance
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {x : Fin sp.n}
    (hx : x ∈ H) (i : Nat) :
    ∀ l ∈ (tr.state x i).locks, l.fast = true →
      ∃ j < i, ∃ B CV, FastLockAt tr x j l.slot B CV ∧ ∃ L ∈ U, L.root = l.block ∧ Anc U L B := by
  intro l hl hf
  obtain ⟨j, hj, B, ⟨-, CV, h⟩ | ⟨hf', -⟩, hB⟩ := provenance hr hini hx i l hl
  · exact ⟨j, hj, B, CV, h, hB⟩
  · simp [hf] at hf'

/-- Every held lock lies below a block of a lock of its slot written by the same node at an
earlier cut and from starts up to the vote permission. -/
theorem lock_provenance
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {x : Fin sp.n}
    (hx : x ∈ H) (i : Nat) :
    ∀ l ∈ (tr.state x i).locks, ∃ j < i, ∃ B,
      ((∃ CV, OptimisticLockAt tr x j l.slot B CV) ∨ ∃ ℓ, UpdateAt tr x j l.slot ℓ) ∧
      ∃ L ∈ U, L.root = l.block ∧ Anc U L B := by
  intro l hl
  obtain ⟨j, hj, B, h, hB⟩ := provenance hr hini hx i l hl
  exact ⟨j, hj, B, h.origin, hB⟩

/-- A slow lock lies below the block selected by an update, which lies below that update's
result and every saved result in its preceding slow window; from starts up to the vote
permission. -/
theorem slow_lock_saved (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {x : Fin sp.n}
    (hx : x ∈ H) (i : Nat) :
    ∀ l ∈ (tr.state x i).locks, l.fast = false →
      ∃ c < i, ∃ ℓ C CV, UpdateAt tr x c l.slot ℓ ∧ ResultAt tr x c l.slot C CV ∧
        ∃ Lb ∈ ℓ.frame.tree, ℓ.frame.Anc Lb C ∧ (∃ L ∈ U, L.root = l.block ∧ Anc U L Lb) ∧
          ∀ m : Int, (l.slot : Int) - sp.k < m → m < l.slot →
            ∃ S ∈ ℓ.frame.tree, (tr.state x c).saved m = some S.root ∧ ℓ.frame.Anc Lb S := by
  intro l hl hf
  obtain ⟨c, hci, Lb, ⟨hf', -⟩ | ⟨-, ℓ, C, hu, hC, hD⟩, hLb⟩ := provenance hr hini hx i l hl
  · simp [hf] at hf'
  · obtain ⟨⟨hmem, -, hanc⟩, -, hsave⟩ := (deepest_mem hD).1
    exact ⟨c, hci, ℓ, C, _, hu, ⟨ℓ, hu, hC, rfl⟩, Lb, hmem, hanc, hLb, hsave⟩

end Consensus.Goldilocks.AC

end
