module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Locks
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Events
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote

public section

/-! # Goldilocks AC: the reachable-state invariant (A0.1: pools and block stamps)

By induction over `ReachableAt`: the pools hold votes of their slot, at most two per validator
(`pool_cap`), and block stamps do not decrease along parent edges of the tree (`stamp_parent`);
and how each call writes the block stamps (`step_blockStamp_eq`). The other reachable-state
statements are in `PoolFacts`, `Resolution` and `LockStore`. -/

namespace Consensus.Goldilocks.AC

variable (sp : ACParams)

/-! ### Pools and block stamps

Only `admitVote` changes a pool and only the receipt of a block changes a block stamp; a restart
empties the pools and stamps every block of the tree other than genesis with its time. -/

section Fields

variable {sp} {FGP : Type}

/-- The optimistic confirmation leaves the vote pool unchanged. -/
theorem optimistic_pool_eq (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (optimisticConfirmation sp A Φ t).pool = A.pool := by
  rw [optimisticConfirmation_state]
  rfl

theorem admitVote_blockStamp (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    (admitVote sp A t v).blockStamp = A.blockStamp := by
  rw [admitVote_state]

/-- The pool invariant of A0.1: the slot-`σ` pool holds slot-`σ` votes, at most two distinct
ones per validator. -/
private def PoolOK (p : Nat → List (Vote sp.n)) : Prop :=
  ∀ σ, (∀ x ∈ p σ, x.slot = σ) ∧
    ∀ i : Fin sp.n, ((p σ).filter (fun x => x.val = i)).dedup.length ≤ 2

private theorem admitVote_poolOK {A : ACState sp.n} (h : PoolOK A.pool) (t : Time)
    (v : Vote sp.n) : PoolOK (admitVote sp A t v).pool := by
  unfold admitVote
  split_ifs with h₁ h₂
  · exact h
  · exact h
  · intro σ
    simp only [AC.pool_append, Function.update_apply]
    split_ifs with hσ
    · subst hσ
      refine ⟨fun x hx => ?_, fun i => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact (h _).1 x hx
        · rw [List.mem_singleton.mp hx]
      · rw [List.filter_append]
        by_cases hi : v.val = i
        · subst hi
          rw [← List.card_toFinset] at h₂ ⊢
          rw [List.toFinset_append]
          refine (Finset.card_union_le _ _).trans ?_
          simp only [List.filter_singleton, decide_true, Bool.cond_true, List.toFinset_cons,
            List.toFinset_nil, insert_empty_eq, Finset.card_singleton]
          omega
        · simpa [hi] using (h v.slot).2 i
    · exact h σ

private theorem tryVote_poolOK (self : Fin sp.n) {A : ACState sp.n} (Φ : Frm sp.n FGP) (t : Time)
    (h : PoolOK A.pool) : PoolOK (tryVote sp self A Φ t).1.pool := by
  refine tryVote_ind (P := fun r => PoolOK r.1.pool) h (fun _ _ _ _ => by simpa using h)
    fun _ _ _ _ => ?_
  rw [optimistic_pool_eq]
  exact admitVote_poolOK (by simpa using h) _ _

/-- Message and block receipt preserve the slot of every pooled vote. -/
theorem receipt_pool_slot (A : ACState sp.n) (t : Time)
    (h : ∀ σ, (∀ m ∈ A.pool σ, m.slot = σ) ∧
      ∀ x : Fin sp.n, ((A.pool σ).filter (fun m => m.val = x)).dedup.length ≤ 2) :
    (∀ v σ m, m ∈ (admitVote sp A t v).pool σ → m.slot = σ) ∧
      (∀ (B : Blk sp.n FGP) σ m, m ∈ (blockReceipt sp A t B).pool σ → m.slot = σ) :=
  ⟨fun v σ => (admitVote_poolOK h t v σ).1, fun _ σ => (h σ).1⟩

/-- Pool form and capacity are preserved locally, independently of frame coherence.
A restart establishes them from its empty pools. -/
theorem step_pool_cap (self : Fin sp.n) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) (c : (goldilocksAC sp FGP).Call)
    (h : ∀ σ, (∀ m ∈ A.pool σ, m.slot = σ) ∧
      ∀ x : Fin sp.n, ((A.pool σ).filter (fun m => m.val = x)).dedup.length ≤ 2) :
    ∀ σ, (∀ m ∈ ((goldilocksAC sp FGP).step self A Φ t c).1.pool σ, m.slot = σ) ∧
      ∀ x : Fin sp.n, ((((goldilocksAC sp FGP).step self A Φ t c).1.pool σ).filter
        (fun m => m.val = x)).dedup.length ≤ 2 := by
  change PoolOK ((goldilocksAC sp FGP).step self A Φ t c).1.pool
  replace h : PoolOK A.pool := h
  cases c with
  | tick =>
    have hu {A : ACState sp.n} (s : Nat) (h : PoolOK A.pool) :
        PoolOK (updateConfirmation sp A Φ t s).pool := by rwa [updateConfirmation_state]
    have hv := tryVote_poolOK self Φ t h
    change PoolOK (acOnTick sp self A Φ t).1.pool
    rw [acOnTick_state_eq_phases]
    dsimp only
    split_ifs
    · exact hu _ hv
    · exact hu _ h
    · exact hv
    · exact h
    · exact h
  | proposal => exact (acProposal_state sp A Φ t).symm ▸ h
  | toFG => exact (acToFG_state A Φ t).symm ▸ h
  | message m =>
    exact tryVote_poolOK self Φ t ((optimistic_pool_eq _ Φ t).symm ▸ admitVote_poolOK h t m)
  | block B => exact tryVote_poolOK self Φ t ((optimistic_pool_eq _ Φ t).symm ▸ h)
  | restart => exact fun σ => ⟨fun _ hx => (List.not_mem_nil hx).elim, fun _ => Nat.zero_le _⟩

/-- **How one lawful call writes the block stamps.** `ac_on_block(B)` at `t` stamps `B.root`
with `t`; a restart at `t ≥ 0` with a well-formed frame stamps every block of the tree with `t`,
genesis with `−∞`; every other call keeps the stamps. -/
theorem step_blockStamp_eq (self : Fin sp.n) (A : ACState sp.n)
    {Φ : Frm sp.n FGP} {t : Time} (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    (c : (goldilocksAC sp FGP).Call) :
    (∀ B, c = .block B → ((goldilocksAC sp FGP).step self A Φ t c).1.blockStamp =
        Function.update A.blockStamp B.root (ETime.of t)) ∧
      (c = .restart → ∀ X ∈ Φ.tree, ((goldilocksAC sp FGP).step self A Φ t c).1.blockStamp
        X.root = if X.root = sp.genesisRoot then ⊥ else ETime.of t) ∧
      ((∀ B, c ≠ .block B) → c ≠ .restart →
        ((goldilocksAC sp FGP).step self A Φ t c).1.blockStamp = A.blockStamp) := by
  cases c with
  | block B =>
    refine ⟨fun B' hB => ?_, by simp, fun h => absurd rfl (h B)⟩
    cases hB
    change (tryVote sp self _ Φ t).1.blockStamp = _
    rw [tryVote_state, optimisticConfirmation_state]
    rfl
  | restart =>
    refine ⟨by simp, fun _ X hX => ?_, fun _ h => absurd rfl h⟩
    change (acRestart sp self A Φ t).1.blockStamp X.root = _
    simp only [acRestart_eq_stamp sp self A Φ t hΦ ht, restartStamp_eq,
      show InTree Φ X.root from ⟨X, hX, rfl⟩, ite_true]
  | tick =>
    refine ⟨by simp, by simp, fun _ _ => ?_⟩
    change (acOnTick sp self A Φ t).1.blockStamp = _
    rw [acOnTick_state]
  | proposal => exact ⟨by simp, by simp,
      fun _ _ => congrArg ACState.blockStamp (acProposal_state sp A Φ t)⟩
  | toFG => exact ⟨by simp, by simp, fun _ _ => congrArg ACState.blockStamp (acToFG_state A Φ t)⟩
  | message m =>
    refine ⟨by simp, by simp, fun _ _ => ?_⟩
    change (tryVote sp self _ Φ t).1.blockStamp = _
    rw [tryVote_state, optimisticConfirmation_state, admitVote_state]

end Fields

private theorem ETime.of_le_of {t t' : Time} (h : t ≤ t') : ETime.of t ≤ ETime.of t' :=
  WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr h)

/-- The invariant of a reachable state `A` with frame `Φ` and last time `t₀` inside `U`: the
frame is in `U`, `U` holds genesis, `t₀ ≥ 0`, the pools are well formed, and the stamps of the
tree are at most `t₀` and do not decrease along parent edges. -/
private structure Inv {FGP : Type} (U : Set (Blk sp.n FGP))
    (A : ACState sp.n) (Φ : Frm sp.n FGP) (t₀ : Time) : Prop where
  frame : (goldilocksAC sp FGP).FrameIn U Φ
  genesis : ∃ G ∈ U, G.root = sp.genesisRoot ∧ G.parent = none
  time : 0 ≤ t₀
  pool : PoolOK A.pool
  stamp_le : ∀ X ∈ Φ.tree, A.blockStamp X.root ≤ ETime.of t₀
  stamp_parent : ∀ B ∈ Φ.tree, ∀ Pa ∈ Φ.tree, B.parent = some Pa.root →
    A.blockStamp Pa.root ≤ A.blockStamp B.root

/-- A lawful next call keeps the invariant. -/
private theorem Inv.step {FGP : Type} {U : Set (Blk sp.n FGP)} (hU : Coherent U)
    {self : Fin sp.n} {A : ACState sp.n} {Φ Φ' : Frm sp.n FGP} {t₀ t : Time}
    {c : (goldilocksAC sp FGP).Call} (h : Inv sp U A Φ t₀) (ht : t₀ ≤ t)
    (hok : (goldilocksAC sp FGP).CallOK U Φ t c Φ') :
    Inv sp U ((goldilocksAC sp FGP).step self A Φ' t c).1 Φ' t := by
  have ht' := h.time.trans ht
  have hp := step_pool_cap self A Φ' t c h.pool
  obtain ⟨hblk, hrst, hoth⟩ := step_blockStamp_eq self A hok.1.1 ht' c
  have hold (X) (hX : X ∈ Φ.tree) : A.blockStamp X.root ≤ ETime.of t :=
    (h.stamp_le X hX).trans (ETime.of_le_of ht)
  by_cases hr : c = .restart
  · replace hrst := hrst hr
    have hle : ∀ X ∈ Φ'.tree,
        ((goldilocksAC sp FGP).step self A Φ' t c).1.blockStamp X.root ≤ ETime.of t := by
      intro X hX
      rw [hrst X hX]
      split_ifs
      · exact bot_le
      · exact le_rfl
    refine ⟨hok.1, h.genesis, ht', hp, hle, fun C hC Pa hPa hCPa => ?_⟩
    -- a block with a parent is not genesis
    obtain ⟨G, hG, hGr, hGp⟩ := h.genesis
    have hg : C.root ≠ sp.genesisRoot := by
      intro hCg
      rw [hU.1 (hok.1.2 hC) hG (hCg.trans hGr.symm), hGp] at hCPa
      cases hCPa
    rw [hrst C hC, ite_eq_right hg]
    exact hle Pa hPa
  by_cases hb : ∃ B, c = .block B
  · obtain ⟨B, rfl⟩ := hb
    obtain ⟨⟨hΦ', hΦ'U⟩, hst, -, -⟩ := hok
    have hB : B ∈ Φ'.tree := by
      rw [hst.tree_eq]
      exact ⟨Set.mem_insert _ _, hst.F'_anc_B⟩
    have hmem : ∀ X ∈ Φ'.tree, X ≠ B → X ∈ Φ.tree := fun X hX hXB => by
      rw [hst.tree_eq] at hX
      exact (Set.mem_insert_iff.mp hX.1).resolve_left hXB
    have hne {X} (hX : X ∈ Φ'.tree) (hXB : X ≠ B) : X.root ≠ B.root :=
      fun hr => hXB (hΦ'.coherent.1 hX hB hr)
    replace hblk := hblk B rfl
    have hle : ∀ X ∈ Φ'.tree,
        Function.update A.blockStamp B.root (ETime.of t) X.root ≤ ETime.of t := by
      intro X hX
      by_cases hXB : X = B
      · rw [hXB, Function.update_self]
      · rw [Function.update_of_ne (hne hX hXB)]
        exact hold X (hmem X hX hXB)
    refine ⟨⟨hΦ', hΦ'U⟩, h.genesis, ht', hp, by rwa [hblk], ?_⟩
    rw [hblk]
    intro C hC Pa hPa hCPa
    by_cases hCB : C = B
    · rw [hCB, Function.update_self]
      exact hle Pa hPa
    have hC' := hmem C hC hCB
    have hPaB : Pa ≠ B := by
      -- `C` is a block of the old tree whose parent `B` is new: impossible.
      rintro rfl
      obtain ⟨hΦ, hΦU⟩ := h.frame
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (hΦ.rooted.2 C hC') with
        rfl | ⟨p, -, hp⟩
      · have hins : insert Pa Φ.tree ⊆ U := Set.insert_subset (hΦ'U hB) hΦU
        exact hst.new (Anc.antisymm hU (Relation.ReflTransGen.single ⟨hΦ'U hB, hΦU hC', hCPa⟩)
          (Goldilocks.Anc.mono hins (hst.F_anc_F'.trans hst.F'_anc_B)) ▸ hC')
      · exact hst.new
          (hU.1 (hΦU hp.1) (hΦ'U hB) (Option.some.inj (hp.2.2.symm.trans hCPa)) ▸ hp.1)
    rw [Function.update_of_ne (hne hC hCB), Function.update_of_ne (hne hPa hPaB)]
    exact h.stamp_parent C hC' Pa (hmem Pa hPa hPaB) hCPa
  · replace hoth := hoth (fun B hB => hb ⟨B, hB⟩) hr
    obtain rfl : Φ' = Φ := by
      cases c with
      | block B => exact absurd ⟨B, rfl⟩ hb
      | restart => exact absurd rfl hr
      | message m => exact hok.2.1
      | _ => exact hok.2
    exact ⟨h.frame, h.genesis, ht', hp, hoth ▸ hold, hoth ▸ h.stamp_parent⟩

/-- Every state reachable from a start up to the vote permission satisfies
the invariant. -/
private theorem inv_of_reachable {FGP : Type} {self : Fin sp.n}
    {U : Set (Blk sp.n FGP)} (hU : Coherent U) {s₀ : ACState sp.n}
    {A : (goldilocksAC sp FGP).State} {Φ : (goldilocksAC sp FGP).Frm} {t₀ : Time}
    (h₀ : VoteStart sp.genesisRoot s₀)
    (h : (goldilocksAC sp FGP).ReachableAtFrom s₀ self U A Φ t₀) :
    Inv sp U A Φ t₀ := by
  induction h with
  | init Φ hi hf =>
    obtain ⟨m, rfl⟩ := voteStart_iff.1 h₀
    obtain ⟨htree, hroot, -, hpar, -⟩ := hi
    have hF : ∀ X ∈ Φ.tree, X = Φ.F := fun X hX => by rw [htree] at hX; exact hX
    refine ⟨hf, ⟨Φ.F, hf.2 (htree ▸ rfl), hroot, hpar⟩, le_rfl,
      fun σ => ⟨fun x hx => by simp [ACState.initial, ACState.pool] at hx,
        fun i => by simp [ACState.initial, ACState.pool]⟩,
      fun X hX => ?_, fun C hC Pa hPa _ => by rw [hF C hC, hF Pa hPa]⟩
    simp only [ACState.initial, hF X hX, hroot, ite_true]
    exact bot_le
  | step c _ ht hok ih => exact ih.step sp hU ht hok

/-- **A0.1, pool capacity**, at the states reachable from a start up to the vote
permission. -/
theorem pool_cap (FGP : Type) (self : Fin sp.n)
    (U : Set (Blk sp.n FGP)) (hU : Coherent U) {s₀ : ACState sp.n}
    (h₀ : VoteStart sp.genesisRoot s₀) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t₀ : Time)
    (h : (goldilocksAC sp FGP).ReachableAtFrom s₀ self U A Φ t₀) :
    ∀ σ, (∀ x ∈ A.pool σ, x.slot = σ) ∧
      ∀ i : Fin sp.n, ((A.pool σ).filter (fun x => x.val = i)).dedup.length ≤ 2 :=
  (inv_of_reachable sp hU h₀ h).pool

/-- At a reachable state, every block of the frame tree has a stamp at or before the time of the
last call (finite, or `−∞` for genesis). -/
theorem tree_blockStamp_le {FGP : Type} {self : Fin sp.n}
    {U : Set (Blk sp.n FGP)} (hU : Coherent U) {A : ACState sp.n} {Φ : Frm sp.n FGP} {t₀ : Time}
    (h : (goldilocksAC sp FGP).ReachableAt self U A Φ t₀) :
    ∀ X ∈ Φ.tree, A.blockStamp X.root ≤ ETime.of t₀ :=
  (inv_of_reachable sp hU (voteStart_initial _) h).stamp_le

/-- **A0.1, stamps along parent edges**, at the states reachable from a start up to the vote
permission. -/
theorem stamp_parent (FGP : Type) (self : Fin sp.n)
    (U : Set (Blk sp.n FGP)) (hU : Coherent U) {s₀ : ACState sp.n}
    (h₀ : VoteStart sp.genesisRoot s₀) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t₀ : Time)
    (h : (goldilocksAC sp FGP).ReachableAtFrom s₀ self U A Φ t₀) :
    ∀ B ∈ Φ.tree, ∀ Pa ∈ Φ.tree, B.parent = some Pa.root →
      A.blockStamp Pa.root ≤ A.blockStamp B.root :=
  (inv_of_reachable sp hU h₀ h).stamp_parent

end Consensus.Goldilocks.AC

end
