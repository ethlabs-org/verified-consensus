module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote

public section

/-! # Goldilocks AC: pools and stamps at reachable states (A0.1, A0.7, A0.9)

The ACBase statements that ACSteps does not use: admission slots, stable stamps and carried votes
(A0.1), what a joined node kept at its restarts (A0.7) and the proposal payload (A0.9); and the
properties every call other than the restart keeps (`VoteClosed`). Stable resolution (A0.2) and
the merged view's opponents (A0.3) are in `Resolution`. -/

namespace Consensus.Goldilocks.AC

variable (sp : ACParams)

section Admission

variable {sp} {FGP : Type}

/-- A pool vote after an admission was held before it, or is the admitted vote, of slot
`slot(t) − 1` or `slot(t)`. -/
private theorem mem_admitVote_pool {A : ACState sp.n} {t : Time} {v x : Vote sp.n} {σ : Nat}
    (hx : x ∈ (admitVote sp A t v).pool σ) :
    x ∈ A.pool σ ∨ (x = v ∧ (x.slot + 1 = sp.slot t ∨ x.slot = sp.slot t)) := by
  unfold admitVote at hx
  split_ifs at hx
  · exact Or.inl hx
  · exact Or.inl hx
  · simp only [AC.pool_append, Function.update_apply] at hx
    split_ifs at hx with hσ
    · rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl (hσ ▸ hx)
      · obtain rfl := List.mem_singleton.mp hx
        exact Or.inr ⟨rfl, by omega⟩
    · exact Or.inl hx

theorem optimistic_pool_eq (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (optimisticConfirmation sp A Φ t).pool = A.pool := by
  rw [optimisticConfirmation_state]
  rfl

theorem updateConfirmation_pool_eq (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (s : Nat) : (updateConfirmation sp A Φ t s).pool = A.pool := by
  rw [updateConfirmation_state]
  rfl

end Admission

/-! ### Pools only grow outside a restart; carried votes -/

section Grows

variable {sp} {FGP : Type}

/-- Every pool of `A` is contained in the same pool of `A'`. -/
def Grows (A A' : ACState sp.n) : Prop := ∀ σ, ∀ x ∈ A.pool σ, x ∈ A'.pool σ

/-- Membership form of `Grows`, for other modules. -/
theorem Grows.mem {A A' : ACState sp.n} (h : Grows A A') {σ : Nat} {x : Vote sp.n}
    (hx : x ∈ A.pool σ) : x ∈ A'.pool σ :=
  h σ x hx

theorem grows_admitVote (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    Grows A (admitVote sp A t v) := by
  intro σ x hx
  unfold admitVote
  split_ifs
  · exact hx
  · exact hx
  · simp only [AC.pool_append, Function.update_apply]
    split_ifs with hσ
    · subst hσ; exact List.mem_append_left _ hx
    · exact hx

/-- A vote of slot `slot(t) − 1` or `slot(t)` offered to admission at `t` ends up in its pool, or
its validator then has two distinct votes there. -/
theorem admitVote_held (A : ACState sp.n) (t : Time) (v : Vote sp.n)
    (h₁ : (sp.slot t : Int) - 1 ≤ v.slot) (h₂ : v.slot ≤ sp.slot t) :
    v ∈ (admitVote sp A t v).pool v.slot ∨
      v.val ∈ equivocators {x | x ∈ (admitVote sp A t v).pool v.slot} := by
  unfold admitVote
  split_ifs with ha hb
  · exact Or.inl ((ha.resolve_left h₁.not_gt).resolve_left h₂.not_gt)
  · rw [← List.card_toFinset] at hb
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.1 hb
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha hb
    exact Or.inr ⟨a, ha.1, b, hb.1, hab, ha.2, hb.2⟩
  · left
    simp [AC.pool_append]

/-- Equivocators of a larger vote set include those of a smaller one. -/
theorem equivocators_mono {S T : Set (Vote sp.n)} (h : S ⊆ T) : equivocators S ⊆ equivocators T :=
  fun _ ⟨x, hx, y, hy, hxy, hxi, hyi⟩ => ⟨x, h hx, y, h hy, hxy, hxi, hyi⟩

end Grows

/-! ### What every call other than the restart keeps -/

section VoteClosed

variable {sp} {FGP : Type}

/-- `P` is closed under admission at `t` and under every change that keeps the pools and the vote
stamps: then every call at `t` other than the restart keeps it (`VoteClosed.step`). -/
structure VoteClosed (t : Time) (P : ACState sp.n → Prop) : Prop where
  admit : ∀ A v, P A → P (admitVote sp A t v)
  congr : ∀ A A' : ACState sp.n, A'.entries = A.entries → P A → P A'

private theorem VoteClosed.optimistic {t : Time} {P : ACState sp.n → Prop} (hP : VoteClosed t P)
    {A : ACState sp.n} (Φ : Frm sp.n FGP) (h : P A) : P (optimisticConfirmation sp A Φ t) :=
  hP.congr A _ (by rw [optimisticConfirmation_state]) h

private theorem VoteClosed.tryVote {t : Time} {P : ACState sp.n → Prop} (hP : VoteClosed t P)
    (self : Fin sp.n) {A : ACState sp.n} (Φ : Frm sp.n FGP) (h : P A) :
    P (tryVote sp self A Φ t).1 := by
  have hp (L) : P (votePoint sp L A (sp.slot t)) := hP.congr A _ (votePoint_entries _ _ _) h
  exact tryVote_ind (P := fun r => P r.1) h (fun L _ _ _ => hp L)
    fun L _ _ _ => hP.optimistic Φ (hP.admit _ _ (hp L))

theorem VoteClosed.step {t : Time} {P : ACState sp.n → Prop} (hP : VoteClosed t P)
    (self : Fin sp.n) {A : ACState sp.n} (Φ : Frm sp.n FGP)
    {c : (goldilocksAC sp FGP).Call} (hc : c ≠ .restart) (h : P A) :
    P ((goldilocksAC sp FGP).step self A Φ t c).1 := by
  cases c with
  | block B => exact hP.tryVote self Φ (hP.optimistic Φ (hP.congr A _ rfl h))
  | message m => exact hP.tryVote self Φ (hP.optimistic Φ (hP.admit A m h))
  | restart => exact absurd rfl hc
  | proposal => simpa only [goldilocksAC, ACInterface.step, acProposal_state] using h
  | toFG => simpa only [goldilocksAC, ACInterface.step, acToFG_state] using h
  | tick =>
    have hu {B : ACState sp.n} (s : Nat) (hB : P B) : P (updateConfirmation sp B Φ t s) :=
      hP.congr B _ (by rw [updateConfirmation_state]) hB
    have hv := hP.tryVote self Φ h
    change P (acOnTick sp self A Φ t).1
    rw [acOnTick_state_eq_phases]
    dsimp only
    split_ifs
    · exact hu _ hv
    · exact hu _ h
    · exact hv
    · exact h
    · exact h

theorem grows_tryVote (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    Grows A (tryVote sp self A Φ t).1 :=
  VoteClosed.tryVote (P := Grows A) ⟨fun B v h σ x hx => grows_admitVote B t v σ x (h σ x hx),
    fun B C he h σ x hx => by simpa only [ACState.pool, he] using h σ x hx⟩ self Φ fun _ _ h => h

end VoteClosed

/-- **A0.1, admission slots.** -/
theorem admission_slots : AdmissionSlots sp := by
  intro FGP self A Φ' t c
  dsimp only
  intro σ x hx
  by_cases hc : c = .restart
  · subst hc; exact (List.not_mem_nil hx).elim
  refine (VoteClosed.step (P := fun B => ∀ σ, ∀ x ∈ B.pool σ, x ∈ A.pool σ ∨
    x.slot + 1 = sp.slot t ∨ x.slot = sp.slot t) ⟨fun B v h σ x hx => ?_,
      fun B C he h σ x hx => h σ x (by simpa only [ACState.pool, he] using hx)⟩ self Φ' hc
        (fun _ _ => Or.inl) σ x hx).imp_left fun h => ⟨h, hc⟩
  exact (mem_admitVote_pool hx).elim (h σ x) fun h => Or.inr h.2

/-- **A0.1, a block adds no vote but the node's own.** -/
theorem block_adds_only_own_vote : BlockAddsOnlyOwnVote sp := by
  intro FGP self A Φ' t B
  have key (P : ACState sp.n) : ∀ σ, ∀ x ∈ (tryVote sp self P Φ' t).1.pool σ, x ∈ P.pool σ ∨
      (x.val = self ∧ x.slot = sp.slot t) := by
    refine tryVote_ind (P := fun r => ∀ σ, ∀ x ∈ r.1.pool σ, x ∈ P.pool σ ∨
      (x.val = self ∧ x.slot = sp.slot t)) (fun _ _ => Or.inl)
      (fun L _ _ _ σ x hx => Or.inl (by simpa using hx)) fun L _ _ _ σ x hx => ?_
    rw [optimistic_pool_eq] at hx
    rw [← votePoint_pool L P (sp.slot t)]
    exact (mem_admitVote_pool hx).imp_right fun ⟨h, _⟩ => by simp [h]
  exact fun σ x hx => (key _ σ x hx).imp_left fun h => by rwa [optimistic_pool_eq] at h

/-- Admission keeps every pool free of duplicates (it appends only a vote the pool lacks). -/
private theorem admitVote_nodup {A : ACState sp.n} (h : ∀ σ, (A.pool σ).Nodup) (t : Time)
    (v : Vote sp.n) : ∀ σ, ((admitVote sp A t v).pool σ).Nodup := by
  intro σ
  unfold admitVote
  split_ifs with h₁
  · exact h σ
  · exact h σ
  · simp only [AC.pool_append, Function.update_apply]
    split_ifs with hσ
    · subst hσ
      rw [List.nodup_append_comm]
      exact List.nodup_cons.2 ⟨fun hv => h₁ (Or.inr (Or.inr hv)), h _⟩
    · exact h σ

/-- Every pool is free of duplicates at a state reachable from one with empty pools. -/
private theorem pool_nodup_from {FGP : Type}
    {s₀ : (goldilocksAC sp FGP).State} (h₀ : ∀ σ, (s₀ : ACState sp.n).pool σ = [])
    {self : Fin sp.n} {U : Set (Blk sp.n FGP)} {A : (goldilocksAC sp FGP).State}
    {Φ : (goldilocksAC sp FGP).Frm} {t₀ : Time}
    (hr : (goldilocksAC sp FGP).ReachableAtFrom s₀ self U A Φ t₀) :
    ∀ σ, ((A : ACState sp.n).pool σ).Nodup := by
  induction hr with
  | init => simp [h₀]
  | @step A Φ Φ' t t' c hr ht hok ih =>
    by_cases hc : c = .restart
    · subst hc
      exact fun σ => List.nodup_nil
    · exact VoteClosed.step (P := fun A => ∀ σ, (A.pool σ).Nodup)
        ⟨fun A v h => admitVote_nodup sp h t' v,
          fun A A' hp h σ => by simpa only [ACState.pool, hp] using h σ⟩ self Φ' hc ih

/-- **A0.9 from a start `s₀` with empty pools** (the initial state, or a start that differs from
it only in `mayVote`). The payload of a proposal at `t_σ` is the slot-`(σ−1)` vote view of the
pool, whose votes are of slot `σ − 1` (the pool form, kept by every call) and whose support is
among its votes. -/
theorem proposal_payload_valid_from {FGP : Type}
    {s₀ : (goldilocksAC sp FGP).State} (h₀ : ∀ σ, (s₀ : ACState sp.n).pool σ = [])
    (self : Fin sp.n) (U : Set (Blk sp.n FGP)) (A : (goldilocksAC sp FGP).State)
    (Φ : (goldilocksAC sp FGP).Frm) (t₀ : Time)
    (hr : (goldilocksAC sp FGP).ReachableAtFrom s₀ self U A Φ t₀) :
    ∀ σ : Nat, t₀ ≤ sp.toParams.slotTime σ → ∀ d p,
      ((goldilocksAC sp FGP).proposal A Φ (sp.toParams.slotTime σ)).2 = some (d, p) →
      ∀ B : Blk sp.n FGP, B.slot = σ → B.acPayload = p → validPayload B := by
  have hpool : ∀ σ, (∀ m ∈ (A : ACState sp.n).pool σ, m.slot = σ) ∧
      ∀ x : Fin sp.n,
        (((A : ACState sp.n).pool σ).filter (fun m => m.val = x)).dedup.length ≤ 2 := by
    induction hr with
    | init => intro σ; simp [h₀]
    | step c _ _ _ ih => exact step_pool_cap self _ _ _ c ih
  intro σ _ d p hp B hBs hBp
  have hσ : sp.slot (sp.toParams.slotTime σ) = σ := by
    rw [sp.slotTime_eq]
    exact slot_of_mem sp σ (by simp [ACParams.ts]) (by
      simp only [ACParams.ts]; push_cast; have := sp.toParams.hΔ; linarith)
  change (acProposal sp A Φ (sp.toParams.slotTime σ)).2 = some (d, p) at hp
  replace hBp := hBp.trans (acProposal_payload hp)
  rw [hσ] at hBp
  have hnd := pool_nodup_from sp h₀ hr
  have hvotes : declaredHeadVotes B = ((A : ACState sp.n).poolAt ((σ : Int) - 1)).filter
      (fun v => (A : ACState sp.n).voteStamp v < ⊤) := by
    simp only [declaredHeadVotes, hBp, voteViewList]
  have hsupp : declaredSupportVotes B = (declaredHeadVotes B).filter
      (fun v => resolutionTime (A : ACState sp.n) Φ v < ⊤) := by
    simp only [declaredSupportVotes, declaredHeadVotes, hBp, voteViewList]
  have hsub : (declaredHeadVotes B).Sublist ((A : ACState sp.n).pool (σ - 1)) := by
    rw [hvotes]
    refine List.filter_sublist.trans ?_
    simp only [ACState.poolAt]
    split_ifs with hneg
    · exact List.nil_sublist _
    · rw [show ((σ : Int) - 1).toNat = σ - 1 by omega]
  refine ⟨fun v hv => ?_, hsupp ▸ List.filter_sublist, (hnd _).sublist hsub, fun i => ?_⟩
  · rw [hvotes] at hv
    simp only [List.mem_filter, ACState.poolAt] at hv
    split_ifs at hv with hneg
    · simp at hv
    · have := (hpool _).1 v hv.1
      omega
  · have h := (hpool (σ - 1)).2 i
    rw [((hnd _).filter _).dedup] at h
    exact (hsub.filter _).length_le.trans h

/-- **A0.9.** `proposal_payload_valid_from` at the initial state. -/
theorem proposal_payload_valid : ProposalPayloadValid sp :=
  fun _ self U _ A Φ t₀ hr => proposal_payload_valid_from sp (fun _ => rfl) self U A Φ t₀ hr

/-- At a reachable state, every pool vote is of a slot at most the slot of the last call's time
(admission at `t` takes votes of slot `slot(t) − 1` or `slot(t)`, and calls are at nondecreasing
times from `0`). -/
private theorem pool_slot_le {FGP : Type} {self : Fin sp.n}
    {U : Set (Blk sp.n FGP)} {A : (goldilocksAC sp FGP).State}
    {Φ : (goldilocksAC sp FGP).Frm} {t₀ : Time}
    (h : (goldilocksAC sp FGP).ReachableAt self U A Φ t₀) :
    0 ≤ t₀ ∧ ∀ σ, ∀ x ∈ (A : ACState sp.n).pool σ, x.slot ≤ sp.slot t₀ := by
  induction h with
  | init => exact ⟨le_rfl, fun σ x hx => (List.not_mem_nil hx).elim⟩
  | @step A Φ Φ' t t' c hr ht hok ih =>
    refine ⟨ih.1.trans ht, fun σ x hx => ?_⟩
    rcases admission_slots sp FGP self A Φ' t' c σ x hx with ⟨hx, -⟩ | hx | hx
    · exact (ih.2 σ x hx).trans (slot_mono sp ih.1 ht)
    · omega
    · omega

/-- The stamp invariant at a reachable state with frame `Φ`, inside `U`: every
stamped root names a block of `U` that is in the tree or does not extend `Φ.F`. -/
private structure SInv {sp : ACParams} {FGP : Type} (U : Set (Blk sp.n FGP)) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) : Prop where
  block : ∀ r, A.blockStamp r ≠ ⊤ → ∃ X ∈ U, X.root = r ∧ (X ∈ Φ.tree ∨ ¬ Anc U Φ.F X)
  frame : FrameOK Φ ∧ Φ.tree ⊆ U
  genesis : ∃ G ∈ U, G.root = sp.genesisRoot ∧ G.parent = none

/-- The initial state stamps only the genesis root. -/
private theorem genesis_of_stamped {n g r : Nat}
    (h : (ACState.initial g : ACState n).blockStamp r ≠ ⊤) : r = g := by
  by_contra hne
  exact h (by simp [ACState.initial, hne])

/-- A frame step puts its block in the tree. -/
private theorem frameStep_mem {n : Nat} {FGP : Type} {Φ Φ' : Frm n FGP} {B : Blk n FGP}
    (hs : FrameStep Φ B Φ') : B ∈ Φ'.tree := by
  rw [hs.tree_eq]
  exact ⟨Set.mem_insert _ _, hs.F'_anc_B⟩

/-- The stamp invariant holds at every reachable state. -/
private theorem sinv_of_reachable {FGP : Type} {self : Fin sp.n}
    {U : Set (Blk sp.n FGP)} (hU : Coherent U) {A : (goldilocksAC sp FGP).State}
    {Φ : (goldilocksAC sp FGP).Frm} {t₀ : Time}
    (h : (goldilocksAC sp FGP).ReachableAt self U A Φ t₀) : SInv U A Φ := by
  induction h with
  | init Φ hi hf =>
    obtain ⟨htree, hroot, -, hpar, -⟩ := hi
    have hFt : Φ.F ∈ Φ.tree := htree ▸ rfl
    exact ⟨fun r hr => ⟨Φ.F, hf.2 hFt, hroot.trans (genesis_of_stamped hr).symm, Or.inl hFt⟩, hf,
      Φ.F, hf.2 hFt, hroot, hpar⟩
  | @step A Φ Φ' t t' c hr ht hok ih =>
    have h0 : 0 ≤ t' := (pool_slot_le sp hr).1.trans ht
    have hΦ' := hok.1
    have hret := callOK_retains sp hU ih.frame hok
    have hstep := step_blockStamp_eq self A hΦ'.1 h0 c
    refine ⟨fun r hr' => ?_, hΦ', ih.genesis⟩
    -- a stamped root names a block of the new tree, genesis, or had a stamp before the call
    have hcase : (∃ X ∈ Φ'.tree, X.root = r) ∨ r = sp.genesisRoot ∨ A.blockStamp r ≠ ⊤ := by
      by_cases hc : c = .restart
      · subst hc
        rcases (restart_state sp FGP self A Φ' t' hΦ'.1 h0).2.2.2.2.2.2.2.2.2 r with
          hq | ⟨-, -, hX⟩
        · exact Or.inr (Or.inl (genesis_of_stamped (hq ▸ hr')))
        · exact Or.inl hX
      by_cases hb : ∃ B, c = .block B
      · obtain ⟨B, rfl⟩ := hb
        rw [hstep.1 B rfl, Function.update_apply] at hr'
        split_ifs at hr' with hrB
        · exact Or.inl ⟨B, frameStep_mem hok.2.1, hrB.symm⟩
        · exact Or.inr (Or.inr hr')
      · rw [hstep.2.2 (fun B hB => hb ⟨B, hB⟩) hc] at hr'
        exact Or.inr (Or.inr hr')
    rcases hcase with ⟨X, hX, hXr⟩ | rfl | hr'
    · exact ⟨X, hΦ'.2 hX, hXr, Or.inl hX⟩
    · obtain ⟨G, hG, hGr, hGp⟩ := ih.genesis
      refine ⟨G, hG, hGr, or_iff_not_imp_right.2 fun hA => ?_⟩
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (not_not.1 hA) with hFG | ⟨p, -, hp⟩
      · exact hFG ▸ hΦ'.1.rooted.1
      · cases hGp.symm.trans hp.2.2
    · obtain ⟨X, hXU, hXr, hX⟩ := ih.block r hr'
      refine ⟨X, hXU, hXr, or_iff_not_imp_right.2 fun hF => ?_⟩
      exact hret.2 X (hX.resolve_right (not_not.2 (hret.1.trans (not_not.1 hF)))) (not_not.1 hF)

/-- **A0.1, stamps.** -/
theorem stamp_stable : StampStable sp := by
  intro FGP self U hU A Φ t₀ hr c Φ' t ht hok hc
  dsimp only
  have h := sinv_of_reachable sp hU hr
  have h0 : 0 ≤ t := (pool_slot_le sp hr).1.trans ht
  refine ⟨fun x hx => ?_, fun r hr' => ?_⟩
  · have hm : x ∈ A.pool x.slot := by
      by_contra hn
      have he : (A.entries x.slot).lookup x = none := List.lookup_eq_none_iff.mpr (by
        intro p hp; simp only [bne_iff_ne]; exact fun eq => hn (List.mem_map.mpr ⟨p, hp, eq.symm⟩))
      exact hx (by simp [ACState.voteStamp, he])
    refine (VoteClosed.step (P := fun B => x ∈ B.pool x.slot ∧ B.voteStamp x = A.voteStamp x)
      ⟨fun B v ⟨hm, he⟩ => ⟨grows_admitVote B t v _ _ hm, ?_⟩, fun B C hp hB => by
        simpa only [ACState.pool, ACState.voteStamp, hp] using hB⟩ self Φ' hc ⟨hm, rfl⟩).2
    unfold admitVote
    split_ifs with h₁
    · exact he
    · exact he
    · rw [stamp_append _ _ _ (fun h => h₁ (Or.inr (Or.inr h))), Function.update_of_ne _, he]
      rintro rfl
      exact h₁ (Or.inr (Or.inr hm))
  have hstep := step_blockStamp_eq self A hok.1.1 h0 c
  by_cases hb : ∃ B, c = .block B
  · obtain ⟨B, rfl⟩ := hb
    rw [hstep.1 B rfl]
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    obtain ⟨X, hXU, hXr, hX⟩ := h.block _ hr'
    obtain ⟨⟨-, hΦ'U⟩, hst, -, -⟩ := hok
    obtain rfl : X = B := hU.1 hXU (hΦ'U (frameStep_mem hst)) hXr
    exact hX.elim hst.new fun hX => hX (Goldilocks.Anc.mono (Set.insert_subset hXU h.frame.2)
      (hst.F_anc_F'.trans hst.F'_anc_B))
  · rw [hstep.2.2 (fun B hB => hb ⟨B, hB⟩) hc]

/-- **A0.7, joining.** A joined node's restarts were before `t_{slot(t)−1}`, and before each the
node had been asleep after its previous call (at `t'`), so the votes it erased are of slot at most
`slot(t') < slot(t) − 1`. -/
theorem joined_keeps_votes : JoinedKeepsVotes sp := by
  intro FGP H U tr h y hy i ℓ hc hj j hji hr σ x hx
  have hle := (joined_awake sp FGP H U tr h y hy i ℓ hc hj).2 j hji hr
  obtain ⟨ℓr, hcr, hrr⟩ := hr
  obtain ⟨u, -, hu, -, hbefore⟩ := h.sleep_of_restart y hy j ℓr hcr hrr
  rcases tr.noCall_or_lastCall y j with hn | ⟨j', hj', ℓ', hc', hnb⟩
  · rw [tr.state_of_noCall hn, h.init y hy] at hx
    exact (List.not_mem_nil hx).elim
  · rw [tr.state_of_lastCall hc' hj' hnb] at hx
    have hxs := (pool_slot_le sp (localRun_reachable h y hy j' ℓ' hc')).2 σ x hx
    have := (ts_le_iff_le_slot sp (h.time_nonneg j') ((sp.slot (tr.time i) : Int) - 1)).not.mp
      (((hbefore j' hj' ℓ' hc').trans hu).trans_le hle).not_ge
    omega

end Consensus.Goldilocks.AC

end
