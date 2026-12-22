module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.RelTrace

public section

/-! # Goldilocks AC: the cases of `try_vote`

`try_vote` does one of three things. It waits: it leaves its input and emits nothing. Or it is
ready (`VoteReady`), moves to its read point (`votePoint`: the locks after the unlock and
`voted_slot ← s`), and stops there if the node may not vote in `s`. Or it casts its own vote
(`ownVote`) for the head of its walk (`voterHead`), admits it and runs the optimistic check.

`tryVote_ind` and `tryVoteWith_ind` are these cases as an induction rule. A proof about
`try_vote` uses them and the field lemmas below, and does not unfold the handler: a change to
when a node votes changes `VoteReady`, and a change to what it votes for changes `voterHead`. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}

variable (sp) in
/-- The state at which `try_vote` reads in slot `s`: the locks after the unlock (for `s > 0`) and
`voted_slot ← s`. -/
def votePoint (L : Set Lock) (A : ACState sp.n) (s : Nat) : ACState sp.n :=
  { (if 0 < s then { A with locks := L } else A) with votedSlot := s }

variable (sp) in
/-- The head of a voter's walk at the read point `R`. -/
noncomputable def voterHead (R : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) : Blk sp.n FGP :=
  getHead sp R Φ t (Φ.viableTree (voteDomain sp R Φ (sp.slot t)))
    (mergedVoteView sp R Φ (sp.slot t)) ((sp.slot t : Int) - 1)

variable (sp) in
/-- The walk lets a node vote now: it is at the vote deadline `t_s + Δ` or later, or the head of
its walk is already a block of slot `s > 0`. This is the early-vote rule. -/
def HeadReady (R : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) : Prop :=
  ¬ (t < sp.ts (sp.slot t) + sp.Δ ∧ (sp.slot t = 0 ∨ (voterHead sp R Φ t).slot ≠ sp.slot t))

variable (sp) in
/-- `try_vote` passes its guard: the node is joined and has not voted in the slot, it is not
past the vote deadline, and its walk lets it vote now. -/
def VoteReady (L : Set Lock) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) : Prop :=
  joined sp A t ∧ A.votedSlot ≠ sp.slot t ∧ t ≤ sp.ts (sp.slot t) + sp.Δ ∧
    HeadReady sp (votePoint sp L A (sp.slot t)) Φ t

variable (sp) in
/-- The vote that `self` casts at the read point `R`. -/
noncomputable def ownVote (self : Fin sp.n) (R : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    Em sp FGP :=
  { msg := { val := self, slot := sp.slot t, head := (voterHead sp R Φ t).root }
    readPoint := R
    head := some { head := voterHead sp R Φ t, start := getAnchor sp R Φ t,
                   dom := voteDomain sp R Φ (sp.slot t) } }

/-! ## Fields -/

section Fields

variable (L : Set Lock) (A : ACState sp.n) (s : Nat)

theorem votePoint_eq : votePoint sp L A s =
    { (if 0 < s then { A with locks := L } else A) with votedSlot := (s : Int) } := by rfl

@[simp] theorem votePoint_locks : (votePoint sp L A s).locks = if 0 < s then L else A.locks := by
  unfold votePoint; split <;> rfl

@[simp] theorem votePoint_votedSlot : (votePoint sp L A s).votedSlot = s := by rfl

@[simp] theorem votePoint_entries : (votePoint sp L A s).entries = A.entries := by
  unfold votePoint; split <;> rfl

@[simp] theorem votePoint_pool : (votePoint sp L A s).pool = A.pool := by
  unfold votePoint; split <;> rfl

@[simp] theorem votePoint_voteStamp : (votePoint sp L A s).voteStamp = A.voteStamp := by
  unfold votePoint; split <;> rfl

@[simp] theorem votePoint_blockStamp : (votePoint sp L A s).blockStamp = A.blockStamp := by
  unfold votePoint; split <;> rfl

@[simp] theorem votePoint_restartTime : (votePoint sp L A s).restartTime = A.restartTime := by
  unfold votePoint; split <;> rfl

@[simp] theorem votePoint_latestConfirmed :
    (votePoint sp L A s).latestConfirmed = A.latestConfirmed := by
  unfold votePoint; split <;> rfl

@[simp] theorem votePoint_saved : (votePoint sp L A s).saved = A.saved := by
  unfold votePoint; split <;> rfl

@[simp] theorem votePoint_mayVote : (votePoint sp L A s).mayVote = A.mayVote := by
  unfold votePoint; split <;> rfl

theorem votePoint_view (Φ : Frm sp.n FGP) (σ : Nat) :
    mergedVoteView sp (votePoint sp L A s) Φ σ = mergedVoteView sp A Φ σ := by
  unfold votePoint; split <;> rfl

theorem voterHead_eq (R : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) : voterHead sp R Φ t =
    getHead sp R Φ t (Φ.viableTree (voteDomain sp R Φ (sp.slot t)))
      (mergedVoteView sp R Φ (sp.slot t)) ((sp.slot t : Int) - 1) := by rfl

variable (self : Fin sp.n) (R : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)

@[simp] theorem ownVote_msg : (ownVote sp self R Φ t).msg =
    { val := self, slot := sp.slot t, head := (voterHead sp R Φ t).root } := by rfl

@[simp] theorem ownVote_readPoint : (ownVote sp self R Φ t).readPoint = R := by rfl

@[simp] theorem ownVote_head : (ownVote sp self R Φ t).head =
    some { head := voterHead sp R Φ t, start := getAnchor sp R Φ t,
           dom := voteDomain sp R Φ (sp.slot t) } := by rfl

end Fields

/-! ## The guard -/

theorem headReady_iff {R : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time} : HeadReady sp R Φ t ↔
    ¬ (t < sp.ts (sp.slot t) + sp.Δ ∧
      (sp.slot t = 0 ∨ (voterHead sp R Φ t).slot ≠ sp.slot t)) := by rfl

theorem headReady_of_le {R : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    (h : sp.ts (sp.slot t) + sp.Δ ≤ t) : HeadReady sp R Φ t :=
  fun h' => absurd h'.1 h.not_gt

theorem voteReady_iff {L : Set Lock} {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time} :
    VoteReady sp L A Φ t ↔ joined sp A t ∧ A.votedSlot ≠ sp.slot t ∧
      t ≤ sp.ts (sp.slot t) + sp.Δ ∧ HeadReady sp (votePoint sp L A (sp.slot t)) Φ t := by rfl

section Guard

variable {L : Set Lock} {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}

theorem VoteReady.joined (h : VoteReady sp L A Φ t) : joined sp A t := h.1

theorem VoteReady.not_voted (h : VoteReady sp L A Φ t) : A.votedSlot ≠ sp.slot t := h.2.1

theorem VoteReady.time_le (h : VoteReady sp L A Φ t) : t ≤ sp.ts (sp.slot t) + sp.Δ := h.2.2.1

theorem VoteReady.head (h : VoteReady sp L A Φ t) :
    HeadReady sp (votePoint sp L A (sp.slot t)) Φ t := h.2.2.2

/-- At the vote deadline a joined node that has not voted is ready. -/
theorem voteReady_at_deadline (hj : AC.joined sp A t) (hv : A.votedSlot ≠ sp.slot t)
    (ht : t = sp.ts (sp.slot t) + sp.Δ) : VoteReady sp L A Φ t :=
  ⟨hj, hv, ht.le, headReady_of_le ht.ge⟩

end Guard

/-! ## The cases -/

private theorem tryVoteWith_core {P : ACState sp.n × List (Em sp FGP) → Prop} {self : Fin sp.n}
    {L : Set Lock} {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time}
    (wait : ¬ VoteReady sp L A Φ t → P (A, []))
    (silent : VoteReady sp L A Φ t → A.mayVote (sp.slot t) = false →
      P (votePoint sp L A (sp.slot t), []))
    (cast : VoteReady sp L A Φ t → A.mayVote (sp.slot t) = true →
      P (optimisticConfirmation sp (admitVote sp (votePoint sp L A (sp.slot t)) t
          (ownVote sp self (votePoint sp L A (sp.slot t)) Φ t).msg) Φ t,
        [ownVote sp self (votePoint sp L A (sp.slot t)) Φ t])) :
    P (tryVoteWith sp self L A Φ t) := by
  have hH : voterHead sp (votePoint sp L A (sp.slot t)) Φ t =
      getHead sp (if 0 < sp.slot t then { A with locks := L } else A) Φ t
        (Φ.viableTree (voteDomain sp (if 0 < sp.slot t then { A with locks := L } else A) Φ
          (sp.slot t))) (mergedVoteView sp A Φ (sp.slot t)) ((sp.slot t : Int) - 1) := by
    unfold voterHead votePoint
    split <;> rfl
  unfold tryVoteWith
  dsimp only
  by_cases h₁ : ¬ joined sp A t ∨ A.votedSlot = sp.slot t ∨ sp.ts (sp.slot t) + sp.Δ < t
  · rw [ite_eq_left h₁]
    exact wait fun h => h₁.elim (absurd h.1) (Or.rec h.2.1 (absurd · h.2.2.1.not_gt))
  rw [ite_eq_right h₁]
  by_cases h₂ : t < sp.ts (sp.slot t) + sp.Δ ∧ (sp.slot t = 0 ∨
      (voterHead sp (votePoint sp L A (sp.slot t)) Φ t).slot ≠ sp.slot t)
  · have hw := wait fun h => h.2.2.2 h₂
    rw [hH] at h₂
    rw [ite_eq_left h₂]
    exact hw
  have h : VoteReady sp L A Φ t := by
    simp only [not_or, not_not, not_lt] at h₁
    exact ⟨h₁.1, h₁.2.1, h₁.2.2, h₂⟩
  rw [hH] at h₂
  rw [ite_eq_right h₂]
  cases hm : A.mayVote (sp.slot t) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact silent h hm
  | true =>
    have hc := cast h hm
    unfold ownVote at hc
    rw [hH] at hc
    simp only [↓reduceIte]
    unfold votePoint at hc
    split_ifs at hc ⊢ <;> exact hc

/-- **The cases of `try_vote`**, with the locks `L` after the unlock given: it waits, it is ready
but may not vote, or it casts its own vote. -/
theorem tryVoteWith_ind {P : ACState sp.n × List (Em sp FGP) → Prop} {self : Fin sp.n}
    {L : Set Lock} {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time} (wait : P (A, []))
    (silent : VoteReady sp L A Φ t → A.mayVote (sp.slot t) = false →
      P (votePoint sp L A (sp.slot t), []))
    (cast : VoteReady sp L A Φ t → A.mayVote (sp.slot t) = true →
      P (optimisticConfirmation sp (admitVote sp (votePoint sp L A (sp.slot t)) t
          (ownVote sp self (votePoint sp L A (sp.slot t)) Φ t).msg) Φ t,
        [ownVote sp self (votePoint sp L A (sp.slot t)) Φ t])) :
    P (tryVoteWith sp self L A Φ t) :=
  tryVoteWith_core (fun _ => wait) silent cast

/-- A ready node that may vote in the slot casts its own vote. -/
theorem tryVoteWith_cast {self : Fin sp.n} {L : Set Lock} {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} (h : VoteReady sp L A Φ t) (hm : A.mayVote (sp.slot t) = true) :
    tryVoteWith sp self L A Φ t =
      (optimisticConfirmation sp (admitVote sp (votePoint sp L A (sp.slot t)) t
          (ownVote sp self (votePoint sp L A (sp.slot t)) Φ t).msg) Φ t,
        [ownVote sp self (votePoint sp L A (sp.slot t)) Φ t]) :=
  tryVoteWith_core (P := (· = _)) (absurd h) (fun _ hn => by simp [hm] at hn) fun _ _ => rfl

/-- A ready node that may not vote in the slot stops at its read point. -/
theorem tryVoteWith_silent {self : Fin sp.n} {L : Set Lock} {A : ACState sp.n}
    {Φ : Frm sp.n FGP} {t : Time} (h : VoteReady sp L A Φ t)
    (hm : A.mayVote (sp.slot t) = false) :
    tryVoteWith sp self L A Φ t = (votePoint sp L A (sp.slot t), []) :=
  tryVoteWith_core (P := (· = _)) (absurd h) (fun _ _ => rfl) fun _ hn => by simp [hm] at hn

/-- A node that is not ready waits. -/
theorem tryVoteWith_wait {self : Fin sp.n} {L : Set Lock} {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} (h : ¬ VoteReady sp L A Φ t) : tryVoteWith sp self L A Φ t = (A, []) :=
  tryVoteWith_core (P := (· = _)) (fun _ => rfl) (absurd · h) (absurd · h)

/-- At the vote deadline, a joined node that has not voted and may vote casts a vote of the
slot. -/
theorem tryVote_casts (self : Fin sp.n) {A : ACState sp.n} (Φ : Frm sp.n FGP) {t : Time}
    (hj : joined sp A t) (hv : A.votedSlot ≠ sp.slot t) (ht : t = sp.ts (sp.slot t) + sp.Δ)
    (hm : A.mayVote (sp.slot t) = true) :
    ∃ e ∈ (tryVote sp self A Φ t).2, e.msg.slot = sp.slot t := by
  change ∃ e ∈ (tryVoteWith sp self _ A Φ t).2, _
  rw [tryVoteWith_cast (voteReady_at_deadline hj hv ht) hm]
  exact ⟨_, List.mem_singleton_self _, by rw [ownVote_msg]⟩

/-- **The cases of `try_vote`.** -/
theorem tryVote_ind {P : ACState sp.n × List (Em sp FGP) → Prop} {self : Fin sp.n}
    {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time} (wait : P (A, []))
    (silent : ∀ L, L = unlock sp A.locks Φ t ((sp.slot t : Int) - 1)
        (mergedVoteView sp A Φ (sp.slot t)) → VoteReady sp L A Φ t →
      A.mayVote (sp.slot t) = false → P (votePoint sp L A (sp.slot t), []))
    (cast : ∀ L, L = unlock sp A.locks Φ t ((sp.slot t : Int) - 1)
        (mergedVoteView sp A Φ (sp.slot t)) → VoteReady sp L A Φ t →
      A.mayVote (sp.slot t) = true →
      P (optimisticConfirmation sp (admitVote sp (votePoint sp L A (sp.slot t)) t
          (ownVote sp self (votePoint sp L A (sp.slot t)) Φ t).msg) Φ t,
        [ownVote sp self (votePoint sp L A (sp.slot t)) Φ t])) :
    P (tryVote sp self A Φ t) :=
  tryVoteWith_ind (L := unlock sp A.locks Φ t ((sp.slot t : Int) - 1)
    (mergedVoteView sp A Φ (sp.slot t))) wait (silent _ rfl) (cast _ rfl)

end Consensus.Goldilocks.AC

end
