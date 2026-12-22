module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Invariant
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Locks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Events
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation

public section

/-! # Goldilocks AC: the vote branch of `try_vote`

Past its guard (joined, `voted_slot ≠ slot(t)`, by the slot's vote deadline `t_s + Δ`, and at the
deadline or with an unlocked walk head of slot `s > 0`), `try_vote` takes its vote branch
whether or not the node may vote in `s`: it unlocks (for `s > 0`; at `s = 0` it keeps the locks)
and sets `voted_slot ← s`, which is its read point. Only the emission and the own vote's
admission and optimistic check are gated by the vote permission (`tryVote_cast`,
`tryVote_silent`).
A call reaches `try_vote` from its unlock input (`callInput`): a tick at `t_s + Δ`,
a message or a block.

* `VoteBranchAt tr y j ℓ R`: call `j` of `y` reaches `try_vote`, passes its guard, and emits a
  vote read at `R` or leaves `R`;
* the step-level lift (`step_voteBranch`) and the characterisation of an honest vote branch
  (`voteBranchAt_input`, `voteBranchAt_spec`, `post_of_voteBranchAt`);
* a cast is a vote branch (`voteBranchAt_of_castAt`), and a vote branch of a node that may vote
  in the slot is a cast (`castAt_of_voteBranchAt`);
* where vote branches come from: a tick at the vote deadline (`voteBranchAt_of_tick`) and
  `voted_slot` (`voteBranchAt_of_votedSlot`). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}
  {H : Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
  {ini : Fin sp.n → ACState sp.n}

/-- **Call `j` of `y` (label `ℓ`) takes the vote branch of `try_vote`, with read point `R`.** The
call reaches `try_vote` (a tick at the slot's vote deadline `t_s + Δ`, a message or a block); the
guard of `try_vote` passes there, as `try_vote` reads it (joined, `voted_slot ≠ s`, by `t_s + Δ`,
and at `t_s + Δ` or with an unlocked walk head of slot `s > 0`; the receipt before `try_vote`
keeps the restart time and `voted_slot`, so they are read at the state before the call);
and the call emits a vote
read at `R`, or emits nothing and leaves `R`. -/
def VoteBranchAt (tr : GTrace sp FGP) (y : Fin sp.n) (j : Nat)
    (ℓ : ACLabel (goldilocksAC sp FGP)) (R : ACState sp.n) : Prop :=
  tr.CallAt y j ℓ ∧
    ((ℓ.call = .tick ∧ tr.time j = sp.ts (sp.slot (tr.time j)) + sp.Δ) ∨
      (∃ m, ℓ.call = .message m) ∨ ∃ B, ℓ.call = .block B) ∧
    joined sp (tr.state y j) (tr.time j) ∧ (tr.state y j).votedSlot ≠ sp.slot (tr.time j) ∧
    tr.time j ≤ sp.ts (sp.slot (tr.time j)) + sp.Δ ∧
    HeadReady sp R ℓ.frame (tr.time j) ∧
    ((∃ e ∈ ℓ.emits, e.readPoint = R) ∨
      (ℓ.emits = [] ∧ tr.post j = R ∧ R.votedSlot = sp.slot (tr.time j)))

theorem voteBranchAt_iff {y : Fin sp.n} {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {R : ACState sp.n} :
    VoteBranchAt tr y j ℓ R ↔ tr.CallAt y j ℓ ∧
      ((ℓ.call = .tick ∧ tr.time j = sp.ts (sp.slot (tr.time j)) + sp.Δ) ∨
        (∃ m, ℓ.call = .message m) ∨ ∃ B, ℓ.call = .block B) ∧
      joined sp (tr.state y j) (tr.time j) ∧ (tr.state y j).votedSlot ≠ sp.slot (tr.time j) ∧
      tr.time j ≤ sp.ts (sp.slot (tr.time j)) + sp.Δ ∧
      HeadReady sp R ℓ.frame (tr.time j) ∧
      ((∃ e ∈ ℓ.emits, e.readPoint = R) ∨
        (ℓ.emits = [] ∧ tr.post j = R ∧ R.votedSlot = sp.slot (tr.time j))) := by
  exact Iff.rfl

/-- The call of a vote branch. -/
theorem VoteBranchAt.callAt {y : Fin sp.n} {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {R : ACState sp.n} (hb : VoteBranchAt tr y j ℓ R) : tr.CallAt y j ℓ :=
  (voteBranchAt_iff.1 hb).1

variable (sp) in
/-- The state at which the call `c` runs `try_vote`: the state after the receipt and the optimistic
confirmation of a message or a block, else the state itself. -/
noncomputable abbrev callInput (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (goldilocksAC sp FGP).Call → ACState sp.n
  | .message v => optimisticConfirmation sp (admitVote sp A t v) Φ t
  | .block C => optimisticConfirmation sp (blockReceipt sp A t C) Φ t
  | _ => A

/-- The unlock input of a call keeps `voted_slot`, `restart_time` and the vote permission. -/
private theorem callInput_keeps (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) (c : (goldilocksAC sp FGP).Call) :
    (callInput sp A Φ t c).votedSlot = A.votedSlot ∧
      (callInput sp A Φ t c).restartTime = A.restartTime ∧
      (callInput sp A Φ t c).mayVote = A.mayVote := by
  cases c with
  | message v =>
    exact ⟨(optimistic_keeps _ _ _).1.trans (admitVote_keeps _ _ _).1,
      (optimistic_keeps _ _ _).2.trans (admitVote_keeps _ _ _).2,
      (optimisticConfirmation_mayVote _ _ _).trans (admitVote_mayVote _ _ _)⟩
  | block B =>
    exact ⟨(optimistic_keeps _ _ _).1.trans (blockReceipt_keeps _ _ _).1,
      (optimistic_keeps _ _ _).2.trans (blockReceipt_keeps _ _ _).2,
      (optimisticConfirmation_mayVote _ _ _).trans (blockReceipt_mayVote _ _ _)⟩
  | tick => exact ⟨rfl, rfl, rfl⟩
  | proposal => exact ⟨rfl, rfl, rfl⟩
  | toFG => exact ⟨rfl, rfl, rfl⟩
  | restart => exact ⟨rfl, rfl, rfl⟩

/-! ## Through a call -/

variable (sp) in
/-- `try_vote` passes its guard at the unlock input of the call `c`. -/
abbrev InputReady (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (c : (goldilocksAC sp FGP).Call) : Prop :=
  VoteReady sp (voteUnlock sp (callInput sp A Φ t c) Φ t) (callInput sp A Φ t c) Φ t

/-- **The vote branch through a call**: a call emits nothing and keeps `voted_slot` (a restart
resets it to `-1`); or it reaches `try_vote` (a tick at `t_s + Δ`, a message or a block), the
guard passes there, its unlock reads its unlock input `P`'s merged view, and the call is
`try_vote` from `P`. -/
theorem step_voteBranch (self : Fin sp.n)
    {A A' : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time} (hΦ : FrameOK Φ) (ht : 0 ≤ t)
    (c : (goldilocksAC sp FGP).Call) {es : List (Em sp FGP)}
    (hs : (goldilocksAC sp FGP).step self A Φ t c = (A', es)) :
    (es = [] ∧ (A'.votedSlot = A.votedSlot ∨ A'.votedSlot = -1)) ∨
      (((c = .tick ∧ t = sp.ts (sp.slot t) + sp.Δ) ∨ (∃ m, c = .message m) ∨
          ∃ B, c = .block B) ∧ InputReady sp A Φ t c ∧
        tryVote sp self (callInput sp A Φ t c) Φ t = (A', es)) := by
  have hkeep := callInput_keeps A Φ t c
  have ofTry : ((c = .tick ∧ t = sp.ts (sp.slot t) + sp.Δ) ∨ (∃ m, c = .message m) ∨
        ∃ B, c = .block B) →
      tryVote sp self (callInput sp A Φ t c) Φ t = (A', es) →
      (es = [] ∧ (A'.votedSlot = A.votedSlot ∨ A'.votedSlot = -1)) ∨
        (((c = .tick ∧ t = sp.ts (sp.slot t) + sp.Δ) ∨ (∃ m, c = .message m) ∨
            ∃ B, c = .block B) ∧ InputReady sp A Φ t c ∧
          tryVote sp self (callInput sp A Φ t c) Φ t = (A', es)) := by
    intro hk htv
    by_cases h : InputReady sp A Φ t c
    · exact Or.inr ⟨hk, h, htv⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (htv.symm.trans (tryVote_wait h))
      exact Or.inl ⟨rfl, Or.inl hkeep.1⟩
  cases c with
  | tick =>
    change acOnTick sp self A Φ t = (A', es) at hs
    unfold acOnTick at hs
    dsimp only at hs
    have hΔ := sp.toParams.hΔ
    split_ifs at hs with hj h₂ h₁ h₁ <;> try dsimp only at hs
    all_goals first
      | exact ofTry (Or.inl ⟨rfl, by assumption⟩) hs
      | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs; exact Or.inl ⟨rfl, Or.inl rfl⟩)
      | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
         exact Or.inl ⟨rfl, Or.inl (updateConfirmation_keeps _ _ _ _).1⟩)
      | (exfalso; linarith [h₂.1, h₁])
  | proposal =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    exact Or.inl ⟨rfl, Or.inl (congrArg ACState.votedSlot (acProposal_state sp A Φ t))⟩
  | toFG =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    exact Or.inl ⟨rfl, Or.inl (acToFG_keeps _ _ _).1⟩
  | message v => exact ofTry (Or.inr (Or.inl ⟨v, rfl⟩)) hs
  | block B => exact ofTry (Or.inr (Or.inr ⟨B, rfl⟩)) hs
  | restart =>
    obtain ⟨he, -, -, -, hv, -⟩ := restart_state sp FGP self A Φ t hΦ ht
    change acRestart sp self A Φ t = (A', es) at hs
    rw [hs] at he hv
    exact Or.inl ⟨he, Or.inr hv⟩

/-- A call that reaches `try_vote`, joined, runs `try_vote` from its unlock input. -/
private theorem exec_tryVote (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    (hc : tr.CallAt y j ℓ)
    (hk : (ℓ.call = .tick ∧ tr.time j = sp.ts (sp.slot (tr.time j)) + sp.Δ) ∨
      (∃ m, ℓ.call = .message m) ∨ ∃ B, ℓ.call = .block B)
    (hj : joined sp (tr.state y j) (tr.time j)) :
    tryVote sp y (callInput sp (tr.state y j) ℓ.frame (tr.time j) ℓ.call)
        ℓ.frame (tr.time j) = (tr.post j, ℓ.emits) := by
  have hexec := h.exec j ℓ hc.2 (hc.1 ▸ hy)
  rw [hc.1] at hexec
  rcases hk with ⟨hcall, ht⟩ | ⟨m, hcall⟩ | ⟨B, hcall⟩
  · rw [hcall] at hexec ⊢
    rw [← hexec]
    change _ = acOnTick sp y (tr.state y j) ℓ.frame (tr.time j)
    have hΔ := sp.toParams.hΔ
    unfold acOnTick
    dsimp only
    rw [ite_eq_right (not_not.2 hj), ite_eq_left ht,
      ite_eq_right (fun h' => by linarith [ht.symm.trans h'.1])]
  · rw [hcall] at hexec ⊢
    exact hexec
  · rw [hcall] at hexec ⊢
    exact hexec

/-- The guard of `try_vote` passes at a vote branch's unlock input. -/
private theorem voteBranchAt_ready_input (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {R : ACState sp.n} (hb : VoteBranchAt tr y j ℓ R) :
    InputReady sp (tr.state y j) ℓ.frame (tr.time j) ℓ.call := by
  obtain ⟨hc, hk, hj, hv, -, -, hR⟩ := voteBranchAt_iff.1 hb
  have htv := exec_tryVote h hy hc hk hj
  by_contra hn
  obtain ⟨hpost, hem⟩ := Prod.mk.inj (htv.symm.trans (tryVote_wait hn))
  rcases hR with ⟨e, he, -⟩ | ⟨-, hpR, hRv⟩
  · rw [hem] at he
    exact absurd he List.not_mem_nil
  · rw [← hpR, hpost, (callInput_keeps _ _ _ _).1] at hRv
    exact hv hRv

/-- A call that reaches `try_vote` and passes its guard, running `try_vote` from `P` (which keeps
the state's restart time and `voted_slot`), takes the vote branch, to the read point of `P`, and
leaves `voted_slot` at the slot of its time. -/
private theorem voteBranchAt_of_tryVote {y : Fin sp.n} {j : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {P : ACState sp.n}
    (hc : tr.CallAt y j ℓ)
    (hk : (ℓ.call = .tick ∧ tr.time j = sp.ts (sp.slot (tr.time j)) + sp.Δ) ∨
      (∃ m, ℓ.call = .message m) ∨ ∃ B, ℓ.call = .block B)
    (hPv : P.votedSlot = (tr.state y j).votedSlot)
    (hPr : P.restartTime = (tr.state y j).restartTime)
    (hready : VoteReady sp (voteUnlock sp P ℓ.frame (tr.time j)) P ℓ.frame (tr.time j))
    (htv : tryVote sp y P ℓ.frame (tr.time j) = (tr.post j, ℓ.emits)) :
    VoteBranchAt tr y j ℓ
        (votePoint sp (voteUnlock sp P ℓ.frame (tr.time j)) P (sp.slot (tr.time j))) ∧
      (tr.post j).votedSlot = sp.slot (tr.time j) := by
  have hj : joined sp (tr.state y j) (tr.time j) := by
    have := hready.joined
    unfold joined at this ⊢
    rwa [← hPr]
  have hb hR := voteBranchAt_iff.2 ⟨hc, hk, hj, hPv ▸ hready.not_voted, hready.time_le,
    hready.head, hR⟩
  cases hm : P.mayVote (sp.slot (tr.time j)) with
  | true =>
    obtain ⟨hpost, hem⟩ := Prod.mk.inj (htv.symm.trans (tryVote_cast hready hm))
    refine ⟨hb (Or.inl ⟨_, by rw [hem]; exact List.mem_singleton_self _,
      ownVote_readPoint _ _ _ _⟩), ?_⟩
    rw [hpost, (optimistic_keeps _ _ _).1, (admitVote_keeps _ _ _).1, votePoint_votedSlot]
  | false =>
    obtain ⟨hpost, hem⟩ := Prod.mk.inj (htv.symm.trans (tryVote_silent hready hm))
    exact ⟨hb (Or.inr ⟨hem, hpost, votePoint_votedSlot _ _ _⟩), by rw [hpost, votePoint_votedSlot]⟩

/-! ## An honest vote branch -/

/-- **The vote branch of an honest call, characterised**: its read point is that of its unlock
input `P` (`votePoint`), with the locks after its unlock; and the call is `try_vote` from `P`. -/
theorem voteBranchAt_input (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {R : ACState sp.n}
    (hb : VoteBranchAt tr y j ℓ R) :
    R = votePoint sp (voteUnlock sp (callInput sp (tr.state y j) ℓ.frame (tr.time j) ℓ.call)
        ℓ.frame (tr.time j)) (callInput sp (tr.state y j) ℓ.frame (tr.time j) ℓ.call)
        (sp.slot (tr.time j)) ∧
      tryVote sp y (callInput sp (tr.state y j) ℓ.frame (tr.time j) ℓ.call)
        ℓ.frame (tr.time j) = (tr.post j, ℓ.emits) := by
  have hready := voteBranchAt_ready_input h hy hb
  obtain ⟨hc, hk, hj, -, -, -, hb⟩ := voteBranchAt_iff.1 hb
  have htv := exec_tryVote h hy hc hk hj
  refine ⟨?_, htv⟩
  cases hm : (callInput sp (tr.state y j) ℓ.frame (tr.time j) ℓ.call).mayVote
      (sp.slot (tr.time j)) with
  | true =>
    obtain ⟨-, hem⟩ := Prod.mk.inj (htv.symm.trans (tryVote_cast hready hm))
    rcases hb with ⟨e, he, rfl⟩ | ⟨hn, -⟩
    · rw [hem, List.mem_singleton] at he
      rw [he, ownVote_readPoint]
    · rw [hn] at hem
      exact absurd hem (by simp)
  | false =>
    obtain ⟨hpost, hem⟩ := Prod.mk.inj (htv.symm.trans (tryVote_silent hready hm))
    rcases hb with ⟨e, he, -⟩ | ⟨-, hpost', -⟩
    · rw [hem] at he
      exact absurd he List.not_mem_nil
    · exact hpost'.symm.trans hpost

/-- **The read point of a vote branch**: `voted_slot` is the slot of the call's time, the node is
joined there, and the call is by the slot's vote deadline `t_s + Δ`. -/
theorem voteBranchAt_spec (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n}
    (hy : y ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {R : ACState sp.n}
    (hb : VoteBranchAt tr y j ℓ R) :
    R.votedSlot = sp.slot (tr.time j) ∧ joined sp R (tr.time j) ∧
      tr.time j ≤ sp.ts (sp.slot (tr.time j)) + sp.Δ := by
  obtain ⟨-, -, hj, -, hlate, -⟩ := voteBranchAt_iff.1 hb
  obtain ⟨rfl, -⟩ := voteBranchAt_input h hy hb
  refine ⟨votePoint_votedSlot _ _ _, ?_, hlate⟩
  unfold joined at hj ⊢
  rwa [votePoint_restartTime, (callInput_keeps _ _ _ _).2.1]

/-- **The state a vote branch leaves**: a node that may not vote in the slot emits nothing and
leaves the read point `R` (no emission, no admission of an own vote); one that may emits its own
vote of the slot, read at `R`, and leaves that vote's receipt. -/
theorem post_of_voteBranchAt (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {R : ACState sp.n} (hb : VoteBranchAt tr y j ℓ R) :
    ((tr.state y j).mayVote (sp.slot (tr.time j)) = false ∧ ℓ.emits = [] ∧ tr.post j = R) ∨
      ((tr.state y j).mayVote (sp.slot (tr.time j)) = true ∧ ∃ e, ℓ.emits = [e] ∧
        e.readPoint = R ∧ e.msg.val = y ∧ e.msg.slot = sp.slot (tr.time j) ∧
        tr.post j = optimisticConfirmation sp (admitVote sp R (tr.time j) e.msg) ℓ.frame
          (tr.time j)) := by
  have hready := voteBranchAt_ready_input h hy hb
  obtain ⟨rfl, htv⟩ := voteBranchAt_input h hy hb
  rw [← (callInput_keeps (tr.state y j) ℓ.frame (tr.time j) ℓ.call).2.2]
  cases hm : (callInput sp (tr.state y j) ℓ.frame (tr.time j) ℓ.call).mayVote
      (sp.slot (tr.time j)) with
  | true =>
    obtain ⟨hpost, hem⟩ := Prod.mk.inj (htv.symm.trans (tryVote_cast hready hm))
    exact Or.inr ⟨rfl, _, hem, ownVote_readPoint _ _ _ _, by simp, by simp, hpost⟩
  | false =>
    obtain ⟨hpost, hem⟩ := Prod.mk.inj (htv.symm.trans (tryVote_silent hready hm))
    exact Or.inl ⟨rfl, hem, hpost⟩

/-- **A cast is a vote branch**, read at the emission's read point. -/
theorem voteBranchAt_of_castAt (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {e : Em sp FGP} (hc : CastAt tr y j ℓ e) : VoteBranchAt tr y j ℓ e.readPoint := by
  have hexec := h.exec j ℓ hc.1.2 (hc.1.1 ▸ hy)
  rw [hc.1.1] at hexec
  have hΦ : FrameOK ℓ.frame := by
    rcases h.frameLaw y hy j ℓ hc.1 with ⟨-, _, -, -, hok⟩ | ⟨_, _, -, -, -, hok⟩ <;>
      exact hok.1.1
  rcases step_voteBranch y hΦ (h.time_nonneg j) ℓ.call hexec with
    ⟨hn, -⟩ | ⟨hk, hready, htv⟩
  · exact absurd (hn ▸ hc.2) List.not_mem_nil
  have hkeep := callInput_keeps (tr.state y j) ℓ.frame (tr.time j) ℓ.call
  have hb := (voteBranchAt_of_tryVote hc.1 hk hkeep.1 hkeep.2.1 hready htv).1
  rcases post_of_voteBranchAt h hy hb with ⟨-, hn, -⟩ | ⟨-, e', he', hR, -⟩
  · exact absurd (hn ▸ hc.2) List.not_mem_nil
  · have he := hc.2
    rw [he', List.mem_singleton] at he
    rw [he, hR]
    exact hb

/-- **A vote branch of a node that may vote in the slot is a cast**, read at the branch's read
point, of the node's own vote of the slot. -/
theorem castAt_of_voteBranchAt (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    {R : ACState sp.n} (hb : VoteBranchAt tr y j ℓ R)
    (hm : (tr.state y j).mayVote (sp.slot (tr.time j)) = true) :
    ∃ e, CastAt tr y j ℓ e ∧ e.readPoint = R ∧ e.msg.val = y ∧
      e.msg.slot = sp.slot (tr.time j) := by
  rcases post_of_voteBranchAt h hy hb with ⟨hm', -⟩ | ⟨-, e, he, hR, hval, hsl, -⟩
  · rw [hm] at hm'
    exact absurd hm' Bool.true_eq_false.mp
  · exact ⟨e, ⟨hb.callAt, by rw [he]; exact List.mem_singleton_self _⟩, hR, hval, hsl⟩

/-! ## Where vote branches come from -/

/-- **A tick at the vote deadline takes the vote branch**: an honest node's tick at `t_s + Δ`,
joined and with `voted_slot ≠ s`, takes the vote branch of slot `s`, whether or not it may vote
in `s`. -/
theorem voteBranchAt_of_tick (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)}
    (hc : tr.CallAt y j ℓ) (hcall : ℓ.call = .tick)
    (ht : tr.time j = sp.ts (sp.slot (tr.time j)) + sp.Δ)
    (hj : joined sp (tr.state y j) (tr.time j))
    (hv : (tr.state y j).votedSlot ≠ sp.slot (tr.time j)) :
    ∃ R, VoteBranchAt tr y j ℓ R := by
  have hk : (ℓ.call = .tick ∧ tr.time j = sp.ts (sp.slot (tr.time j)) + sp.Δ) ∨
      (∃ m, ℓ.call = .message m) ∨ ∃ B, ℓ.call = .block B := Or.inl ⟨hcall, ht⟩
  have htv := exec_tryVote h hy hc hk hj
  have hkeep := callInput_keeps (tr.state y j) ℓ.frame (tr.time j) ℓ.call
  exact ⟨_, (voteBranchAt_of_tryVote hc hk hkeep.1 hkeep.2.1 (voteReady_at_deadline
    (by unfold joined at hj ⊢; rwa [hkeep.2.1]) (by rwa [hkeep.1]) ht) htv).1⟩

/-- **`voted_slot` names a vote branch.** When an honest node's state before cut `i` has
`voted_slot = σ ≥ 0`, the node took the vote branch of slot `σ` at an earlier cut. From starts up
to the vote permission. -/
theorem voteBranchAt_of_votedSlot (h : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {y : Fin sp.n}
    (hy : y ∈ H) (i σ : Nat) (hv : (tr.state y i).votedSlot = σ) :
    ∃ j < i, ∃ ℓ R, VoteBranchAt tr y j ℓ R ∧ sp.slot (tr.time j) = σ := by
  induction i with
  | zero =>
    exfalso
    change (tr.init y).votedSlot = σ at hv
    obtain ⟨m, hm⟩ := voteStart_iff.1 (hini y)
    rw [h.init y hy, hm] at hv
    change (-1 : Int) = σ at hv
    omega
  | succ i ih =>
    by_cases hc : ∃ ℓ, tr.CallAt y i ℓ
    · obtain ⟨ℓ, hc⟩ := hc
      rw [show tr.state y (i + 1) = tr.post i by simp [Trace.state, hc.1, hc.2]] at hv
      have hexec := h.exec i ℓ hc.2 (hc.1 ▸ hy)
      rw [hc.1] at hexec
      have hΦ : FrameOK ℓ.frame := by
        rcases h.frameLaw y hy i ℓ hc with ⟨-, _, -, -, hok⟩ | ⟨_, _, -, -, -, hok⟩ <;>
          exact hok.1.1
      rcases step_voteBranch y hΦ (h.time_nonneg i) ℓ.call hexec with
        ⟨-, hvs | hvs⟩ | ⟨hk, hready, htv⟩
      · obtain ⟨j, hj, h'⟩ := ih (hvs.symm.trans hv)
        exact ⟨j, by omega, h'⟩
      · omega
      · have hkeep := callInput_keeps (tr.state y i) ℓ.frame (tr.time i) ℓ.call
        obtain ⟨hb, hpost⟩ := voteBranchAt_of_tryVote hc hk hkeep.1 hkeep.2.1 hready htv
        exact ⟨i, by omega, ℓ, _, hb, by omega⟩
    · have hst : tr.state y (i + 1) = tr.state y i := by
        rw [Trace.state]
        split_ifs with h'
        · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 h'.2
          exact absurd ⟨ℓ, h'.1, hℓ⟩ hc
        · rfl
      rw [hst] at hv
      obtain ⟨j, hj, h'⟩ := ih hv
      exact ⟨j, by omega, h'⟩

end Consensus.Goldilocks.AC

end
