module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Restart
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Premises
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.RestartStamp
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote

public section

/-! # Goldilocks AC: the fields each handler keeps

The AC handlers below write only some fields of the state. `admitVote` and `blockReceipt` (a
stamp only) keep `voted_slot`, `restart_time`, the locks and `latest_confirmed`;
`optimisticConfirmation`, `updateConfirmation`, `acProposal` and `acToFG` keep `voted_slot` and
`restart_time`. Every handler keeps `mayVote` (`step_mayVote`), and every emission is of a slot
whose `mayVote` holds in the call's input state (`tryVote_emits_mayVote`, `emits_mayVote`: the
emission gate). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}

theorem admitVote_keeps (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    (admitVote sp A t v).votedSlot = A.votedSlot ∧
      (admitVote sp A t v).restartTime = A.restartTime := by
  rw [admitVote_state]
  exact ⟨rfl, rfl⟩

theorem admitVote_keeps_locks (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    (admitVote sp A t v).locks = A.locks ∧
      (admitVote sp A t v).latestConfirmed = A.latestConfirmed := by
  rw [admitVote_state]
  exact ⟨rfl, rfl⟩

theorem optimistic_keeps (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (optimisticConfirmation sp A Φ t).votedSlot = A.votedSlot ∧
      (optimisticConfirmation sp A Φ t).restartTime = A.restartTime := by
  rw [optimisticConfirmation_state]
  exact ⟨rfl, rfl⟩

theorem blockReceipt_keeps (A : ACState sp.n) (t : Time) (B : Blk sp.n FGP) :
    (blockReceipt sp A t B).votedSlot = A.votedSlot ∧
      (blockReceipt sp A t B).restartTime = A.restartTime :=
  ⟨rfl, rfl⟩

theorem blockReceipt_keeps_locks (A : ACState sp.n) (t : Time) (B : Blk sp.n FGP) :
    (blockReceipt sp A t B).locks = A.locks ∧
      (blockReceipt sp A t B).latestConfirmed = A.latestConfirmed :=
  ⟨rfl, rfl⟩

theorem acToFG_keeps (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (acToFG sp A Φ t).1.votedSlot = A.votedSlot ∧
      (acToFG sp A Φ t).1.restartTime = A.restartTime := by
  rw [acToFG_state]
  exact ⟨rfl, rfl⟩

/-- Receipt admission never changes the execution-installed permission. -/
theorem admitVote_mayVote (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    (admitVote sp A t v).mayVote = A.mayVote := by
  rw [admitVote_state]

/-- `optimistic_confirmation` keeps the permission `mayVote`. -/
theorem optimisticConfirmation_mayVote (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (optimisticConfirmation sp A Φ t).mayVote = A.mayVote := by
  rw [optimisticConfirmation_state]

/-- Block receipt, which only stamps the block, keeps the permission `mayVote`. -/
theorem blockReceipt_mayVote (A : ACState sp.n) (t : Time) (B : Blk sp.n FGP) :
    (blockReceipt sp A t B).mayVote = A.mayVote :=
  rfl

/-- Every AC call preserves the permission installed before execution. -/
theorem step_mayVote (self : Fin sp.n)
    (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (c : (goldilocksAC sp FGP).Call) :
    ((goldilocksAC sp FGP).step self A Φ t c).1.mayVote = A.mayVote := by
  cases c with
  | tick =>
    change (acOnTick sp self A Φ t).1.mayVote = _
    rw [acOnTick_state]
  | proposal => exact acProposal_mayVote sp A Φ t
  | toFG => exact congrArg ACState.mayVote (acToFG_state A Φ t)
  | message v =>
    change (tryVote sp self _ Φ t).1.mayVote = _
    rw [tryVote_state, optimisticConfirmation_mayVote, admitVote_mayVote]
  | block B =>
    change (tryVote sp self _ Φ t).1.mayVote = _
    rw [tryVote_state, optimisticConfirmation_mayVote, blockReceipt_mayVote]
  | restart => exact (acRestart_keeps self A Φ t).2.2

/-- A trace preserves each honest node's supplied initial permission at every cut. -/
theorem trace_mayVote {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {ini : Fin sp.n → ACState sp.n}
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {y : Fin sp.n} (hy : y ∈ H)
    (i : Nat) : (tr.state y i).mayVote = (ini y).mayVote := by
  induction i with
  | zero => change (tr.init y).mayVote = _; rw [hr.init y hy]
  | succ i ih =>
    rw [Trace.state]
    split_ifs with hn
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp hn.2
      have he := hr.exec i ℓ hℓ (hn.1 ▸ hy)
      rw [hn.1] at he
      have hp := step_mayVote y (tr.state y i) ℓ.frame (tr.time i) ℓ.call
      rw [he] at hp
      exact hp.trans ih
    · exact ih

/-- **The read-time gate**: on a trace from the canonical committee start, an honest node may
vote in slot `s` at a cut iff it is a member of the slot-`s` committee. -/
theorem trace_mayVote_iff {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {K : CommitteeDict sp.n}
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr (committeeStart sp.genesisRoot K))
    {y : Fin sp.n} (hy : y ∈ H) (i s : Nat) :
    (tr.state y i).mayVote s = true ↔ y ∈ K.committee s := by
  rw [trace_mayVote hr hy i, committeeStart_mayVote]

/-- Stock traces retain the always-permitted initial binding: the gate at the full committee,
whose canonical start is the stock one (`committeeStart_full`). -/
theorem trace_mayVote_stock {H : Set (Fin sp.n)}
    {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr) {y : Fin sp.n} (hy : y ∈ H)
    (i s : Nat) : (tr.state y i).mayVote s = true :=
  (trace_mayVote_iff (K := CommitteeDict.full sp.n) (by rw [committeeStart_full]; exact hr) hy
    i s).2 (Set.mem_univ y)

/-! ## The emission gate -/

/-- **The emission gate.** `try_vote` emits only a vote of a slot its state may vote in. -/
private theorem tryVote_emits_mayVote (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : ∀ e ∈ (tryVote sp self A Φ t).2, A.mayVote e.msg.slot = true := by
  refine tryVote_ind (P := fun r => ∀ e ∈ r.2, A.mayVote e.msg.slot = true)
    (by simp) (by simp) fun L _ _ hm e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simpa using hm

/-- **Every AC call is gated.** Every emission of an AC call passes the call's input gate: a
vote of slot `s` only when `mayVote s`. -/
theorem emits_mayVote (self : Fin sp.n) (A : ACState sp.n)
    (Φ : Frm sp.n FGP) (t : Time) (c : (goldilocksAC sp FGP).Call) :
    ∀ e ∈ ((goldilocksAC sp FGP).step self A Φ t c).2, A.mayVote e.msg.slot = true := by
  cases c with
  | tick =>
    change ∀ e ∈ (acOnTick sp self A Φ t).2, _
    rw [acOnTick_emissions_eq]
    split_ifs
    · exact tryVote_emits_mayVote self A Φ t
    · simp
  | message v =>
    have h := tryVote_emits_mayVote self (optimisticConfirmation sp (admitVote sp A t v) Φ t) Φ t
    rwa [optimisticConfirmation_mayVote, admitVote_mayVote] at h
  | block B =>
    have h := tryVote_emits_mayVote self (optimisticConfirmation sp (blockReceipt sp A t B) Φ t) Φ t
    rwa [optimisticConfirmation_mayVote, blockReceipt_mayVote] at h
  | restart =>
    change ∀ e ∈ (acRestart sp self A Φ t).2, _
    rw [acRestart_emissions_eq]
    simp
  | _ => simp [ACInterface.step]

end Consensus.Goldilocks.AC

end
