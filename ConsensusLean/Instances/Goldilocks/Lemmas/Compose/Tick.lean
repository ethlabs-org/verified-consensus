module
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Model
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts

public section

/-! # Observable cuts of the node tick pipeline

The tick starts with the AC tick, proposes before updating FG, and obtains every block's
attestations from its initial pool. The step decomposition is private to these proofs. -/

namespace Consensus.Goldilocks.Compose

open Node

variable {P : Params} {A : NodeAC P} (proposer : Nat → Fin P.n)
  (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n)

/-- The tick's cuts are the AC tick, the proposal, then the FG update when due. -/
theorem onTick_cuts (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool) :
    (onTick proposer dg self st t x fgDue).2 =
      (tickStep proposer dg self st t x .acTick).2 ++
        (tickStep proposer dg self
          (tickStep proposer dg self st t x .acTick).1 t x .proposal).2 ++
          (if fgDue then (tickStep proposer dg self (tickStep proposer dg self
            (tickStep proposer dg self st t x .acTick).1
            t x .proposal).1 t x .fgUpdate).2 else []) := by
  cases fgDue <;> simp [onTick, runSteps, tickSteps]

private theorem onTick_eq (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool) :
    (onTick proposer dg self st t x fgDue).2 =
      (acCall self st t .tick).2 ::
        ((tickStep proposer dg self (acCall self st t .tick).1 t x .proposal).2 ++
          if fgDue then (tickStep proposer dg self
            (tickStep proposer dg self (acCall self st t .tick).1 t x .proposal).1
              t x .fgUpdate).2 else []) := by
  rw [onTick_cuts]
  rfl

/-- The first cut is the actual AC tick label, including its frame and emissions. -/
theorem onTick_getElem_zero (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool) :
    (onTick proposer dg self st t x fgDue).2[0]? = some (acCall self st t .tick).2 := by
  rw [onTick_eq]; rfl

/-- A proposer calls the AC proposal immediately after the AC tick. -/
theorem onTick_getElem_one_of_proposes (st : NodeState A) (t : Time) (x : Nat)
    (fgDue : Bool) (h : Proposes proposer self t) :
    (onTick proposer dg self st t x fgDue).2[1]? =
      some (Node.acProposal (acCall self st t .tick).1 t).2.1 := by
  rw [onTick_eq]
  simp only [tickStep, h, ↓reduceIte]
  split <;> rfl

/-- A node with no proposal duty leaves the state unchanged and emits no proposal cuts. -/
theorem tickStep_proposal_of_not_proposes (st : NodeState A) (t : Time) (x : Nat)
    (h : ¬ Proposes proposer self t) :
    tickStep proposer dg self st t x .proposal = (st, []) := by
  simp [tickStep, h]

/-- The update's attestation cut records exactly the AC source and FG signing result. -/
theorem fgUpdate_attest_mem_iff (st : NodeState A) (t : Time) (x : Nat)
    (C : A.Blk) (s : Option (FG.Att P.n)) :
    Cut.fg (.attest C s) ∈ (tickStep proposer dg self st t x .fgUpdate).2 ↔
      (acToFG st t).2.2 = some C ∧
        s = ((acToFG st t).1.fg.attest (acToFG st t).1.record self C).map Prod.fst := by
  simp only [tickStep]
  split
  · rename_i h
    simp [acToFG] at h ⊢
    rw [h]; simp
  · rename_i C' h
    simp only [attest]
    split <;> simp_all [acToFG] <;>
      constructor <;> rintro ⟨rfl, hs⟩ <;> simp_all

/-- FG updating signs but does not change the FG store. -/
theorem fgUpdate_fg (st : NodeState A) (t : Time) (x : Nat) :
    (tickStep proposer dg self st t x .fgUpdate).1.fg = st.fg := by
  simp only [tickStep]
  split
  · rfl
  · simp only [attest]; split <;> rfl

/-- The FG update cannot process a block. -/
theorem fgUpdate_no_block (st : NodeState A) (t : Time) (x : Nat) (B : A.Blk) (acc : Bool) :
    Cut.fg (.block B acc) ∉ (tickStep proposer dg self st t x .fgUpdate).2 := by
  simp only [tickStep]
  split
  · simp [acToFG]
  · simp only [attest]; split <;> simp [acToFG]

/-- Every block cut of a tick belongs to its proposal duty, after the AC tick. -/
theorem onTick_block_mem (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool)
    (B : A.Blk) (acc : Bool) :
    Cut.fg (.block B acc) ∈ (onTick proposer dg self st t x fgDue).2 ↔
      Cut.fg (.block B acc) ∈
        (tickStep proposer dg self (acCall self st t .tick).1 t x .proposal).2 := by
  rw [onTick_eq]
  cases fgDue <;> simp [acCall, fgUpdate_no_block]

/-- The tick group's first cut is its AC tick, at the group's time. -/
theorem tick_first_cut {tr : RunTrace A} {j : Nat} {t : Time} {x : Nat} {fgDue : Bool}
    (hg : tr.GroupAt proposer dg self j t (.tick x fgDue)) :
    ∃ ℓ, ℓ.call = .tick ∧ tr.CallAt self j (.ac ℓ) ∧ tr.time j = t := by
  have hz := onTick_getElem_zero proposer dg self (tr.state self j) t x fgDue
  have hl := List.getElem?_eq_some_iff.mp hz
  obtain ⟨hn, ht, -, -, hc⟩ := hg.2.1 0 hl.1
  have hc' : tr.label j = some (acCall self (tr.state self j) t .tick).2 := by
    simpa only [Nat.add_zero] using hc.trans (congrArg some hl.2)
  exact ⟨_, rfl, ⟨by simpa only [Nat.add_zero] using hn, hc'⟩,
    by simpa only [Nat.add_zero] using ht⟩

section

variable {P : Params} {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {proposer : Nat → Fin P.n}

/-- In the cuts of an event, an `ac_proposal` cut is a tick's. -/
theorem exec_ac_proposal (y : Fin P.n) (st : NodeState A) (t : Time) (e : Event A)
    {ℓ : ACLabel A} (hm : Cut.ac ℓ ∈ (exec proposer dg y st t e).2) (hc : ℓ.call = .proposal) :
    ∃ x fgDue, e = .tick x fgDue := by
  simpa only [hc] using event_of_mem_exec proposer dg y st t e hm

/-- The AC cuts of a tick by position: its `ac_proposal` cut is its second cut, and its first
two cuts are not `ac_on_block` cuts. -/
theorem onTick_ac_index (y : Fin P.n) (st : NodeState A) (t : Time) (x : Nat)
    (fgDue : Bool) {k : Nat}
    {ℓ : ACLabel A} (hk : (onTick proposer dg y st t x fgDue).2[k]? = some (Cut.ac ℓ)) :
    (ℓ.call = .proposal → k = 1) ∧ (k ≤ 1 → ∀ B, ℓ.call ≠ .block B) := by
  obtain ⟨ℓt, pc, uc, hlt, hcs, hpc, hup⟩ := @tick_order P A proposer dg y st t x fgDue
  have huc : ∀ ℓ', Cut.ac ℓ' ∈ uc → ℓ'.call = .toFG := by
    cases fgDue <;> simp only [Bool.false_eq_true, ↓reduceIte] at hup
    · simp [hup]
    · obtain ⟨ℓu, hlu, rfl | ⟨C, rfl⟩ | ⟨C, a, rfl⟩⟩ := hup <;> simp [hlu]
  rw [hcs] at hk
  rcases k with _ | k
  · obtain rfl : ℓt = ℓ := by simpa using hk
    simp [hlt]
  rw [List.getElem?_cons_succ] at hk
  rcases hpc with ⟨-, rfl⟩ | ⟨-, ℓp, hlp, hpc⟩
  · simp [huc ℓ (List.mem_of_getElem? hk)]
  obtain ⟨Lb, rfl, hLb⟩ : ∃ Lb, pc = Cut.ac ℓp :: Lb ∧
      ∀ ℓ', Cut.ac ℓ' ∈ Lb → ∃ B, ℓ'.call = .block B := by
    rcases hpc with rfl | ⟨B, -, -, rfl | ⟨ℓb, hlb, rfl⟩⟩ <;> exact ⟨_, rfl, by simp_all⟩
  rcases k with _ | k
  · obtain rfl : ℓp = ℓ := by simpa using hk
    simp [hlp]
  rw [List.cons_append, List.getElem?_cons_succ] at hk
  rcases List.mem_append.1 (List.mem_of_getElem? hk) with hm | hm
  · obtain ⟨B, hB⟩ := hLb ℓ hm
    simp [hB]
  · simp [huc ℓ hm]

end

end Consensus.Goldilocks.Compose

end
