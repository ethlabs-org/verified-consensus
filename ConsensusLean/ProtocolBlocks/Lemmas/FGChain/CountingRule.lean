module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client

public section

/-! # Goldilocks FG: counting rules

A counting rule is the attestation validity and processing that a chain step uses, with the
progress-counting predicate and the slashing relation that go with it. Two rules are in use:
today's targeted rule (`targeted`: a vote counts at a height only when it names the entry;
`validAtt`, `processAtt`, `slashable`), which the dynasty instances keep, and the witnessed
timeout (`witnessed`: a timeout at the height counts whatever block it names;
`witnessedValidAtt`, `witnessedProcessAtt`, `witnessedSlashable`), which the stock instance uses.

Both rules write only the finality, progress and target bits, keep `Q_target ⊆ Q_prog`, set a
target bit only for a vote on the entry, and set a progress bit only for an attestation that
`Counts` at the height and entry; a finality pair `(j, F)` meeting an attestation that counts at
`(j, E)` with `E ≠ F` is slashable. The execution framework (`FGExecution`) reads only these laws.
-/

namespace Consensus.Goldilocks.FG

/-- An attestation counting rule with the laws the counting framework reads. -/
structure CountingRule (n : Nat) where
  /-- `valid_attestation`. -/
  valid : ChainState n → Att n → Prop
  /-- `process_attestation`. -/
  process : ChainState n → Att n → ChainState n
  /-- The attestations whose progress bit counting sets at height `j` with entry `E`. -/
  Counts : Nat → Nat → Att n → Prop
  /-- The slashing relation of the rule. -/
  slash : Att n → Att n → Prop
  process_eq : ∀ σ a, ∃ fin prog target,
    process σ a = { σ with fin := fin, prog := prog, target := target }
  target_subset : ∀ σ a, σ.target ⊆ σ.prog → (process σ a).target ⊆ (process σ a).prog
  prog_mem : ∀ σ a v, v ∈ (process σ a).prog → v ∈ σ.prog ∨ (a.val = v ∧ Counts σ.h σ.Th a)
  target_mem : ∀ σ a v, v ∈ (process σ a).target →
    v ∈ σ.target ∨ (a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false)
  fin_mem : ∀ σ a v j, v ∈ (process σ a).fin j →
    v ∈ σ.fin j ∨ (a.val = v ∧ ∃ p ∈ σ.pending, a.fin = some p ∧ p.1 = j)
  slash_of_counts : ∀ (a b : Att n) (j F E : Nat), a.val = b.val → a.fin = some (j, F) →
    Counts j E b → F ≠ E → slash a b
  slash_of_e2 : ∀ a b : Att n, a.val = b.val → e2 a b → slash a b
  counts_height : ∀ j E (a : Att n), Counts j E a → a.h = j
  prog_le : ∀ σ a, σ.prog ⊆ (process σ a).prog ∧
    (Counts σ.h σ.Th a → a.val ∈ (process σ a).prog)

namespace CountingRule

variable {n : Nat} (R : CountingRule n)

/-- Counting a list changes only the finality, progress and target bits. -/
theorem foldl_eq (σ : ChainState n) (atts : List (Att n)) :
    ∃ fin prog target, atts.foldl R.process σ =
      { σ with fin := fin, prog := prog, target := target } := by
  induction atts generalizing σ with
  | nil => exact ⟨_, _, _, rfl⟩
  | cons a as ih =>
    obtain ⟨f, p, t, he⟩ := R.process_eq σ a
    obtain ⟨f', p', t', he'⟩ := ih (R.process σ a)
    rw [List.foldl_cons, he', he]
    exact ⟨f', p', t', rfl⟩

/-- Counting a list keeps `Q_target ⊆ Q_prog`. -/
theorem foldl_target_subset (σ : ChainState n) (atts : List (Att n)) (h : σ.target ⊆ σ.prog) :
    (atts.foldl R.process σ).target ⊆ (atts.foldl R.process σ).prog := by
  induction atts generalizing σ with
  | nil => exact h
  | cons a as ih => exact ih _ (R.target_subset σ a h)

/-- Counting keeps the height, the entry and the pending pairs. -/
theorem process_fields (σ : ChainState n) (a : Att n) :
    (R.process σ a).h = σ.h ∧ (R.process σ a).Th = σ.Th ∧
      (R.process σ a).pending = σ.pending := by
  obtain ⟨f, p, t, he⟩ := R.process_eq σ a
  simp [he]

/-- A progress bit after counting is old or set by an attestation that counts. -/
theorem mem_foldl_prog {σ : ChainState n} {atts : List (Att n)} {v : Fin n}
    (h : v ∈ (atts.foldl R.process σ).prog) :
    v ∈ σ.prog ∨ ∃ a ∈ atts, a.val = v ∧ R.Counts σ.h σ.Th a := by
  induction atts generalizing σ with
  | nil => exact Or.inl h
  | cons a as ih =>
    obtain ⟨hh, hT, -⟩ := R.process_fields σ a
    rcases ih h with h | ⟨b, hb, hb'⟩
    · exact (R.prog_mem σ a v h).imp_right fun h => ⟨a, List.mem_cons_self, h⟩
    · rw [hh, hT] at hb'
      exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

/-- A target bit after counting is old or set by a vote on the entry. -/
theorem mem_foldl_target {σ : ChainState n} {atts : List (Att n)} {v : Fin n}
    (h : v ∈ (atts.foldl R.process σ).target) :
    v ∈ σ.target ∨ ∃ a ∈ atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false := by
  induction atts generalizing σ with
  | nil => exact Or.inl h
  | cons a as ih =>
    obtain ⟨hh, hT, -⟩ := R.process_fields σ a
    rcases ih h with h | ⟨b, hb, hb'⟩
    · exact (R.target_mem σ a v h).imp_right fun h => ⟨a, List.mem_cons_self, h⟩
    · rw [hh, hT] at hb'
      exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

/-- A finality bit after counting is old or set by an attestation whose finality pair is
pending at that height. -/
theorem mem_foldl_fin {σ : ChainState n} {atts : List (Att n)} {v : Fin n} {j : Nat}
    (h : v ∈ (atts.foldl R.process σ).fin j) :
    v ∈ σ.fin j ∨ ∃ a ∈ atts, a.val = v ∧ ∃ p ∈ σ.pending, a.fin = some p ∧ p.1 = j := by
  induction atts generalizing σ with
  | nil => exact Or.inl h
  | cons a as ih =>
    obtain ⟨-, -, hp⟩ := R.process_fields σ a
    rcases ih h with h | ⟨b, hb, hb'⟩
    · exact (R.fin_mem σ a v j h).imp_right fun h => ⟨a, List.mem_cons_self, h⟩
    · rw [hp] at hb'
      exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

/-- Counting keeps the progress bits and sets those of the attestations that count. -/
theorem mem_foldl_prog_of {σ : ChainState n} {atts : List (Att n)} {v : Fin n}
    (h : v ∈ σ.prog ∨ ∃ a ∈ atts, a.val = v ∧ R.Counts σ.h σ.Th a) :
    v ∈ (atts.foldl R.process σ).prog := by
  induction atts generalizing σ with
  | nil => exact h.resolve_right (by simp)
  | cons a as ih =>
    obtain ⟨hh, hT, -⟩ := R.process_fields σ a
    rw [List.foldl_cons]
    refine ih ?_
    rw [hh, hT]
    rcases h with h | ⟨b, hb, hbv, hc⟩
    · exact Or.inl ((R.prog_le σ a).1 h)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact Or.inl (hbv ▸ (R.prog_le σ b).2 hc)
      · exact Or.inr ⟨b, hb, hbv, hc⟩

/-- A progress or target bit after counting is old or set by an attestation at the height. -/
theorem foldl_bits (σ : ChainState n) (atts : List (Att n)) :
    (atts.foldl R.process σ).h = σ.h ∧
      ∀ v ∈ (atts.foldl R.process σ).prog ∪ (atts.foldl R.process σ).target,
        v ∈ σ.prog ∪ σ.target ∨ ∃ a ∈ atts, a.val = v ∧ a.h = σ.h := by
  obtain ⟨f, p, t, he⟩ := R.foldl_eq σ atts
  refine ⟨by rw [he], fun v hv => ?_⟩
  rcases Finset.mem_union.1 hv with hv | hv
  · rcases R.mem_foldl_prog hv with hv | ⟨a, ha, hav, hc⟩
    · exact Or.inl (Finset.mem_union_left _ hv)
    · exact Or.inr ⟨a, ha, hav, R.counts_height _ _ _ hc⟩
  · rcases R.mem_foldl_target hv with hv | ⟨a, ha, hav, hah, -⟩
    · exact Or.inl (Finset.mem_union_right _ hv)
    · exact Or.inr ⟨a, ha, hav, hah⟩

end CountingRule

section Instances

variable {n : Nat}

/-- Today's targeted counting rule: a vote counts at a height only when it names the entry. -/
def CountingRule.targeted (n : Nat) : CountingRule n where
  valid := ChainState.validAtt
  process := ChainState.processAtt
  Counts j E a := a.h = j ∧ a.T = E
  slash := slashable
  process_eq σ a := by
    unfold ChainState.processAtt
    dsimp only
    repeat' split
    all_goals exact ⟨_, _, _, rfl⟩
  target_subset σ a h := by
    simpa using ChainState.foldl_processAtt_target_subset σ [a] h
  prog_mem σ a v h := by
    unfold ChainState.processAtt at h
    dsimp only at h
    split at h
    · rename_i hc
      have hp : v ∈ insert a.val σ.prog := by
        revert h; split <;> (try split) <;> intro h <;> simpa using h
      rcases Finset.mem_insert.1 hp with hp | hp
      · exact Or.inr ⟨hp.symm, hc⟩
      · exact Or.inl hp
    · left
      revert h; split <;> (try split) <;> intro h <;> simpa using h
  target_mem σ a v h := by
    unfold ChainState.processAtt at h
    dsimp only at h
    split at h
    · rename_i hc
      by_cases htm : a.timeout = true
      · left
        revert h; simp only [htm, ↓reduceIte]; split <;> (try split) <;> intro h <;> simpa using h
      · have htm' : a.timeout = false := by simpa using htm
        have hp : v ∈ insert a.val σ.target := by
          revert h; simp only [htm', Bool.false_eq_true, ↓reduceIte]
          split <;> (try split) <;> intro h <;> simpa using h
        rcases Finset.mem_insert.1 hp with hp | hp
        · exact Or.inr ⟨hp.symm, hc.1, hc.2, htm'⟩
        · exact Or.inl hp
    · left
      revert h; split <;> (try split) <;> intro h <;> simpa using h
  fin_mem σ a v j h := by
    unfold ChainState.processAtt at h
    dsimp only at h
    repeat' split at h
    all_goals simp_all [Function.update_apply]
    all_goals split_ifs at h <;> aesop
  slash_of_counts a b j F E hv hf hc hne :=
    ⟨hv, Or.inl ⟨(j, F), by simp [hf], hc.1, fun h => hne (by simpa [hc.2] using h.symm)⟩⟩
  slash_of_e2 _ _ hv h := ⟨hv, Or.inr (Or.inr h)⟩
  counts_height _ _ _ h := h.1
  prog_le σ a := by
    unfold ChainState.processAtt
    rcases hf : a.fin with _ | q <;> dsimp only <;> split_ifs <;> simp_all

/-- The witnessed timeout's counting rule: a timeout at the height counts whatever block it
names. -/
def CountingRule.witnessed (n : Nat) : CountingRule n where
  valid := ChainState.witnessedValidAtt
  process := ChainState.witnessedProcessAtt
  Counts j E a := a.h = j ∧ (a.timeout = true ∨ a.T = E)
  slash := witnessedSlashable
  process_eq σ a := by
    unfold ChainState.witnessedProcessAtt
    dsimp only
    repeat' split
    all_goals exact ⟨_, _, _, rfl⟩
  target_subset σ a h := by
    simpa using ChainState.foldl_witnessedProcessAtt_target_subset σ [a] h
  prog_mem σ a v h := by
    unfold ChainState.witnessedProcessAtt at h
    dsimp only at h
    split at h
    · rename_i hc
      have hp : v ∈ insert a.val σ.prog := by
        revert h; split <;> (try split) <;> intro h <;> simpa using h
      rcases Finset.mem_insert.1 hp with hp | hp
      · exact Or.inr ⟨hp.symm, hc⟩
      · exact Or.inl hp
    · left
      revert h; split <;> (try split) <;> intro h <;> simpa using h
  target_mem σ a v h := by
    unfold ChainState.witnessedProcessAtt at h
    dsimp only at h
    split at h
    · rename_i hc
      by_cases htm : a.timeout = true
      · left
        revert h; simp only [htm, ↓reduceIte]; split <;> (try split) <;> intro h <;> simpa using h
      · have htm' : a.timeout = false := by simpa using htm
        have hp : v ∈ insert a.val σ.target := by
          revert h; simp only [htm', Bool.false_eq_true, ↓reduceIte]
          split <;> (try split) <;> intro h <;> simpa using h
        rcases Finset.mem_insert.1 hp with hp | hp
        · refine Or.inr ⟨hp.symm, hc.1, ?_, htm'⟩
          rcases hc.2 with h' | h'
          · rw [htm'] at h'; cases h'
          · exact h'
        · exact Or.inl hp
    · left
      revert h; split <;> (try split) <;> intro h <;> simpa using h
  fin_mem σ a v j h := by
    unfold ChainState.witnessedProcessAtt at h
    dsimp only at h
    repeat' split at h
    all_goals simp_all [Function.update_apply]
    all_goals split_ifs at h <;> aesop
  slash_of_counts a b j F E hv hf hc hne := by
    refine ⟨hv, ?_⟩
    rcases hc.2 with ht | hT
    · exact Or.inr (Or.inr (Or.inl ⟨(j, F), by simp [hf], hc.1, ht⟩))
    · exact Or.inl ⟨(j, F), by simp [hf], hc.1, fun h => hne (by simpa [hT] using h.symm)⟩
  slash_of_e2 _ _ hv h := ⟨hv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  counts_height _ _ _ h := h.1
  prog_le σ a := by
    unfold ChainState.witnessedProcessAtt
    rcases hf : a.fin with _ | q <;> dsimp only <;> split_ifs <;>
      simp_all [ChainState.CountsAt]

@[simp] theorem CountingRule.targeted_valid (n : Nat) :
    (CountingRule.targeted n).valid = ChainState.validAtt := by rfl
@[simp] theorem CountingRule.targeted_process (n : Nat) :
    (CountingRule.targeted n).process = ChainState.processAtt := by rfl
theorem CountingRule.targeted_counts (n : Nat) (j E : Nat) (a : Att n) :
    (CountingRule.targeted n).Counts j E a ↔ a.h = j ∧ a.T = E := Iff.rfl
@[simp] theorem CountingRule.targeted_slash (n : Nat) :
    (CountingRule.targeted n).slash = slashable := by rfl
@[simp] theorem CountingRule.witnessed_valid (n : Nat) :
    (CountingRule.witnessed n).valid = ChainState.witnessedValidAtt := by rfl
@[simp] theorem CountingRule.witnessed_process (n : Nat) :
    (CountingRule.witnessed n).process = ChainState.witnessedProcessAtt := by rfl
theorem CountingRule.witnessed_counts (n : Nat) (j E : Nat) (a : Att n) :
    (CountingRule.witnessed n).Counts j E a ↔ a.h = j ∧ (a.timeout = true ∨ a.T = E) := Iff.rfl
@[simp] theorem CountingRule.witnessed_slash (n : Nat) :
    (CountingRule.witnessed n).slash = witnessedSlashable := by rfl

end Instances

end Consensus.Goldilocks.FG

end
