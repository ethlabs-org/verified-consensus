module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client

/-! # One validator client step of the witnessed timeout

The record tracks distinct signed entries. -/

namespace Consensus.Goldilocks.FG.Record

public section

/-- The height pair names its input, is not locked elsewhere, and does not repeat an entry. -/
theorem witnessedHeightPair_some {Λ : Record} {h T j R : Nat} {τ : Bool}
    (hp : Λ.witnessedHeightPair h T = some (j, R, τ)) :
    j = h ∧ R = T ∧ (Λ.lock h = none ∨ Λ.lock h = some T) ∧
    Λ.target h ≠ some T ∧ T ∉ Λ.timeout h ∧ (τ = false ↔ Λ.target h = none) := by
  unfold witnessedHeightPair at hp
  split_ifs at hp <;> cases hp <;> simp_all <;> tauto

/-- A height pair is signed only while no timeout is recorded at its height, and a timeout only
while no finality pair at its height is recorded. -/
theorem witnessedHeightPair_some_timeout {Λ : Record} {h T j R : Nat} {τ : Bool}
    (hp : Λ.witnessedHeightPair h T = some (j, R, τ)) :
    Λ.timeout h = ∅ ∧ (τ = true → Λ.lock h = none) := by
  unfold witnessedHeightPair at hp
  split_ifs at hp <;> cases hp <;> simp_all

/-- A refusal is a conflicting lock, the entry already targeted, a timeout already recorded at the
height, or a timeout that a recorded target calls for but a recorded finality pair forbids. -/
theorem witnessedCreateAtt_eq_none {n : Nat} {Λ : Record} {v : Fin n} {σ : ChainState n} :
    Λ.witnessedCreateAtt v σ = none ↔ (Λ.lock σ.h ≠ none ∧ Λ.lock σ.h ≠ some σ.Th) ∨
      Λ.target σ.h = some σ.Th ∨ Λ.timeout σ.h ≠ ∅ ∨
      (Λ.target σ.h ≠ none ∧ Λ.lock σ.h ≠ none) := by
  unfold witnessedCreateAtt witnessedHeightPair
  split_ifs <;> simp_all <;> tauto

/-- A successful signing names the input's entry and updates the record exactly once. -/
theorem witnessedCreateAtt_some {n : Nat} {Λ Λ' : Record} {v : Fin n} {σ : ChainState n} {a : Att n}
    (ha : Λ.witnessedCreateAtt v σ = some (a, Λ')) :
    a.val = v ∧ Λ' = Λ.recordAtt a ∧ a.h = σ.h ∧ a.T = σ.Th ∧
    a.fin = Λ.finalityPair σ ∧ (Λ.lock a.h = none ∨ Λ.lock a.h = some a.T) ∧
    Λ.target a.h ≠ some a.T ∧ a.T ∉ Λ.timeout a.h ∧
    (a.timeout = false ↔ Λ.target a.h = none) := by
  unfold witnessedCreateAtt at ha
  rcases hp : Λ.witnessedHeightPair σ.h σ.Th with _ | ⟨j, R, τ⟩ <;> rw [hp] at ha
  · cases ha
  cases ha
  obtain ⟨rfl, rfl, hl, ht, hm, hf⟩ := witnessedHeightPair_some hp
  exact ⟨rfl, rfl, rfl, rfl, rfl, hl, ht, hm, hf⟩

/-- A successful signing happens only while no timeout is recorded at its height, and a timeout
only while no finality pair at its height is recorded. -/
theorem witnessedCreateAtt_some_timeout {n : Nat} {Λ Λ' : Record} {v : Fin n} {σ : ChainState n}
    {a : Att n} (ha : Λ.witnessedCreateAtt v σ = some (a, Λ')) :
    Λ.timeout a.h = ∅ ∧ (a.timeout = true → Λ.lock a.h = none) := by
  unfold witnessedCreateAtt at ha
  rcases hp : Λ.witnessedHeightPair σ.h σ.Th with _ | ⟨j, R, τ⟩ <;> rw [hp] at ha
  · cases ha
  cases ha
  obtain ⟨rfl, -⟩ := witnessedHeightPair_some hp
  exact witnessedHeightPair_some_timeout hp

end

end Consensus.Goldilocks.FG.Record
