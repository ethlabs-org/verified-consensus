module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation

public section

/-! # The locks that a confirmation update writes -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

variable (sp) in
/-- The new locks of the update of slot `s` with result `C`, as triples (block, fast bit, expiry):
the fast lock on the deepest block of the result's path that passes the fast test and conflicts
with no live lock, and the slow lock on the deepest such block that the saved results of the
previous `k − 1` slots extend. -/
def newLocks (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) (s : Nat) (C : Blk sp.n FGP) :
    Set (Nat × Bool × Nat) :=
  {p | (∃ B, deepest Φ {B | (B ∈ confirmationPath sp Φ C ∧ ¬ conflictsWithLock sp A.locks Φ t B) ∧
        FastTest sp A Φ s B} = some B ∧ p = (B.root, true, fastExpiry sp A.locks Φ t s)) ∨
    (∃ B, deepest Φ {B | (B ∈ confirmationPath sp Φ C ∧ ¬ conflictsWithLock sp A.locks Φ t B) ∧
        ∀ j : Int, (s : Int) - sp.k < j → j < s → ∃ S ∈ Φ.tree,
          Function.update A.saved s (some C.root) j = some S.root ∧ Φ.Anc B S} = some B ∧
      p = (B.root, false, s + sp.k))}

theorem mem_newLocks {A : ACState sp.n} {Φ : Frm sp.n FGP} {t : Time} {s : Nat}
    {C : Blk sp.n FGP} {p : Nat × Bool × Nat} : p ∈ newLocks sp A Φ t s C ↔
      (∃ B, deepest Φ {B | (B ∈ confirmationPath sp Φ C ∧ ¬ conflictsWithLock sp A.locks Φ t B) ∧
          FastTest sp A Φ s B} = some B ∧ p = (B.root, true, fastExpiry sp A.locks Φ t s)) ∨
      (∃ B, deepest Φ {B | (B ∈ confirmationPath sp Φ C ∧ ¬ conflictsWithLock sp A.locks Φ t B) ∧
          ∀ j : Int, (s : Int) - sp.k < j → j < s → ∃ S ∈ Φ.tree,
            Function.update A.saved s (some C.root) j = some S.root ∧ Φ.Anc B S} = some B ∧
        p = (B.root, false, s + sp.k)) := by rfl

theorem updateConfirmation_locks_of_none {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} {s : Nat} (h : getConfirmation sp A Φ s = none) :
    (updateConfirmation sp A Φ t s).locks = A.locks := by
  unfold updateConfirmation
  simp only [h]

theorem updateConfirmation_locks_of_some {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} {s : Nat} {C : Blk sp.n FGP} (h : getConfirmation sp A Φ s = some C) :
    (updateConfirmation sp A Φ t s).locks =
      addLocks sp A.locks Φ t s (newLocks sp A Φ t s C) := by
  have hl : ∀ B : ACState sp.n, (updateLatestConfirmed sp B Φ C).locks = B.locks := fun B => by
    rw [updateLatestConfirmed_state]
  unfold updateConfirmation newLocks
  simp only [h, Option.map_some]
  split_ifs <;> (simp only [hl]; rfl)

end Consensus.Goldilocks.AC

end
