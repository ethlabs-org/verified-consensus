module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Locks
public import ConsensusLeanTest.Layers.FastLocks.AddsUp

@[expose] public section

/-! # Still to be proved for today's locks: their expiry is today's

All other laws of these locks are those of slow locks, of fast locks and of giving up. See
`Today.locks_laws` in `TodayLocksGlue`. -/

namespace Consensus.Layers.Today

open Chain

open Goldilocks.AC (ACParams Frm Blk fastExpiry)

variable {FGP : Type} (sp : ACParams)

open Classical in
/-- **Today's stored locks as locks here**, for a node that writes a lock of slot `s` at time `t`:
the live ones of earlier slots, on blocks that the node has ever had (`blocks`). A lock whose block
is no longer in the tree of the frame was passed by the finalized block, so `Locks.within` has
renamed it. -/
noncomputable def asHeld (L : Set Goldilocks.AC.Lock) (Φ : Frm sp.n FGP) (t : Time) (s : Nat)
    (blocks : Set (Blk sp.n FGP)) : Set (Lock (Blk sp.n FGP)) :=
  {M | ∃ l ∈ L, l.LiveAt sp t ∧ l.slot < s ∧ ∃ C ∈ blocks, C.root = l.block ∧ M.block = C ∧
    M.last = l.expiry ∧ M.kind = if C ∈ Φ.tree then if l.fast then "fast" else "slow" else "passed"}

/-- **The expiry is the same**, for the same locks. -/
def SameExpiry : Prop := ∀ (FGP : Type) (sp : ACParams) (L : Set Goldilocks.AC.Lock)
  (Φ : Frm sp.n FGP) (t : Time) (s : Nat) (blocks : Set (Blk sp.n FGP)), Φ.tree ⊆ blocks →
    (∀ C ∈ blocks, ∀ D ∈ blocks, C.root = D.root → C = D) →
      addsUp sp.k sp.c s (asHeld sp L Φ t s blocks) = fastExpiry sp L Φ t s

/-- **It is not the same if passed locks count**: then a lock that today's node has dropped would
make a new one last longer. Here the node held one fast lock, of the slot before, and its block is
not in the tree at the time of the count. -/
def PassedCount : Prop := ∀ (FGP : Type) (sp : ACParams), sp.c < sp.k → ∀ C : Blk sp.n FGP,
  ∃ (L : Set Goldilocks.AC.Lock) (Φ : Frm sp.n FGP) (t : Time) (s : Nat),
    (∀ l ∈ L, l.fast = true ∧ l.LiveAt sp t ∧ l.slot + 1 = s ∧ l.block = C.root) ∧
      sp.slot t = s + 1 ∧ fastExpiry sp L Φ t s <
        addsUp sp.k sp.c s {M | ∃ l ∈ L, M = ⟨"fast", C, l.expiry⟩}

end Consensus.Layers.Today
end
