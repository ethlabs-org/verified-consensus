module
public import ConsensusLeanTest.Layers.Chain.LockRule
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-! # An expiry that adds up over earlier fast locks -/

namespace Consensus.Layers.Chain

variable {B : Type}

open Classical in
/-- A fast lock of slot `j` binds for `c` slots more than the fast locks that the node holds, or
until slot `j + c` if it holds none. It never binds after slot `j + k`. -/
noncomputable def addsUp (k c : Nat) (j : Nat) (H : Set (Lock B)) : Nat :=
  let E := {e | ∃ L ∈ H, L.kind = "fast" ∧ e = L.last}
  min (j + k) ((if E.Nonempty then sSup E else j) + c)

end Consensus.Layers.Chain
end
