module
public import ConsensusLean.Instances.Goldilocks.TableRule.Statement

@[expose] public section

/-! # Goldilocks dynasties: one way of changing the validator set

A block is tested with two tables, the *previous* and the *current* one. A block *rotates* them
when it advances the height and the chain has finalized a block whose slot is no earlier than the
last rotation block's (genesis does not count as finalized). It then captures every request on the
chain up to and including itself. After `k` rotations the current table is the capture of rotation
`k - 1` and the previous one that of rotation `k - 2`; where there is no such rotation it is
genesis, which applies no request. -/

namespace Consensus.Goldilocks.DynastyRule
open FG TableRule

variable {n : Nat}

/-- The slot of the block of `c` with the given root; genesis has slot `0`. -/
def slotOf (c : List (FGBlock n)) (root : Nat) : Nat :=
  ((c.reverse.find? fun B => B.root = root).map (·.slot)).getD 0

/-- How many requests the two tables apply, how many the table that the next rotation installs
will apply, and the slot of the last rotation block. -/
structure Counts where
  previous : Nat
  current : Nat
  next : Nat
  start : Nat

/-- The counts after a block took the chain state from `σ` to `σ'`. -/
def Counts.rotate (T : Counts) (σ σ' : ChainState n) : Counts :=
  if σ.h < σ'.h ∧ 0 < σ'.hF ∧ T.start ≤ slotOf σ'.chain σ'.F then
    ⟨T.current, T.next, (requests σ'.chain).length, σ'.s⟩
  else T

/-- **Dynasties.** -/
def dynasty : Mechanism := ⟨Counts, ⟨0, 0, 0, 0⟩, Counts.rotate, fun T => [T.previous, T.current]⟩

/-- The public deadline of dynasties, in message delays: three handoffs of four final latencies
each, however many requests wait. -/
def deadline (K : Advert) (i : K.Idx) (_waiting : Nat) : Nat :=
  3 * (4 * (K.params.latency .final i + 1))

end Consensus.Goldilocks.DynastyRule
end
