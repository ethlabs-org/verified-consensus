module
public import ConsensusLeanTest.Layers.Combined.TodayCalls

@[expose] public section

/-! # Who asks a node, and what fits it

A user can ask a node at any moment, also between two calls. `Reader` says which reads the claims
about the output cover, and `Fits` that nothing which the node knows then is against a block. Both
are about any protocol of `Combined/TodayCalls`, with early confirmations or without. -/

namespace Consensus.Layers.TodayCalls

open Chain Framed

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} (r : Run P)

/-- **Somebody asks node `v` after `i` calls of step `t + 1`**, in slot `j`: from 2 delays after the
slot began until its count. The node is up since the slot before began. It may restart later. -/
structure Reader (v : V) (t i j : Nat) : Prop where
  slot : 4 * j + 2 ≤ t ∧ t ≤ 4 * j + 5
  up : v ∈ r.upTo j (t - 4 * j)
  last : 0 < j → v ∈ r.upTo (j - 1) 6
  calm : ∀ l < i, (r.step v t)[l]? ≠ some .restart

/-- **Nothing that the node knows then is against block `C`.** -/
structure Fits (v : V) (t i : Nat) (C : B) : Prop where
  /-- Not its root. -/
  root : OneChain C (r.within v t i).known.root
  /-- Not what it knows of finality. -/
  limits : C ∈ (r.within v t i).known.chains → (r.within v t i).limits.Fits C
  /-- And no lock that is not expired. -/
  locks : ∀ L ∈ P.keeper.holds (r.within v t i).locks (t / 4), OneChain C L.block

/-- **More than half of the votes** of slot `j` that the node has are for `C`. Those for it came
within 2 delays, with their blocks. -/
def Backs (v : V) (t i j : Nat) (C : B) : Prop :=
  let n := r.within v t i
  Majority (fun _ A => A.ncard) j {y | (∃ a, (y, a) ∈ n.votes j ∧ a ≤ 4 * j + 2) ∧
    y.2 ∈ (r.state v (4 * j + 2)).known.chains ∧ n.known.root ≤ y.2} {y | ∃ a, (y, a) ∈ n.votes j} C

/-- **What is asked of a head `H`.** It extends the root, and every block that fits, if more than
half of the votes are for it or it lies below a live lock whose block the node has. The walk of
today's node has this, and nothing else about it matters for the claims. -/
structure Leads (v : V) (t i j : Nat) (H : B) : Prop where
  root : (r.within v t i).known.root ≤ H
  passes : ∀ C ∈ (r.within v t i).known.chains, Fits r v t i C → (Backs r v t i j C ∨
    ∃ L ∈ P.keeper.holds (r.within v t i).locks (t / 4), L.block ∈ (r.within v t i).known.chains ∧
      C ≤ L.block) → C ≤ H

end Consensus.Layers.TodayCalls
end
