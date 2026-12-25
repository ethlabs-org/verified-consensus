module
public import ConsensusLean.Milestones.Shape.ProgressFit

@[expose] public section

/-! # A contract for final-only protocols, and Tendermint's numbers

Examples of contract values, not protocol instances: skeletons and contracts, without protocol
proofs. `bftContract` is the contract of a protocol with a final output only (`bftCore`):
index `k : ℕ+`, standard thresholds (the final output is accountable for a
third in every environment), the readers' catch-up `catchUp`, final liveness
in the healthy regime from a GST from the heal point
`max g 0 + (catchUp + 1 + heal k)·Δ` with latency `latency k`
(`Δ`-coefficients, affine in `k`). The outage numbers (lag, budget) are
unused: there is no stable output. The progress requirement is a parameter, and each choice needs
its own fit and tolerance proof: an arbitrary progress function has neither (the rejecting tests in
`Vacuity`).

**Tendermint** (`Shape/Tendermint`). A poll shape: no slot proposals
(`proposerSel := fun _ => .fixed ∅`) and no committee kinds; every key may sign in the
poll role (`pollSel := .fixed univ`). Proposals come from the poll proposal duty
(height in `pos`, round in `info`) and votes from the poll message duty, both
at every unit tick; the round-robin leader of a round is computed locally from
the own key and the public `Fin n`. Unit ticks, no responsiveness claim.
Progress: at most `m` validators not ready from `ready` on
(`ProgressReq.notReadyAtMost m`; for `m ≥ card V` it holds trivially and the
reader-conditional liveness owes nothing where nobody is ready). The bound is
pointwise: the non-ready validators may change over time, so it does not by
itself put a ready honest leader within `m + 1` rounds (an adversarial
schedule can sleep exactly the current leader through each round). A concrete
Tendermint liveness proof needs a temporal leader-opportunity argument or a
revised progress requirement; this contract is a placeholder for that work.
A locked value is re-proposed by carrying its original signed header: the
engine writes the payload of every new header. -/

namespace Consensus.Shape

open Blocks
open Consensus.Model (Public SelSpec pubOf)

/-- An affine bound `a + b·k` (a `Δ`-coefficient) in the index `k` (the
recurrence gap in slots, or a fault count). -/
structure Affine where
  a : Nat
  b : Nat

/-- The value of an affine bound at `k`. -/
def Affine.eval (f : Affine) (k : Nat) : Nat := f.a + f.b * k

/-- The final-only schema: one output, serving the final capability. -/
def bftCore : OutputSchema := ⟨Unit, fun | .final => some () | _ => none⟩

/-- The final-only contract with progress `progress`, the readers' catch-up,
the heal point after the catch-up and the latency (affine in the index) as
parameters. -/
def bftContract (progress : Capability → ℕ+ → ProgressReq) (catchUp : Nat)
    (heal latency : Affine) : Contract ProgressReq where
  Idx := ℕ+
  idx_nonempty := ⟨1⟩
  params := Params.standard catchUp 0 1 (fun _ k => catchUp + 1 + heal.eval k)
    (fun _ k => latency.eval k)
  progress := progress

end Consensus.Shape

end
