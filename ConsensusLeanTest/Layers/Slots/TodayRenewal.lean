module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
public import ConsensusLean.Instances.Goldilocks.Results.Spec.CanonicalTrace
public import ConsensusLean.Instances.Goldilocks.Statements.Correct

@[expose] public section

/-! # Where the renewal comes from: today's side, the statement

`Combined/TodayRecovery` proves at the paper level that a chain recovers once it is *renewed*. This
file states, only about today's model, that this happens.

A run of today's engine is read as a trace of node states (`simTraceAt`): each cut of the trace is
one call of one node, at a time. The run is one of `compiled (goldilocks S)`, which is the family of
the headline (`goldilocksFamily_eq`).

| At the paper level | Here |
| --- | --- |
| an honest vote to leave height `h` with `T` | `SignAt`: an attestation for `(h, T)` |
| the locks that a node holds | `Locked`: its live locks, moved back to what finality allows |
| its root | its finalized block, `F` of its store |
| the blocks that it has | the tree of its store |
| the height of a block | the height of its state in the store of the node |

Not said here: that an attestation of an honest validator on a chain was signed by it. Today's
library has this as `Growing.LocalRun.held_att_signed`. -/

namespace Consensus.Layers.Slots

open Consensus Model Shape Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

namespace Today

section Trace

variable {sp : Goldilocks.AC.ACParams} (tr : GoldilocksTrace sp)

/-- **Node `y` holds a lock on `D`** just before cut `i`. A live lock counts for the block to which
the node moves it back, as today's rules read it. -/
def Locked (y : Fin sp.n) (i : Nat) (D : Blk sp) : Prop :=
  D ∈ Goldilocks.AC.liveLockBlocks sp (tr.state y i).ac.locks (Node.frame (tr.state y i))
    (tr.time i)

/-- The height of a block, as node `y` reads it just before cut `i`. -/
noncomputable def height (y : Fin sp.n) (i : Nat) (D : Blk sp) : Nat :=
  ((tr.state y i).fg.σ D.root).h

/-- **The chain is renewed at time `a`**, after a disturbance that ended before slot `s₀`.
`honest t` are the validators that are honest at time `t`. -/
structure Renewed (honest : Time → Set (Fin sp.n)) (s₀ H : Nat) (a : Time) : Prop where
  /-- **Until slot `s₀` is over, no node had a block above height `H`.** The state of `y` before cut
  `i` is what it had at time `t`, if all earlier cuts are at `t` or before. -/
  old : ∀ y i t, 0 ≤ t → y ∈ honest t → (∀ j < i, tr.time j ≤ t) → sp.slot t ≤ s₀ →
    ∀ D ∈ (tr.state y i).fg.tree, height tr y i D ≤ H
  /-- **A node holds a lock on a block above height `H`.** -/
  raised : ∃ y i, y ∈ honest (tr.time i) ∧ tr.time i = a ∧ ∃ D, Locked tr y i D ∧
    H < height tr y i D

/-- **Honest validators sign only for what they hold** (`Framed.Tied.signed`): for a block of the
height that they leave, which is at or below a lock that they hold then, or their finalized
block. -/
def Signed (honest : Time → Set (Fin sp.n)) : Prop :=
  ∀ y i att, y ∈ honest (tr.time i) → tr.SignAt y i att →
    ∃ T ∈ (tr.state y i).fg.tree, T.root = att.T ∧ height tr y i T = att.h ∧
      ((∃ D, Locked tr y i D ∧ (tr.state y i).fg.Anc T D) ∨
        (tr.state y i).fg.Anc T (tr.state y i).fg.F)

end Trace

end Today

/-- **In every run honest validators sign only for what they hold**, whatever the network does.
Setups with deep sources are covered: a validator without a recent fast lock may sign for an old
block, and that block is at or below its highest live lock or, without one, its finalized block. -/
def TodaySigns : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (S : Setup)
    (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V),
      rho.ExecutionValid → ¬ rho.HashCollision →
        Today.Signed (simTraceAt S rho hn) (honestKeysAt S rho)

/-- **A healthy run is renewed in time.** The premises are those of `HealthyRun.healedSafe`: the run
is healthy from `gst` on, and in every `X` slots in a row an honest validator leads, from the time
when readers are ready until the heal point. Slot `s₀` is the first that starts when they are ready.
By the heal point, and at most `32 k + 40 X + 24 δt + 5 G + 51` message delays after the start of
slot `s₀`, the chain is renewed. `G` is the longest wait of a validator for its turn to sign.

Setups with deep sources are covered, if their depth admits `X` (`DeepAdmits`, part of the index):
no block above height `H` is old enough yet when the first vote above `H` is signed. -/
def TodayRenews : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (S : Setup) (A : ContractAssumptions S)
    (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (X : (goldilocksAdvert A).Idx) (gst : Time) (s₀ : Nat),
    (∀ gp, S.quorum gp = .stock gp.n gp.hn) → rho.ExecutionValid → ¬ rho.HashCollision →
      let L := shapeLeaders S
      let K := goldilocksAdvert A
      let ready := readyFrom K rho gst
      let heal := healFrom K rho .available X gst
      let start : Time := 4 * E.ΔAC * s₀
      Healthy L K rho gst → LedOn L K rho .available X ready heal → heal ≤ rho.horizon →
        ready ≤ start → start < ready + 4 * E.ΔAC →
          ∃ (H : Nat) (a : Time), Today.Renewed (simTraceAt S rho hn) (honestKeysAt S rho) s₀ H a ∧
            a ≤ heal ∧ a ≤ start + ((32 * S.k + 40 * (X.1 : Nat) + 24 * S.δt + 5 * A.signGap + 51 :
              Nat) : Time) * E.ΔAC + 1

end Consensus.Layers.Slots
end
