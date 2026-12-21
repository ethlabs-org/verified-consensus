module
public import ConsensusLean.Instances.Goldilocks.TableRule.Statement

@[expose] public section

/-! # The active set, recent checkpoints, and when a table stops counting

The healthy rows need `FaultsBelow`, a bound at every first acceptance of a block. This file derives
it from two conditions that users can check, for one public period `W`:

* `ActiveBelow`: at every time the faulty weigh less than `β` in every active table, and in every
  table that left the active set less than `W` ago. So a validator that exits must stay honest until
  `W` after an honest node has finalized a block whose tables all apply its exit. With `W = 0` this
  is the bound on the active set alone.
* `RecentCheckpoint`: whenever an honest node is the first to accept a block, its own finalized block
  is not strictly behind what an honest node had finalized `W` earlier. This is the weak subjectivity
  assumption of proof of stake: whoever syncs, or returns after a long absence, first obtains a
  finalized checkpoint less than `W` old, and only then takes part. It does not assume that honest
  nodes agree on what is final: that is derived (`faultsBelow_of_active`).

`RecentCheckpoint` is about what a node has finalized, not about whether it was asleep. It also
covers a node that was awake but cut off by the network while others finalized for longer than `W`:
such a node needs a new checkpoint too. If nobody finalized meanwhile, it asks for nothing. No change
to the execution model is needed: replaying old blocks that others hold is never a first acceptance,
so a node may catch up from genesis to the checkpoint before it is the first to accept anything.

`tables_after_final` makes "stops counting" exact: every table of a chain applies all requests that
all tables of a prefix of it apply, and a node accepts only blocks that extend its finalized block.
What matters is thus a finalized block whose tables all apply the exit, not a number of rotations. -/

namespace Consensus.Goldilocks.TableRule
open Model FG

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (K : Advert) (M : Mechanism) (N : Host F (pubOf E)) (rho : Run F E)

/-- The table `H` has left the active set by time `τ`: by then an honest node had finalized a block
all of whose tables apply every request of `H` and more. -/
def SupersededBy (τ : Time) (H : List Tx) : Prop :=
  ∃ u k, HonestCut rho u k ∧ rho.cutTime k ≤ τ ∧
    tablesOf M N (finalChain (nodeAt N rho u k)) ≠ [] ∧
    ∀ H₀ ∈ tablesOf M N (finalChain (nodeAt N rho u k)), H <+: H₀ ∧ H ≠ H₀

/-- **At every time the active set has less than `β` of faults**, those included that left it less
than `W` ago. The tables at a cut are those of the honest nodes' heads, and those that test a block
which an honest node is then the first to accept. -/
def ActiveBelow (W : Time) : Prop :=
  ∀ v i c, HonestCut rho v i → (c = headAt N rho v i ∨ ∃ j b, i = j + 1 ∧
      FirstAccepts N rho v j c b) →
    ∀ H ∈ tablesOf M N c, ¬ SupersededBy M N rho (rho.cutTime i - W) H →
      0 < weightIn rho H Finset.univ ∧ (weightIn rho H (rho.faultyAt (rho.cutTime i)) : ℚ) <
        K.params.β * weightIn rho H Finset.univ

/-- **Weak subjectivity with period `W`**: whenever an honest node is the first to accept a block,
its finalized chain is not a strict prefix of what an honest node had finalized `W` earlier. -/
def RecentCheckpoint (W : Time) : Prop :=
  ∀ v i c b, FirstAccepts N rho v i c b → ∀ u k, HonestCut rho u k →
    rho.cutTime k ≤ rho.cutTime (i + 1) - W →
      finalChain (nodeAt N rho v i) <+: finalChain (nodeAt N rho u k) →
        finalChain (nodeAt N rho v i) = finalChain (nodeAt N rho u k)

end Run
end Consensus.Goldilocks.TableRule
end
