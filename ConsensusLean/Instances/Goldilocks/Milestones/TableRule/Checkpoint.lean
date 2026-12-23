module
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement

@[expose] public section

/-! # The active set, recent checkpoints, and when a table stops counting

One public period `W` answers two questions of a user:

* **How old may my checkpoint be?** Less than `W` when you first accept a new block. Whoever syncs,
  or returns after a long absence, first obtains a finalized checkpoint less than `W` old, and only
  then takes part.
* **How long must a validator stay honest after its exit?** Until `W` after an honest node has
  finalized a block whose tables all apply the exit.

In formulas: `RecentCheckpoint W` says that whenever an honest node is the first to accept a block,
its own finalized block is not strictly behind what an honest node had finalized `W` earlier.
`ActiveBelow W` says that at every time the faulty weigh less than `β` in every active table, and in
every table that left the active set less than `W` ago. Together they give `FaultsBelow`, the
premise of the healthy rows (`faultsBelow_of_active`). That honest nodes agree on what is final is
not assumed; it is derived.

**What `W` has to exceed.** The time an honest node needs to learn of a block that another honest
node has finalized, and to finalize it too. Below that, ordinary short absences, and even ordinary
message delays, would violate the assumption. How long this takes, catching up after an absence
included, is an open lemma; until it is proved, `W` has no number here.

**When it costs nothing.** If no honest node finalized anything more than `W` before, it asks for
nothing. We also expect it to hold by itself, for `W` above that time, once the network has
recovered and every honest node that stayed online has caught up; this is part of the open lemma. It
does not hold by itself at the moment of recovery: a node that was awake but cut off, while others
finalized for longer than `W`, needs a new checkpoint like one that was asleep. The assumption is
about what a node has finalized, not about whether it slept.

**The limit.** In the model every node starts at genesis; it has no operation that loads a
checkpoint. A node that starts from a checkpoint appears as one that, before it accepts any new
block, receives the chain up to a block whose state finalizes the checkpoint, and so finalizes the
checkpoint itself. An honest node already holds those blocks, so accepting them is no first
acceptance. Such a node is covered. Runs in which it gets another new block before that are
excluded, not proved safe: if a node more than `W` behind is the first to accept a new block, even a
harmless one, these two conditions give nothing for that run, for any node. A real node with a
recent checkpoint would refuse that block.

`tables_after_final` makes "stops counting" exact: every table of a chain applies all requests that
all tables of a prefix of it apply, and a node accepts only blocks that extend its finalized block.
What matters is thus a finalized block whose tables all apply the exit, not a number of rotations.
-/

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
