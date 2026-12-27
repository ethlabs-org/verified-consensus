module
public import ConsensusLeanTest.Layers.Slots.EpbsShownObligations

@[expose] public section

/-! # What today's ePBS engine guarantees on every run: the statement

Three guarantees of the certified `AlwaysRun`, in its words, as `TodayRunAlways` has them for
Goldilocks. They ask nothing of the network, of who is awake or of how many are faulty.

**Narrower than the certified statement:** `Clean` leaves out runs with a forged signature or a hash
collision, and committees of a single member. The certified guarantees hold with forged signatures
too. The quorum rule is today's in both.

The other three (`noRepeats`, `noneInvented` and `nonFraming`) are about messages and keys, of which
the levels say nothing.

**Finality is about blocks, not payloads.** A vote for finality names a block. A node finalizes a
block with its payload still open, and the final ledger ends with what the block itself contains.
Its payload comes in once a higher block that builds on it is final. So:
* the final ledger is a part of the stable one also where that one goes on with the payload, or
  without it: both come after the end of the final one;
* two final ledgers conflict only if the blocks do. Nodes cannot disagree about a payload in them:
  the next final block says if it builds on the payload.

`FinalRead` is the link between what a user reads and the finalized block of the node. The rest is
known: the root of a node only climbs (`Framed.Tied`), whatever a node shows extends its root
(`ShownRead`), and conflicting finalized blocks convict a third (`Finality.accountable_on`). -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  (r : (epbsSystem ep V).Run)

/-- **The final ledger follows the finalized block of the node.** A higher one gives a longer final
ledger, also at another node. And what the node shows gives a ledger at least as long as that of a
finalized block below it. -/
def FinalRead [Nonempty V] : Prop := ∀ [Ordered r], Clean r → ∀ u v i j, i ≤ r.2.events.length →
  j ≤ r.2.events.length → r.2.point.HonestAt u (r.2.cutTime i) →
    r.2.point.HonestAt v (r.2.cutTime j) →
      ((display r).root u i ≤ (display r).root v j →
        (reads r.2).read Output.finalized u i <+: (reads r.2).read Output.finalized v j) ∧
      ((display r).root u i ≤ shown r v j →
        (reads r.2).read Output.finalized u i <+: (reads r.2).read Output.confirmed v j)

/-- **What holds in every clean run**, whatever the network does and whoever is faulty. -/
structure EngineAlways : Prop where
  /-- The final ledger is a prefix of the stable one, and that of the available one. -/
  nested : ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → epbsSchema.output c₁ = some g₁ →
    epbsSchema.output c₂ = some g₂ → (reads r.2).Nested g₁ g₂
  /-- An honest node takes nothing back from its final ledger. -/
  finalMonotone : ∀ g, epbsSchema.output .final = some g → (reads r.2).Monotone g 0
  /-- If two final ledgers conflict, what the two readers have seen convicts a third of the
  validators. -/
  finalAccountable : ∀ g, epbsSchema.output .final = some g → Accountable (1 / 3) r.2 g

end Consensus.Layers.Slots.EpbsRun
end
