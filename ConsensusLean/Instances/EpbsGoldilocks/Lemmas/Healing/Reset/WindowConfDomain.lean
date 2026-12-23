module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportFollow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalAboveVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCarry

/-! # The status anchor of a family of sources, under the joint induction

The named input `StatusAnchorInputIH` of the status step in a frame window: an honest HEAD cast
above a source with a FULL or EMPTY target records a walk anchor that extends to a node comparable
with the target, given only facts of strictly earlier events. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: the status anchor, under the joint induction at earlier events**
(`StatusAnchorInput` with the hypotheses of `ConfAnchorPendingNode` at the cast's cut and the
status carry before the cast, `StatusPrior`). -/
def StatusAnchorInputIH (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → L.slot < c.slot → BallotAbove r L.target.root c →
    ∀ P ∈ HonestBlocks r, P.root = L.target.root →
    (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
    (∀ b j', j' < j → EmittedAt r b j' → L.slot < b.slot → BallotAbove r L.target.root b) →
    (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
      RunExtends r l'.target b.target) →
    StatusPrior r Q z j →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      ∀ a d, q.walkDomain = some (a, d) → ∃ y, Extends q.frame a y ∧
        (Extends q.frame y L.target ∨ Extends q.frame L.target y)

theorem statusAnchorInputIH_iff {Q : Lock → Nat → Prop} {z : Time} :
    StatusAnchorInputIH r Q z ↔ ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j,
      EmittedAt r c j → r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
      BallotAbove r L.target.root c → ∀ P ∈ HonestBlocks r, P.root = L.target.root →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → L.slot < b.slot → BallotAbove r L.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      StatusPrior r Q z j →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        ∀ a d, q.walkDomain = some (a, d) → ∃ y, Extends q.frame a y ∧
          (Extends q.frame y L.target ∨ Extends q.frame L.target y) := Iff.rfl

end Consensus.EpbsGoldilocks

end
