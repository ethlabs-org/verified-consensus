module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportFollow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Round
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomainFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalAboveVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame

/-! # The walk domain and the walk anchor at a written lock's PENDING node, in a frame window

`ConfWalkDomainPending` for the written fast-lock family (`WrittenLock r σ z`) inside a frame
window, from an honest proposal `B` of slot in `[s₀, σ]` whose honest deadline casts target it
(the seed). The lock's counted honest ballot extends both the lock's target and `⟨B, PENDING⟩`
(`seed_below_ballot`), so the two are comparable. If the target is at or below `⟨B, PENDING⟩`, so
is its PENDING node, and the caster's walk domain holds `B`'s line: `B` is held by its proposer at
its slot start, hence by the caster before the freeze, at its line height
(`slowCarry_domain_of_frameWindow`). If the target is above `⟨B, PENDING⟩`, its block `X` is above
`B`, hence at the window's line height too (`lineHeight_of_anc`), and held by the counted ballot's
caster at its cast, so the line to `⟨X, PENDING⟩` is in the domain. Only the counted ballot, the
seed and the window are used; no carry of the current ballot. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-! ## The walk anchor against a written lock's PENDING node, at earlier events

`ConfAnchorPendingNode` for the written-lock family (`WrittenAny r σ z`, fast and slow locks of
slot at least `σ`), against `⟨l.target.root, PENDING⟩`. The recorded anchor is the finalized
root, or a domain-truncated live target below an unexpired lock of the cast's walk input
(`anchor_cases`, `mem_live`, `unlock_target`), and is then comparable when that lock is. A
walk-input lock lies below a lock of the caster at the event's cut, or below the confirmation of a
read of the same event (`walkInput_of_head_cast_locks_own`). An anchor from a cut lock of slot
below `σ` is the named input `PreFloorCasterLocks`. A cut lock of the family is comparable through
counted ballots: below the lock's own counted ballot when older (the node-level carry), at the
same slot by `writtenAny_sameSlot_nodes`, and when younger both below the younger lock's counted
ballot, which is above the lock's root (the earlier-ballot premise). A read of the cast event is
optimistic (a regular read's clock is off the cast's), of the cast's slot; an honest supporter
other than the caster's own ballot is an earlier ballot above the lock's root. -/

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

/-! ## A window slow lock's target in the proposer's read frame

At an honest proposal `C` of the warm window (`B.slot + k ≤ C.slot ≤ N`), a slow lock held at an
honest cut before `ts(C)`, of slot in `[C.slot − k, C.slot − 2]`, is a written lock of floor
`B.slot` (`slowLock_regular_writer`). Its counted ballot `c` is of slot at least the seed's, so the
proposer's finalized block `F` is below `c`'s target (`callFloor_below_votes_of_seed`), and the
lock's target and `⟨F, PENDING⟩` are comparable. Above `⟨F, PENDING⟩`, the target's block is
below `c`'s target block, which reached the proposer before `ts(c.slot) + 2Δ`
(`cast_target_relayed_early`); so it is in the proposer's store above `F`, in its read frame, of
slot at most `c.slot`. Below `⟨F, PENDING⟩`, the target is below the proposal, whose floor is `F`
(`proposal_floor_of_window`). -/

end Consensus.EpbsGoldilocks

end
