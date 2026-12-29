module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # Fast locks are carried, jointly with the FG viability of their lines

Honest voters enter the beacon subtree of a fast lock only if it is FG-viable in their walk domain,
and the FG viability of a line needs every honest FG attestation above the reset height to name a
block on it, which in turn needs the fast locks that source those attestations to be on it. The two
are proved together, following stock's `fast_source_votes_of_domain_before_at`
(Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:43): for a fixed lock `L`, by strong
induction on the emission index of a later honest ballot, with an outer strong induction on `L`'s
slot.

At a ballot emitted at event `j`, `L`'s line is FG-viable in every store honest at cut `j`
(`fg_line_viable_step` with `P` the beacon of `L`), once every honest attestation released before
`j` names a block comparable with `L` (`HonestTargetsOnLineBefore`). Such an attestation sits
below a fast lock `l'` held by the end of its event (`AttSourcedByLock`), and `l'` is comparable
with `L`:

* same slot: `SameSlotComparable`;
* `l'` later than `L`: an honest counted ballot of `l'`, emitted before `l'` is held, is a later
  ballot than `L` emitted before `j`, so by the inner induction it is above `L`; it is also above
  `l'`, and two ancestors of one block are comparable;
* `l'` earlier than `L`: an honest counted ballot of `L` is above `l'` by the outer induction.

The step itself, from viability of `L`'s line to a ballot above `L`, is the AC carry
(`LockCarryCore`: unlock against the counted ballots, then the head walk's majority into the lock's
subtree). Comparisons are made among `HeldBlocks`, which holds every store, so that
`HonestTargetsOnLineBefore`, which quantifies over every store, follows.

Inputs, over a lock family `Q`: `CountedBefore`, `SameSlotComparable`, `AttSourcedByLock`,
`ResolvedRelay`, `LockLineSampled` and `LockCarryCore`.

The family used is `HighLock`: the joint locks (`JointLock`, with the locks of the state the
`.attest` duty reads) whose target names a block above the reset height, as stock's high origins.
Below the reset height a later voter's finalized block need not be on the lock's line (a withheld
fork finalized before the reset). Every attestation source above the reset height is high, so
`AttSourcedByLock` is proved (`attSourcedByLock_high`) from the attest-time provenance
(`attest_source_lock`), from store growth to the end of the tick (`tickPre_store_sub`), and from
the slot floor of sources above the reset height (`HighSourceFloor`), whose reset part is
`HeldBelow.cut_lt_of_high`.

The later ballots are those emitted by `z`, the end of the synchrony `NetService` grants, as
stock bounds its votes (`tr.time i ≤ b`, Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:43);
an earlier ballot, or one of an earlier slot, is emitted no later (`cutTime_le`,
`emittedAt_time_lt`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open FGProjection.RunCuts (HeldBlocks)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-! ### Named inputs

They are stated over a family `Q l n` of fast locks, read "`l` is a fast lock that an honest node
holds by event `n`": at cut `n` (`HonestFastLock`), or, for an FG attestation released at event
`j`, in the state at which event `j`'s `.attest` duty reads the AC (`n = j + 1`). The attest duty
runs after the event's tick and receive duties, which can write a fast lock, so `AttSourcedByLock`
cannot in general name a lock of the cut before the event. -/

variable {r : (epbsSystem ep V).Run}

/-! ### The held-block universe -/

theorem honestBlocks_subset_held : HonestBlocks r ⊆ HeldBlocks r :=
  fun _ ⟨y, j, _, _, _, _, _, hB⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, j, hB⟩

/-! ### Ballots -/

/-! ### The lock behind an honest FG attestation -/

/-! ### The target of an emitted ballot names a frame block -/

section Target

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The walk's head names a block of the frame when the frame holds its root `F`. -/
theorem walk_root_mem (A : State sp.n) (Φ : Frame sp.n) (t : Time) (hF : Φ.F ∈ Φ.tree)
    (proposer : Bool) : ∃ B ∈ Φ.tree, B.root = (AC.walk sp A Φ t proposer).2.1.root := by
  classical
  unfold AC.walk
  dsimp only
  have hb := fun x => (AC.beacon_mem (sp := sp) (Φ := Φ) x).elim id (fun h => h ▸ hF)
  exact root_of_extends ⟨_, hb _, rfl⟩ (headWalk_extends _ _ _ _ _ _ _ _ (hb _))

/-- **An emitted HEAD's target names a block of the frame** when the frame holds its root `F`:
the target presents the walk's head, a deepest ready ancestor of it, or `⟨F, PENDING⟩`. -/
theorem tryHead_target_root (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hF : Φ.F ∈ Φ.tree) : ∀ e ∈ (AC.tryHead sp A Φ t self).2, ∀ h : HeadVote sp.n,
      e.msg = .head h → ∃ B ∈ Φ.tree, B.root = h.target.root := by
  classical
  have hW := walk_root_mem A Φ t hF false
  intro e he h hm
  unfold AC.tryHead at he
  dsimp only at he
  generalize AC.walk sp A Φ t false = w at hW he
  obtain ⟨U, H, d⟩ := w
  dsimp only at hW he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  cases hm
  split_ifs
  · obtain ⟨B, hB, hr⟩ := hW
    exact ⟨B, hB, hr⟩
  · generalize hy : Confirmation.deepest Φ _ = y
    cases y with
    | none => exact ⟨Φ.F, hF, rfl⟩
    | some y =>
      obtain ⟨B, hB, hr⟩ := root_of_extends ⟨Φ.F, hF, rfl⟩ (Confirmation.deepest_spec hy).1.1
      exact ⟨B, hB, hr⟩
end Target

/-- **An emitted HEAD's target is held by the voter after the event**: the target names a block
of the cast frame (`tryHead_target_root`, `cast_frame_F_mem`), held in the AC block list after
the event (`cast_frame_blocks`), which mirrors the FG store (`blockCorrespondence_atCut`). -/
theorem emitted_target_held (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∃ T ∈ (Reads.atCut r v (j + 1)).node.fg.tree, T.root = h.target.root := by
  have hF := cast_frame_F_mem r hv hq hh
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hh
  obtain ⟨B, hB, hBr⟩ := tryHead_target_root A q.frame q.time self hF e he h hm
  obtain ⟨u, hu⟩ := cast_frame_blocks r hv hq hh B hB
  have hc := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v (j + 1))).2.1
  rcases hu with hu | hu
  · obtain ⟨D, hD, hDe⟩ := hc _ _ hu
    exact ⟨D, hD, (congrArg (fun X : Beacon (Fintype.card V) => X.root) hDe).trans hBr⟩
  · obtain ⟨D, hD, hDe⟩ := hc _ _ hu
    exact ⟨D, hD, (root_of_erase hDe).trans hBr⟩

/-! ### The lock family of the joint induction -/

/-! ### Emission times -/

/-- Cut times are monotone within the execution. -/
theorem cutTime_le (hv : (epbsSystem ep V).Valid r) {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ r.2.events.length) : r.2.cutTime a ≤ r.2.cutTime b :=
  ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono a b hab hb

/-- An event's time is within the run. -/
theorem evtTime_bounds (hv : (epbsSystem ep V).Valid r) {i : Nat} (hi : i < r.2.events.length) :
    0 ≤ evtTime r i ∧ evtTime r i ≤ r.2.horizon := by
  simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hi]
  exact (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hi)

/-! ### The slot floor of high sources -/

/-! ### Honest attestation targets from lock comparability -/

/-! ### The joint induction -/

end Consensus.EpbsGoldilocks

end
