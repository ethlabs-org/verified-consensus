module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastLive
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.HonestBallots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitDomain
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

/-! # The deadline replay with a larger caster tree

A replay could assume that the caster's and the proposer's frames agree on every block of slot at
most `k`. A healthy run does not give that: honest nodes accept old-slot blocks (`Spec/Family.lean`,
only future-slot items are ignored), so a faulty validator can show the caster alone a late block of
an old slot. Here the proposer's old tree is only included in the caster's. Every extra old block of
the caster has a PENDING stamp at or after the freeze of the cast's slot on the cast's walk input,
and no descendant of the cast's slot in the caster's frame, so the restricted walk set of the
voter's walk (`AC.walk`) excludes it and it is never eligible.

The caster may also have finalized a newer block `T` than the proposer (late finality at the
caster). Then the caster's tree holds nothing below `T`; inclusion is needed only above `T`, the
two frames agree on roots (both are honest stores), and the replay starts at `T`'s PENDING node
or at the proposer's anchor when that is later (`Replay.walk_eq_pending`).

Viability is needed only from the caster to the proposer on shared old blocks, and for the
proposal's parent at the caster. A block viable at the proposer alone only opens gates at the
caster: an earlier line child already has the proposer's majority. An older split reads only the
two domains and the scores (`split_replay`). -/

public section

namespace Consensus.EpbsGoldilocks

open Model

/-! ### Transport between a frame and a larger one -/

/-- Ancestry in the smaller frame up to slot `k` holds in the larger frame. -/
theorem anc_transport_of_sub {n k : Nat} {Φ Ψ : Frame n} (hΦ : Goldilocks.Coherent Φ.tree)
    (hSub : ∀ X ∈ Φ.tree, X.slot ≤ k → X ∈ Ψ.tree) {A B : Beacon n} (h : Φ.Anc A B)
    (hBs : B.slot ≤ k) : Ψ.Anc A B := by
  induction h with
  | refl => exact .refl
  | @tail Y C _ hYC ih =>
    have hYs := (hΦ.2 Y hYC.1 C hYC.2.1 hYC.2.2).le.trans hBs
    exact (ih hYs).tail ⟨hSub Y hYC.1 hYs, hSub C hYC.2.1 hBs, hYC.2.2⟩

/-- **A block between two shared blocks is shared.** A block of the larger frame above a shared
block `A` and below a shared block `T` is in the smaller, rooted frame, and below `T` there: the
larger frame's parent of a non-root shared block is the smaller frame's parent, by root injectivity.
-/
private theorem between_shared {n k : Nat} {Φ Ψ : Frame n} (hΦ : Goldilocks.Coherent Φ.tree)
    (hΨ : Goldilocks.Coherent Ψ.tree) (hRooted : ∀ X ∈ Φ.tree, Φ.Anc Φ.F X)
    (hSub : ∀ X ∈ Φ.tree, X.slot ≤ k → X ∈ Ψ.tree) {A C T : Beacon n} (hA : A ∈ Φ.tree)
    (hAC : Ψ.Anc A C) (hT : T ∈ Φ.tree) (hTs : T.slot ≤ k) (hCT : Ψ.Anc C T) :
    C ∈ Φ.tree ∧ Φ.Anc C T := by
  revert hT hTs
  induction hCT with
  | refl => exact fun hT _ => ⟨hT, .refl⟩
  | @tail Y Z hCY hYZ ih =>
    intro hZ hZs
    have hCZ := hCY.tail hYZ
    rcases (hRooted Z hZ).cases_tail with heq | ⟨Y', _, hY'Z⟩
    · have hZA : Ψ.Anc Z A := heq ▸ anc_transport_of_sub hΦ hSub (hRooted A hA)
        ((Goldilocks.Anc.slot_le hΨ (hAC.trans hCZ)).1.trans hZs)
      obtain rfl := Goldilocks.Anc.antisymm hΨ hCZ (hZA.trans hAC)
      exact ⟨hZ, .refl⟩
    · have hY's := (hΦ.2 Y' hY'Z.1 Z hZ hY'Z.2.2).le.trans hZs
      obtain rfl : Y = Y' := hΨ.1 hYZ.1 (hSub Y' hY'Z.1 hY's)
        (Option.some.inj (hYZ.2.2.symm.trans hY'Z.2.2))
      exact (ih hY'Z.1 hY's).imp_right (·.tail hY'Z)

/-- An extension between nodes of two blocks makes the first block an ancestor of the second. -/
private theorem anc_of_nodes {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {X Y : Beacon n} {x y : Node}
    (hX : X ∈ Φ.tree) (hXr : X.root = x.root) (hY : Y ∈ Φ.tree) (hYr : Y.root = y.root)
    (h : Extends Φ x y) : Φ.Anc X Y := by
  obtain ⟨T, hT, hTr, hXT⟩ :=
    anc_of_extends hRoot (i := x.status) (y := y) hX (by rw [hXr]; exact h)
  exact hRoot hT hY (hTr.trans hYr.symm) ▸ hXT

/-- **Extension between shared blocks reflects.** An extension in the larger frame from a node
of a shared block to a node of a shared block holds in the smaller, rooted frame. -/
private theorem extends_reflect_of_shared {n k : Nat} {Φ Ψ : Frame n}
    (hΦ : Goldilocks.Coherent Φ.tree) (hΨ : Goldilocks.Coherent Ψ.tree)
    (hRooted : ∀ X ∈ Φ.tree, Φ.Anc Φ.F X) (hSub : ∀ X ∈ Φ.tree, X.slot ≤ k → X ∈ Ψ.tree)
    {A T : Beacon n} (hA : A ∈ Φ.tree)
    (hAs : A.slot ≤ k) (hT : T ∈ Φ.tree) (hTs : T.slot ≤ k) {i : Status} {y : Node}
    (hy : T.root = y.root) (h : Extends Ψ ⟨A.root, i⟩ y) : Extends Φ ⟨A.root, i⟩ y := by
  refine extends_transport_between (fun Z hZ j hAZ hZy => ?_) h
  exact (between_shared hΦ hΨ hRooted hSub hA (anc_of_nodes hΨ.1 (hSub A hA hAs) rfl hZ rfl hAZ)
    hT hTs (anc_of_nodes hΨ.1 hZ rfl (hSub T hT hTs) hy hZy)).1

/-- Extension in the smaller frame towards a node of a block of slot at most `k` holds in the
larger frame. -/
theorem extends_transport_of_sub {n k : Nat} {Φ Ψ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree)
    (hSub : ∀ X ∈ Φ.tree, X.slot ≤ k → X ∈ Ψ.tree) {x y : Node} {T : Beacon n} (hT : T ∈ Φ.tree)
    (hTr : T.root = y.root) (hTs : T.slot ≤ k) (h : Extends Φ x y) : Extends Ψ x y := by
  refine extends_transport_between (fun C hC _ _ hCy => ?_) h
  obtain ⟨D, hD, hDr, hCD⟩ := slot_le_of_extends hRoot hCy hC rfl
  obtain rfl := hRoot hD hT (hDr.trans hTr.symm)
  exact hSub C hC (hCD.trans hTs)

/-- Extension in the larger frame towards a node of a block whose ancestors there are shared
holds in the smaller frame. -/
theorem extends_reflect_of_line {n : Nat} {Φ Ψ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Ψ.tree) {B : Beacon n} (hB : B ∈ Ψ.tree)
    {x : Node} (hLine : ∀ X ∈ Ψ.tree, ∀ i, Extends Ψ x ⟨X.root, i⟩ → Ψ.Anc X B → X ∈ Φ.tree)
    {st : Status} (h : Extends Ψ x ⟨B.root, st⟩) : Extends Φ x ⟨B.root, st⟩ := by
  exact extends_transport_between
    (fun Z hZ j hxZ hZB => hLine Z hZ j hxZ (anc_of_nodes hRoot hZ rfl hB rfl hZB)) h

/-- **Reflect the caster's line above a newer root.** When the two frames agree on roots, a
caster block above a block `T` newer than the proposer's finalized block, below a proposer
block `Y`, is a proposer block below `Y` there. -/
theorem reflect_of_root_inj {n : Nat} {Φ Ψ : Frame n} (hΦ : Goldilocks.Coherent Φ.tree)
    (hRooted : ∀ X ∈ Ψ.tree, Ψ.Anc Ψ.F X)
    (hInj : ∀ X ∈ Ψ.tree, ∀ Y ∈ Φ.tree, X.root = Y.root → X = Y) {T X Y : Beacon n}
    (hFT : Ψ.F.slot < T.slot) (hTX : Φ.Anc T X) (hY : Y ∈ Ψ.tree) (hXY : Φ.Anc X Y) :
    X ∈ Ψ.tree ∧ Ψ.Anc X Y := by
  revert hY
  induction hXY with
  | refl => exact fun hY => ⟨hY, .refl⟩
  | @tail Z Y hXZ hZY ih =>
    intro hY
    have hTZ := (Goldilocks.Anc.slot_le hΦ (hTX.trans hXZ)).1
    have hZYs := hΦ.2 Z hZY.1 Y hZY.2.1 hZY.2.2
    rcases (hRooted Y hY).cases_tail with heq | ⟨Z', _, hZ'Y⟩
    · subst heq
      omega
    · obtain rfl : Z' = Z := hInj Z' hZ'Y.1 Z hZY.1
        (Option.some.inj (hZ'Y.2.2.symm.trans hZY.2.2))
      obtain ⟨hX, hXZ'⟩ := ih hZ'Y.1
      exact ⟨hX, hXZ'.tail hZ'Y⟩

/-- A proposer-supported target scores the same shared node in both frames above
the effective floor, even when the caster has extra old blocks. -/
theorem extends_iff_above_deadline_floor {n k : Nat} {Φ Ψ : Frame n}
    (hΦ : Goldilocks.Coherent Φ.tree) (hΨ : Goldilocks.Coherent Ψ.tree)
    (hRp : ∀ X ∈ Φ.tree, Φ.Anc Φ.F X)
    (hRq : ∀ X ∈ Ψ.tree, Ψ.Anc Ψ.F X)
    (hSub : ∀ X ∈ Φ.tree, X.slot ≤ k → (Ψ.F ∈ Φ.tree → Φ.Anc Ψ.F X) → X ∈ Ψ.tree)
    (hRoot : Ψ.F ∈ Φ.tree → ∀ X ∈ Φ.tree, ∀ T ∈ Ψ.tree, X.root = T.root → X = T)
    {Y B : Beacon n} (hY : Y ∈ Φ.tree) (hYs : Y.slot ≤ k)
    (hAbove : Ψ.F ∈ Φ.tree → Φ.Anc Ψ.F Y)
    (hB : B ∈ Φ.tree) (hBs : B.slot ≤ k) {z : Node} (hBr : B.root = z.root)
    (st : Status) : Extends Φ ⟨Y.root, st⟩ z ↔ Extends Ψ ⟨Y.root, st⟩ z := by
  by_cases hm : Ψ.F ∈ Φ.tree ∧ Ψ.F ≠ Φ.F
  · obtain ⟨hFq, hNe⟩ := hm
    have hLT := (Goldilocks.Anc.slot_le hΦ (hRp Ψ.F hFq)).2 hNe.symm
    constructor
    · intro h
      refine extends_transport_between (fun X hX j hYX hXz => ?_) h
      have hXB := Goldilocks.Anc.slot_le hΦ (anc_of_nodes hΦ.1 hX rfl hB hBr hXz)
      exact hSub X hX (hXB.1.trans hBs) fun _ =>
        (hAbove hFq).trans (anc_of_nodes hΦ.1 hY rfl hX rfl hYX)
    · intro h
      refine extends_transport_between (fun X hX j _ hXz => ?_) h
      obtain ⟨D, hD, hDr, hXD⟩ := anc_of_extends hΨ.1 hX hXz
      obtain rfl := hRoot hFq B hB D hD (hBr.trans hDr.symm)
      exact (reflect_of_root_inj hΨ hRp (hRoot hFq) hLT (hRq X hX) hB hXD).1
  · have hFull X (hX : X ∈ Φ.tree) (hXs : X.slot ≤ k) : X ∈ Ψ.tree := by
      apply hSub X hX hXs
      intro hFq
      have hEq : Ψ.F = Φ.F := by by_contra hn; exact hm ⟨hFq, hn⟩
      rw [hEq]
      exact hRp X hX
    exact ⟨extends_transport_of_sub hΦ.1 hFull hB hBr hBs,
      extends_reflect_of_shared hΦ hΨ hRp hFull hY hYs hB hBs hBr⟩

/-- Restrict either direction of HEAD resolution to votes whose targets count at the
shared node. The same geometry transports scoring for proposer-supported targets. -/
theorem deadline_scoring_inputs {n k : Nat} {p q : Tally n} {frozen : Declaration n Node}
    {resolved : HeadVote n → Prop}
    (hp : Goldilocks.FrameOK p.frame) (hq : Goldilocks.FrameOK q.frame)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree)
    (hRoot : q.frame.F ∈ p.frame.tree → ∀ X ∈ p.frame.tree, ∀ T ∈ q.frame.tree,
      X.root = T.root → X = T)
    (hTargets : ∀ v ∈ p.heads.support, ∃ B ∈ p.frame.tree, B.root = v.target.root ∧ B.slot ≤ k)
    (hForward : ∀ v ∈ p.heads.support, (∀ X ∈ p.frame.tree, X.root = v.target.root →
      q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → resolved v)
    (hReverse : ∀ v ∈ frozen.support, v ∈ p.heads.held →
      (∀ X ∈ q.frame.tree, X.root = v.target.root → q.frame.F ∉ p.frame.tree →
        q.frame.Anc p.frame.F X) → v ∈ p.heads.support)
    {Y : Beacon n} (hY : Y ∈ p.frame.tree) (hYs : Y.slot ≤ k)
    (hAboveP : q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y)
    (hAboveQ : q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) (st : Status) :
    (∀ v ∈ p.heads.support, Extends p.frame ⟨Y.root, st⟩ v.target →
      resolved v ∧ Extends q.frame ⟨Y.root, st⟩ v.target) ∧
    (∀ v ∈ frozen.support, v ∈ p.heads.held → Extends q.frame ⟨Y.root, st⟩ v.target →
      v ∈ p.heads.support) ∧
    (∀ v ∈ p.heads.support, Extends q.frame ⟨Y.root, st⟩ v.target →
      Extends p.frame ⟨Y.root, st⟩ v.target) := by
  have hYq := hSub Y hY hYs hAboveP
  have geo v (hv : v ∈ p.heads.support) :
      Extends p.frame ⟨Y.root, st⟩ v.target ↔ Extends q.frame ⟨Y.root, st⟩ v.target := by
    obtain ⟨B, hB, hBr, hBs⟩ := hTargets v hv
    exact extends_iff_above_deadline_floor hp.coherent hq.coherent hp.rooted.2 hq.rooted.2
      hSub hRoot hY hYs hAboveP hB hBs hBr st
  refine ⟨fun v hv h => ⟨hForward v hv ?_, (geo v hv).mp h⟩,
    fun v hv hh h => hReverse v hv hh ?_, fun v hv => (geo v hv).mpr⟩
  · exact fun X hX hr hf => (hAboveP hf).trans (anc_of_nodes hp.coherent.1 hY rfl hX hr h)
  · exact fun X hX hr hf => (hAboveQ hf).trans (anc_of_nodes hq.coherent.1 hYq rfl hX hr h)

/-- **A refined path passes the PENDING node of every block strictly between its ends.** -/
theorem extends_split_at_pending {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) (hΦ : Goldilocks.Coherent Φ.tree)
    {x y : Node} (h : Extends Φ x y) {X T Y : Beacon n} (hX : X ∈ Φ.tree)
    (hXr : X.root = x.root) (hXT : Φ.Anc X T) (hXT' : X ≠ T) (hY : Y ∈ Φ.tree)
    (hYr : Y.root = y.root) (hTY : Φ.Anc T Y) :
    Extends Φ x ⟨T.root, .pending⟩ ∧ Extends Φ ⟨T.root, .pending⟩ y := by
  induction h generalizing Y with
  | refl =>
    obtain rfl := hRoot hX hY (hXr.trans hYr.symm)
    exact (hXT' (Goldilocks.Anc.antisymm hΦ hXT hTY)).elim
  | @tail z y hxz hzy ih =>
    obtain ⟨B, hB, hBz, he | ⟨hyp, C, hC, hCy, hBC⟩⟩ := hzy
    · obtain rfl : B = Y := hRoot hB hY (he.2.1.symm.trans hYr.symm)
      by_cases hYT : B = T
      · subst hYT
        have hz : z = ⟨B.root, .pending⟩ := (Node.mk.injEq ..).mpr ⟨hBz.symm, he.1⟩
        subst hz
        exact ⟨hxz, .single ⟨B, hB, rfl, Or.inl he⟩⟩
      · obtain ⟨h1, h2⟩ := ih hB hBz hTY
        exact ⟨h1, h2.tail ⟨B, hB, hBz, Or.inl he⟩⟩
    · obtain rfl : C = Y := hRoot hC hY (hCy.trans hYr.symm)
      by_cases hYT : C = T
      · subst hYT
        have hy : y = ⟨C.root, .pending⟩ := (Node.mk.injEq ..).mpr ⟨hCy.symm, hyp⟩
        subst hy
        exact ⟨hxz.tail ⟨B, hB, hBz, Or.inr ⟨hyp, C, hC, hCy, hBC⟩⟩, .refl⟩
      · rcases hTY.cases_tail with heq | ⟨Y', hTY', hY'C⟩
        · exact (hYT heq).elim
        obtain rfl : Y' = B := hRoot hY'C.1 hB (Option.some.inj (hY'C.2.2.symm.trans hBC.1))
        obtain ⟨h1, h2⟩ := ih hY'C.1 hBz hTY'
        exact ⟨h1, h2.tail ⟨Y', hB, hBz, Or.inr ⟨hyp, C, hC, hCy, hBC⟩⟩⟩

/-- A refined path from a node of a block to that block's PENDING node is trivial. -/
theorem status_pending_of_extends {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) (hΦ : Goldilocks.Coherent Φ.tree)
    {T : Beacon n} (hT : T ∈ Φ.tree) {s : Status}
    (h : Extends Φ ⟨T.root, s⟩ ⟨T.root, .pending⟩) : s = .pending := by
  rcases h.cases_tail with he | ⟨z, hz, hzT⟩
  · exact (congrArg Node.status he).symm
  obtain ⟨B, hB, hBz, he | ⟨-, C, hC, hCr, hBC⟩⟩ := hzT
  · exact (he.2.2 rfl).elim
  obtain rfl := hRoot hC hT hCr
  obtain ⟨B', hB', hB'r, hTB'⟩ := slot_le_of_extends hRoot hz hT rfl
  obtain rfl := hRoot hB' hB (hB'r.trans hBz.symm)
  have := hΦ.2 B' hB' C hC hBC.1
  omega

/-- **The proposer's and the caster's frames share their blocks above `G`** up to slot `k`: a
caster block above `G` below a proposer block of slot at most `k` is a proposer block with the
same ancestry, and the scores of a shared block above `G` agree. Supplied from inclusion of the
proposer's old tree (`G` its finalized block) or, when the caster finalized a newer block `G`,
from inclusion above `G` and root injectivity across the two frames. -/
structure SharedAbove {n : Nat} (p q : Tally n) (k : Nat) (G : Beacon n) : Prop where
  reflect : ∀ X ∈ q.frame.tree, ∀ Y ∈ p.frame.tree, Y.slot ≤ k → q.frame.Anc G X →
    q.frame.Anc X Y → X ∈ p.frame.tree ∧ p.frame.Anc X Y
  score : ∀ Y ∈ p.frame.tree, Y.slot ≤ k → q.frame.Anc G Y → ∀ s : Status,
    p.heads.score (Extends p.frame ⟨Y.root, s⟩) true =
      q.heads.score (Extends q.frame ⟨Y.root, s⟩) true

/-- Viability of a shared old block above `G` at the caster implies viability at the proposer. -/
abbrev ViableBack {n : Nat} (p q : Tally n) (k : Nat) (G : Beacon n) : Prop :=
  ∀ X ∈ p.frame.tree, X.slot ≤ k → q.frame.Anc G X → X ∈ q.frame.viableHeads →
    X ∈ p.frame.viableHeads

/-- Sharing and viability above a block at or after a checkpoint `c` of the proposer's walk, above
which viability passes back. -/
theorem shared_viableBack_above {n k : Nat} {p q : Tally n} {G : Beacon n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) p.frame.tree) (hShare : SharedAbove p q k G)
    {c : Node} (hViable : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (∃ C ∈ p.frame.tree, C.root = c.root ∧ p.frame.Anc C X) → X ∈ q.frame.viableHeads →
      X ∈ p.frame.viableHeads)
    {C : Beacon n} (hC : C ∈ q.frame.tree) (hGC : q.frame.Anc G C) {i : Status}
    (hcC : Extends p.frame c ⟨C.root, i⟩) : SharedAbove p q k C ∧ ViableBack p q k C := by
  refine ⟨⟨fun X hX Y hY hYs h => hShare.reflect X hX Y hY hYs (hGC.trans h),
    fun Y hY hYs h => hShare.score Y hY hYs (hGC.trans h)⟩, fun X hX hXs hCX hXv => ?_⟩
  obtain ⟨hCp, hCXp⟩ := hShare.reflect C hC X hX hXs hGC hCX
  obtain ⟨A, hA, hAr⟩ := root_of_extends_left ⟨C, hCp, rfl⟩ hcC
  exact hViable X hX hXs ⟨A, hA, hAr, (anc_of_nodes hRoot hA hAr hCp rfl hcC).trans hCXp⟩ hXv

open Classical in
/-- Frame inclusion and root agreement give shared ancestry and scores at the replay floor. -/
theorem deadline_shared_above {n k : Nat} {p q : Tally n}
    (hp : Goldilocks.FrameOK p.frame) (hq : Goldilocks.FrameOK q.frame)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree)
    (hRoot : q.frame.F ∈ p.frame.tree → ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree,
      X.root = Y.root → X = Y)
    (hScore : ∀ Y ∈ p.frame.tree, Y.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ st : Status,
        p.heads.score (Extends p.frame ⟨Y.root, st⟩) true =
          q.heads.score (Extends q.frame ⟨Y.root, st⟩) true) :
    SharedAbove p q k (if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F) := by
  by_cases hm : q.frame.F ∈ p.frame.tree ∧ q.frame.F ≠ p.frame.F
  · obtain ⟨hF, hNe⟩ := hm
    rw [ite_eq_left hF]
    have hFT := (Goldilocks.Anc.slot_le hp.coherent (hp.rooted.2 _ hF)).2 hNe.symm
    have reflect {X Y : Beacon n} (hGX : q.frame.Anc q.frame.F X)
        (hY : Y ∈ p.frame.tree) (hXY : q.frame.Anc X Y) :=
      reflect_of_root_inj hq.coherent hp.rooted.2 (hRoot hF) hFT hGX hY hXY
    exact ⟨fun _ _ _ hY _ hGX hXY => reflect hGX hY hXY,
      fun _ hY hYs hGY st => hScore _ hY hYs (fun _ => (reflect .refl hY hGY).2)
        (fun h => (h hF).elim) st⟩
  · have hAll (X) (hX : X ∈ p.frame.tree) (hXs : X.slot ≤ k) :=
      hSub X hX hXs fun hF => by
        rw [show q.frame.F = p.frame.F from not_not.mp (not_and.mp hm hF)]
        exact hp.rooted.2 X hX
    have hFloor : (if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F) = p.frame.F := by
      split
      · rename_i hF
        exact not_not.mp (not_and.mp hm hF)
      · rfl
    rw [hFloor]
    refine ⟨fun X _ Y hY hYs hGX hXY => ?_,
      fun Y hY hYs hGY st => hScore Y hY hYs ?_ (fun _ => hGY) st⟩
    · exact between_shared hp.coherent hq.coherent hp.rooted.2 hAll hp.rooted.1 hGX hY hYs hXY
    · intro hF
      rw [show q.frame.F = p.frame.F from not_not.mp (not_and.mp hm hF)]
      exact hp.rooted.2 Y hY

/-- The walk set of the voter's restricted walk at the cast. -/
abbrev castWalkSet {sp : Goldilocks.AC.ACParams} (A : State sp.n) (q : Tally sp.n) :
    Set (Beacon sp.n) :=
  {B ∈ q.frame.tree | A.targetStamp ⟨B.root, .pending⟩ <
    Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
    ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc B C}

/-- A block below a current-slot block `Q` of the cast frame, itself below a viable head of the
walk set, is in the viable tree of the voter's walk set. -/
theorem castViable_of_anc_current {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} {Q X W : Beacon sp.n} (hX : X ∈ q.frame.tree) (hQ : Q ∈ q.frame.tree)
    (hQt : Q.slot = sp.slot q.time) (hFX : q.frame.Anc q.frame.F X) (hXQ : q.frame.Anc X Q)
    (hWv : W ∈ q.frame.viableHeads) (hWS : W ∈ castWalkSet A q) (hQW : q.frame.Anc Q W) :
    X ∈ q.frame.viableTree (castWalkSet A q) :=
  Goldilocks.Frame.mem_viableTree_iff.mpr
    ⟨⟨hX, Or.inr ⟨Q, hQ, hQt, hXQ⟩⟩, hFX, W, hWS, hWv, hXQ.trans hQW⟩

/-- When the restricted walk set has a viable tree, it is the set used by the recorded voter domain,
for a PENDING node and for every node whose block is in that viable tree (such a node is not a
fallback start node, which is resolved and has its block outside the tree). -/
private theorem cast_domain_of_restricted {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {aq dq} (hQd : q.walkDomain = some (aq, dq))
    (hRoot : Set.InjOn Goldilocks.Block.root q.frame.tree)
    (hNe : (q.frame.viableTree (castWalkSet A q)).Nonempty) {x : Node}
    (hxv : x.status = .pending ∨ ∃ X ∈ q.frame.viableTree (castWalkSet A q), X.root = x.root)
    (hx : dq x) : AC.domain sp A q.frame (castWalkSet A q) x := by
  classical
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj
    ((congrArg Tally.walkDomain (List.cons.inj hA).1).trans hQd))
  have hFrozen := hx.1.resolve_right fun ⟨hr, hp, hn, _⟩ => by
    obtain ⟨X, hXv, hXr⟩ := hxv.resolve_left hp
    have hX := (Goldilocks.Frame.viableTree_subset hXv).1
    obtain ⟨hb, hbr⟩ := AC.beacon_spec (sp := sp) (Φ := q.frame) ⟨X, hX, hXr.trans hr⟩
    have hbX := hRoot hb hX (hbr.trans (hr.symm.trans hXr.symm))
    split at hn
    · rename_i h
      simp only [Bool.false_eq_true, false_or] at h
      exact hNe.ne_empty h
    · exact hn (hbX ▸ hXv)
  have hd := hFrozen.1
  split at hd
  · rename_i h
    simp only [Bool.false_eq_true, false_or] at h
    exact (hNe.ne_empty h).elim
  · exact hd

/-- An old viable block of the voter's walk set above `G` is shared, and so is every block above `G`
below it: such a block is in the proposer's viable tree. -/
private theorem viableTree_of_walkSet {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {A : State sp.n} {k : Nat} {G X W : Beacon sp.n}
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hShare : SharedAbove p q k G) (hViable : ViableBack p q k G)
    (hRawS : ∀ X ∈ castWalkSet A q, X.slot ≤ k → q.frame.Anc G X → X ∈ p.frame.tree)
    (hX : X ∈ q.frame.tree) (hGX : q.frame.Anc G X) (hWS : W ∈ castWalkSet A q)
    (hWv : W ∈ q.frame.viableHeads) (hWs : W.slot ≤ k) (hXW : q.frame.Anc X W) :
    X ∈ p.frame.viableTree p.frame.tree := by
  have hGW := hGX.trans hXW
  have hWp := hRawS W hWS hWs hGW
  obtain ⟨hXp, hXWp⟩ := hShare.reflect X hX W hWp hWs hGX hXW
  exact Goldilocks.Frame.mem_viableTree_iff.mpr
    ⟨hXp, hRooted X hXp, W, hWp, hViable W hWp hWs hGW hWv, hXWp⟩

/-- Transfer a resolved rival at a binding edge on the proposal's line. The witness in the
caster's restricted walk is old: a current-slot witness would be the proposal and would
descend through the opposite binding. Only that old witness must be reflected. -/
theorem split_rival_of_subset {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq dp dq} (hPd : p.walkDomain = some (ap, dp)) (hQd : q.walkDomain = some (aq, dq))
    {k : Nat} {G B C Q : Beacon sp.n} {st σ : Status}
    (hΦ : Goldilocks.Coherent q.frame.tree) (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hShare : SharedAbove p q k G) (hViable : ViableBack p q k G)
    (hRawS : ∀ X ∈ castWalkSet A q, X.slot ≤ k → q.frame.Anc G X → X ∈ p.frame.tree)
    (hNe : (q.frame.viableTree (castWalkSet A q)).Nonempty)
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hB : B ∈ q.frame.tree) (hC : C ∈ q.frame.tree) (hBQ : q.frame.Anc G B)
    (hBind : ChildBinds B C st) (hCQ : q.frame.Anc C Q)
    (hσ : σ ≠ st) (hn : σ ≠ .pending) (hd : dq ⟨B.root, σ⟩)
    (hBv : B ∈ q.frame.viableTree (castWalkSet A q))
    (hReady : B ∈ p.frame.tree →
      (B ∈ q.frame.viableHeads ∨ ∃ D ∈ p.frame.tree, ChildBinds B D σ) →
      σ = .full → ReadyPayload B P.holds P.sampled id) : dp ⟨B.root, σ⟩ := by
  obtain ⟨B', hB', hr, hs⟩ := cast_domain_of_restricted hA hQd hΦ.1 hNe
    (.inr ⟨B, hBv, rfl⟩) hd
  have he : B' = B := hΦ.1 (Goldilocks.Frame.viableTree_subset hB').1 hB hr
  subst B'
  rcases hs with he | ⟨-, hcase⟩
  · exact (hn he).elim
  have emit (hBp : B ∈ p.frame.viableTree p.frame.tree)
      (hp : B ∈ p.frame.viableHeads ∨ ∃ D ∈ p.frame.viableTree p.frame.tree, ChildBinds B D σ)
      (hq : B ∈ q.frame.viableHeads ∨ ∃ D ∈ p.frame.tree, ChildBinds B D σ) :
      dp ⟨B.root, σ⟩ :=
    dp_of_domain hP hPd
      ⟨B, hBp, rfl, Or.inr ⟨hReady (Goldilocks.Frame.viableTree_subset hBp) hq, hp⟩⟩
  rcases hcase with hHead | ⟨D, hD, hBD⟩
  · have hBs := Nat.lt_succ_iff.mp (hBind.2.1.trans_le (hSlots C hC))
    have hBS := Goldilocks.Frame.viableTree_subset hB'
    exact emit (viableTree_of_walkSet hRooted hShare hViable hRawS hB hBQ hBS hHead hBs .refl)
      (Or.inl (hViable B (hRawS B hBS hBs hBQ) hBs hBQ hHead)) (Or.inl hHead)
  · obtain ⟨hDS, -, W, hWS, hWv, hDW⟩ := Goldilocks.Frame.mem_viableTree_iff.mp hD
    have hBDa : q.frame.Anc B D := .single ⟨hB, hDS.1, hBD.1⟩
    have hWs := Nat.lt_succ_iff.mp (rival_witness_earlier hΦ hB hC hDS.1 hWS.1
      (fun he => hσ (child_binding_unique (he ▸ hBD) hBind)) hBind.1 hBD.1 hCQ hDW
      hSlots hUnique)
    have hDp := viableTree_of_walkSet hRooted hShare hViable hRawS hDS.1 (hBQ.trans hBDa) hWS hWv
      hWs hDW
    exact emit (viableTree_of_walkSet hRooted hShare hViable hRawS hB hBQ hWS hWv hWs
      (hBDa.trans hDW)) (Or.inr ⟨D, hDp, hBD⟩)
      (Or.inr ⟨D, Goldilocks.Frame.viableTree_subset hDp, hBD⟩)

/-- The EMPTY and gated FULL split premises above the shared floor. The proposer-side anchor
guard is not needed for EMPTY or a reflected FULL child, but is available to the readiness
supplier for a viable FULL head. -/
theorem deadline_splits_of_subset {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq dp dq} (hPd : p.walkDomain = some (ap, dp)) (hQd : q.walkDomain = some (aq, dq))
    {k : Nat} {G Q : Beacon sp.n} (hQ : Q ∈ q.frame.tree) (hQV : Q ∈ q.frame.viableHeads)
    (hTime : sp.slot q.time = Q.slot)
    (hΦ : Goldilocks.Coherent q.frame.tree) (hQRooted : ∀ X ∈ q.frame.tree, q.frame.Anc q.frame.F X)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hShare : SharedAbove p q k G) (hViable : ViableBack p q k G)
    (hRawS : ∀ X ∈ castWalkSet A q, X.slot ≤ k → q.frame.Anc G X → X ∈ p.frame.tree)
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hFresh : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      dq ⟨B.root, .full⟩ → B.slot = k → ReadyPayload B P.holds P.sampled id)
    (hChild : ∀ B D, B ∈ p.frame.tree → D ∈ p.frame.tree → ChildBinds B D .full →
      ReadyPayload B P.holds P.sampled id)
    (hOlderHead : ∀ B C, B ∈ q.frame.viableHeads → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot < k → OlderFullWins q.frame q.heads B →
      ReadyPayload B P.holds P.sampled id) :
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty → q.frame.Anc G B →
      Extends p.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ →
      (B.slot = k ∧ directMajority B (AC.splitCount sp A q.frame (k + 1) false B) ∨
        B.slot < k ∧ OlderFullWins q.frame q.heads B) → dp ⟨B.root, .full⟩) ∧
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .full → q.frame.Anc G B →
      Extends p.frame ap ⟨B.root, .full⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩) := by
  have hQS : Q ∈ castWalkSet A q := ⟨hQ, Or.inr ⟨Q, hQ, hTime.symm, .refl⟩⟩
  have lineV B (hB : B ∈ q.frame.tree) (hBQ : q.frame.Anc B Q) :
      B ∈ q.frame.viableTree (castWalkSet A q) :=
    castViable_of_anc_current hB hQ hTime.symm (hQRooted B hB) hBQ hQV hQS .refl
  have hNe : (q.frame.viableTree (castWalkSet A q)).Nonempty := ⟨Q, lineV Q hQ .refl⟩
  constructor
  · intro B C hB hC hBC hGB hAp hCQ hd hGate
    have hCQ' := anc_of_nodes hΦ.1 hC rfl hQ rfl hCQ
    refine split_rival_of_subset hP hA hPd hQd hΦ hRooted hShare hViable hRawS hNe hSlots hUnique
      hB hC hGB hBC hCQ' (by decide) (by decide) hd (lineV B hB (hCQ'.head ⟨hB, hC, hBC.1⟩))
      fun hBp hWitness _ => ?_
    rcases hGate with ⟨hBs, _⟩ | ⟨hBs, hWin⟩
    · exact hFresh B C hB hC hBC hd hBs
    · rcases hWitness with hHead | ⟨D, hDp, hBD⟩
      · exact hOlderHead B C hHead hC hBC hAp hCQ hd hBs hWin
      · exact hChild B D hBp hDp hBD
  · intro B C hB hC hBC hGB _ hCQ hd
    have hCQ' := anc_of_nodes hΦ.1 hC rfl hQ rfl hCQ
    exact split_rival_of_subset hP hA hPd hQd hΦ hRooted hShare hViable hRawS hNe hSlots hUnique
      hB hC hGB hBC hCQ' (by decide) (by decide) hd (lineV B hB (hCQ'.head ⟨hB, hC, hBC.1⟩)) nofun

/-- A nontrivial path to the proposal's PENDING node ends at its unique binding edge; with
the cast line below the binding parent shared, the path reaches it in the smaller frame. -/
private theorem extends_proposer_tip_of_line {n : Nat} {Φ Ψ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Ψ.tree) {B Q : Beacon n} {st : Status}
    (hB : B ∈ Ψ.tree) (hQ : Q ∈ Ψ.tree) (hBind : ChildBinds B Q st)
    {x : Node} (hLineB : ∀ X ∈ Ψ.tree, ∀ i, Extends Ψ x ⟨X.root, i⟩ → Ψ.Anc X B → X ∈ Φ.tree)
    (hX : x ≠ ⟨Q.root, .pending⟩) (hx : Extends Ψ x ⟨Q.root, .pending⟩) :
    Extends Φ x ⟨B.root, st⟩ := by
  rcases hx.cases_tail with he | ⟨z, hxz, hzQ⟩
  · exact (hX he.symm).elim
  obtain ⟨D, hD, hDz, hs | ⟨_, C, hC, hCr, hDC⟩⟩ := hzQ
  · exact (hs.2.2 rfl).elim
  have hCQ : C = Q := hRoot hC hQ hCr
  subst C
  have hDB : D = B := hRoot hD hB (Option.some.inj (hDC.1.symm.trans hBind.1))
  subst D
  have hst := child_binding_unique hDC hBind
  have hz : z = ⟨B.root, st⟩ := (Node.mk.injEq ..).mpr ⟨hDz.symm, hst⟩
  exact extends_reflect_of_line hRoot hB hLineB (hz ▸ hxz)

/-- **The setting of a deadline replay** at slot `k + 1`: the recorded walks of the proposer (tally
`p` on `P`) and of the caster (tally `q` on `A`), whose frame holds the viable proposal `Q`. The two
frames share their old blocks above `G` (`SharedAbove`, `ViableBack`), and an old block of the
voter's walk set above `G` is a proposer block. -/
private structure Replay {sp : Goldilocks.AC.ACParams} (p q : Tally sp.n) (P A : State sp.n)
    (ap aq : Node) (dp dq : Node → Prop) (k : Nat) (G Q : Beacon sp.n) : Prop where
  proposer : WalkInput sp p true P
  cast : WalkInput sp q false A
  proposerDomain : p.walkDomain = some (ap, dp)
  castDomain : q.walkDomain = some (aq, dq)
  proposerFrame : Goldilocks.FrameOK p.frame
  castFrame : Goldilocks.FrameOK q.frame
  proposerSlot : sp.slot p.time = k + 1
  castSlot : sp.slot q.time = k + 1
  mem : Q ∈ q.frame.tree
  slot : Q.slot = k + 1
  viable : Q ∈ q.frame.viableHeads
  slots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1
  unique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q
  card : p.heads.participants.card = q.heads.participants.card
  share : SharedAbove p q k G
  viableBack : ViableBack p q k G
  walkSet : ∀ X ∈ castWalkSet A q, X.slot ≤ k → q.frame.Anc G X → X ∈ p.frame.tree

section Replay

variable {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n} {P A : State sp.n} {ap aq : Node}
  {dp dq : Node → Prop} {k : Nat} {G Q : Beacon sp.n}

/-- The proposal is in the walk set, with every block below it. -/
private theorem Replay.mem_walkSet (h : Replay p q P A ap aq dp dq k G Q) {B : Beacon sp.n}
    (hB : B ∈ q.frame.tree) (hBQ : q.frame.Anc B Q) : B ∈ castWalkSet A q :=
  ⟨hB, Or.inr ⟨Q, h.mem, h.slot.trans h.castSlot.symm, hBQ⟩⟩

/-- A block below the proposal is in the viable tree of the walk set. -/
private theorem Replay.mem_viableTree (h : Replay p q P A ap aq dp dq k G Q) {B : Beacon sp.n}
    (hB : B ∈ q.frame.tree) (hBQ : q.frame.Anc B Q) :
    B ∈ q.frame.viableTree (castWalkSet A q) :=
  Goldilocks.Frame.mem_viableTree_iff.mpr ⟨h.mem_walkSet hB hBQ, h.castFrame.rooted.2 B hB,
    Q, h.mem_walkSet h.mem .refl, h.viable, hBQ⟩

private theorem Replay.nonempty (h : Replay p q P A ap aq dp dq k G Q) :
    (q.frame.viableTree (castWalkSet A q)).Nonempty := ⟨Q, h.mem_viableTree h.mem .refl⟩

/-- **A rival in the restricted voter domain is an old block in the proposer domain.** Its viable
witness is in the voter's walk set and old, hence shared; the rival sits between the shared parent
and that witness, hence is shared too, and the witness's viability transfers. -/
private theorem Replay.rival (h : Replay p q P A ap aq dp dq k G Q) {B C D : Beacon sp.n}
    (hB : B ∈ q.frame.tree) (hC : C ∈ q.frame.tree) (hD : D ∈ q.frame.tree) (hne : D ≠ C)
    (hBC : C.parent = some B.root) (hBD : D.parent = some B.root) (hCQ : q.frame.Anc C Q)
    (hGB : q.frame.Anc G B) (hDom : dq ⟨D.root, .pending⟩) :
    D.slot ≤ k ∧ D ∈ p.frame.tree ∧ dp ⟨D.root, .pending⟩ := by
  have hΦ := h.castFrame.coherent
  obtain ⟨D', hD', hr, -⟩ :=
    cast_domain_of_restricted h.cast h.castDomain hΦ.1 h.nonempty (.inl rfl) hDom
  obtain rfl := hΦ.1 (Goldilocks.Frame.viableTree_subset hD').1 hD hr
  obtain ⟨-, -, W, hWS, hWv, hDW⟩ := Goldilocks.Frame.mem_viableTree_iff.mp hD'
  have hWs := Nat.lt_succ_iff.mp
    (rival_witness_earlier hΦ hB hC hD hWS.1 hne hBC hBD hCQ hDW h.slots h.unique)
  have hT := viableTree_of_walkSet h.proposerFrame.rooted.2 h.share h.viableBack h.walkSet hD
    (hGB.tail ⟨hB, hD, hBD⟩) hWS hWv hWs hDW
  exact ⟨(Goldilocks.Anc.slot_le hΦ hDW).1.trans hWs, Goldilocks.Frame.viableTree_subset hT,
    dp_of_domain h.proposer h.proposerDomain ⟨D', hT, rfl, Or.inl rfl⟩⟩

/-- **A line edge of the cast wins its comparison.** An edge to an old child replays the proposer's
comparison: the scores agree, and a rival in the voter's domain is one in the proposer's. At the
final edge to the proposal, an older rival that passes the gate would have moved the proposer past
its tip. -/
private theorem Replay.child_best (h : Replay p q P A ap aq dp dq k G Q) {B C : Beacon sp.n}
    {st : Status} (hB : B ∈ q.frame.tree) (hC : C ∈ q.frame.tree) (hBp : B ∈ p.frame.tree)
    (hBind : ChildBinds B C st) (hGB : q.frame.Anc G B) (hCQ : q.frame.Anc C Q)
    (hPrefix : Extends p.frame ap ⟨B.root, st⟩)
    (hOld : C.slot ≤ k →
      Extends p.frame ⟨C.root, .pending⟩ (AC.walk sp P p.frame p.time true).2.1)
    (hFinal : C.slot = k + 1 → B ∈ q.frame.viableHeads ∧
      (AC.walk sp P p.frame p.time true).2.1 = ⟨B.root, st⟩)
    (hDom : dq ⟨C.root, .pending⟩) :
    let score (D : Beacon sp.n) := q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true
    let gate (D : Beacon sp.n) := B ∉ q.frame.viableHeads ∨ D.slot = k + 1 ∨
      q.heads.participants.card < 2 * score D
    (dq ⟨C.root, .pending⟩ ∧ gate C) ∧
      ∀ D ∈ q.frame.tree, ChildBinds B D st → dq ⟨D.root, .pending⟩ → gate D →
        score D < score C ∨ (score D = score C ∧ C.root ≤ D.root) := by
  have hF := h.proposerFrame.rooted.1
  have hRoot := h.proposerFrame.coherent.1
  have hScore {D : Beacon sp.n} (hD : D ∈ q.frame.tree) (hDp : D ∈ p.frame.tree)
      (hDs : D.slot ≤ k) (hBD : ChildBinds B D st) :=
    h.share.score D hDp hDs (hGB.tail ⟨hB, hD, hBD.1⟩) .pending
  rcases (h.slots C hC).lt_or_eq with hCs | hCs
  swap
  · obtain rfl := h.unique C hC hCs
    obtain ⟨hBV, hTip⟩ := hFinal hCs
    refine proposal_child_best_of_old_ineligible hCs h.slots h.unique hDom
      fun D hD hDs hBD hDdom => ?_
    obtain ⟨hDs', hDp, hDdom'⟩ := h.rival hB hC hD (fun he => hDs.ne (he ▸ hCs)) hBind.1 hBD.1
      hCQ hGB hDdom
    exact old_child_gate_false_of_proposer_tip h.proposer h.proposerFrame.finite hRoot hF
      h.proposerDomain hBp hDp (congrArg Node.root hTip) (by rw [hTip]; exact hBD) hDdom'
      (fun _ => hBV) hDs h.card.symm (hScore hD hDp hDs' hBD).symm
  have hCs := Nat.lt_succ_iff.mp hCs
  have hBV := h.viableBack B hBp (hBind.2.1.le.trans hCs) hGB
  have hCp := h.walkSet C (h.mem_walkSet hC hCQ) hCs (hGB.tail ⟨hB, hC, hBind.1⟩)
  obtain ⟨-, ⟨-, hGate⟩, hBest⟩ := proposer_edge_best h.proposer h.proposerDomain hRoot hF hBp hCp
    hBind hPrefix (hOld hCs)
  dsimp only at hGate ⊢
  rw [h.proposerSlot] at hGate
  rw [← h.card, ← hScore hC hCp hCs hBind]
  refine ⟨⟨hDom, hGate.imp_left (· ∘ hBV)⟩, fun D hD hBD hDdom _ => ?_⟩
  by_cases hDC : D = C
  · subst D
    exact Or.inr ⟨(hScore hC hCp hCs hBind).symm, le_rfl⟩
  obtain ⟨hDs, hDp, hDdom'⟩ := h.rival hB hC hD hDC hBind.1 hBD.1 hCQ hGB hDdom
  rw [← hScore hD hDp hDs hBD]
  by_cases hGate' : B ∉ p.frame.viableHeads ∨ D.slot = sp.slot p.time ∨
      p.heads.participants.card < 2 * p.heads.score (Extends p.frame ⟨D.root, .pending⟩) true
  · exact hBest D hDp hBD hDdom' hGate'
  -- a rival that fails the proposer's gate loses to the line child's majority there
  simp only [not_or, not_not, not_lt] at hGate'
  obtain ⟨hBv, -, hDm⟩ := hGate'
  have hCm := (hGate.resolve_left (not_not.mpr hBv)).resolve_left (by omega)
  exact Or.inl (by omega)

/-- **The recorded cast walk reaches the proposal from a checkpoint.** The cast walk reaches the
checkpoint `c`, which lies after the proposer's anchor and above `G`; each older split after it
replays from the two domains and the shared scores, and each child by `Replay.child_best`. -/
private theorem Replay.walk_eq_pending (h : Replay p q P A ap aq dp dq k G Q)
    (hCastBound : BoundTree q.frame.tree)
    (hLocks : CastLiveBelow A q ⟨Q.root, .pending⟩)
    (hProposal : AC.uniqueProposal sp A q.frame (sp.slot q.time) Q)
    (hReady : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id)
    {c : Node} (hPrefixEnd : ∀ B ∈ q.frame.tree, c.root = B.root → c.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) B q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = c.status)
    (hcQ : Extends q.frame c ⟨Q.root, .pending⟩)
    (hcReach : Extends q.frame c (AC.walk sp A q.frame q.time false).2.1)
    (hcG : ∀ Z ∈ q.frame.tree, ∀ i, Extends q.frame c ⟨Z.root, i⟩ → q.frame.Anc G Z)
    (hcP : Extends p.frame ap c)
    {R : Beacon sp.n} {u : Status} (hR : R ∈ q.frame.tree) (hRp : R ∈ p.frame.tree)
    (hRV : R ∈ q.frame.viableHeads) (hBindQ : ChildBinds R Q u)
    (hTip : (AC.walk sp P p.frame p.time true).2.1 = ⟨R.root, u⟩)
    (hSplitF : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame c ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot = k →
      directMajority B (AC.splitCount sp A q.frame (k + 1) false B) → dp ⟨B.root, .full⟩)
    (hSplitOlder : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame c ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot < k → OlderFullWins q.frame q.heads B →
      ReadyPayload B P.holds P.sampled id)
    (hSplitE : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .full →
      Extends p.frame c ⟨B.root, .full⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩)
    (hFrozenPtc : ∀ w t, (w, t) ∈ A.ptc → w.slot = k →
      t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts w)
    (hLivePtc : ∀ w t, (w, t) ∈ P.ptc → w.slot = k → A.ptc.counts w) :
    (AC.walk sp A q.frame q.time false).2.1 = ⟨Q.root, .pending⟩ := by
  have hΦ := h.castFrame.coherent
  have hRoot := h.proposerFrame.coherent.1
  have hFp := h.proposerFrame.rooted.1
  have hPFin := h.proposerFrame.finite
  have hpDom : (AC.walk sp P p.frame p.time true).1.tallies.head?.bind Tally.walkDomain =
      some (ap, dp) := by rw [show _ = _ from h.proposer]; exact h.proposerDomain
  have hqDom : (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (aq, dq) := by rw [show _ = _ from h.cast]; exact h.castDomain
  have hAnchored {C : Beacon sp.n} (hC : C ∈ q.frame.tree) (st : Status) :
      Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨C.root, st⟩ :=
    anchored_of_bound h.castFrame.rooted.2 hCastBound ⟨C, hC, rfl⟩
  have hDomain {C : Beacon sp.n} (hC : C ∈ q.frame.tree)
      {st : Status} (hCQ : Extends q.frame ⟨C.root, st⟩ ⟨Q.root, .pending⟩) : dq ⟨C.root, st⟩ :=
    cast_domain_of_proposal_line h.cast h.castDomain h.castFrame.finite hΦ.1 h.castFrame.rooted.1
      hProposal hReady h.viable _ (hAnchored hC st) hCQ
  have hRs := Nat.lt_succ_iff.mp (hBindQ.2.1.trans_eq h.slot)
  -- the cast line below the proposal, above `G`, is shared
  have hLine {X Y : Beacon sp.n} (hX : X ∈ q.frame.tree) (hGX : q.frame.Anc G X)
      (hXY : q.frame.Anc X Y) (hYQ : q.frame.Anc Y Q) (hYs : Y.slot ≤ k) : X ∈ p.frame.tree :=
    h.walkSet X (h.mem_walkSet hX (hXY.trans hYQ)) ((Goldilocks.Anc.slot_le hΦ hXY).1.trans hYs) hGX
  have hFinalStatus (hne : ap ≠ ⟨R.root, u⟩) :
      chooseStatus p.frame ap (k + 1) R p.heads (AC.splitCount sp P p.frame (k + 1) true R)
        dp P.holds id = u := by
    obtain ⟨S, hS, _, hSr, hStatus⟩ := proposer_walk_tip_status sp P p.frame p.time hRoot hFp
      h.proposer h.proposerDomain
    dsimp only at hSr hStatus
    rw [hTip] at hSr hStatus
    obtain rfl : S = R := hRoot hS hRp hSr.symm
    rw [← h.proposerSlot]
    refine (hStatus.resolve_left fun ⟨hS', _, hu⟩ => hne ?_).symm
    obtain ⟨_, hr⟩ := AC.beacon_spec (sp := sp) (Φ := p.frame)
      (root_of_extends_left ⟨S, hRp, rfl⟩ (hTip ▸ recorded_anchor_extends hFp hpDom))
    exact (Node.mk.injEq ..).mpr ⟨hr.symm.trans (congrArg Goldilocks.Block.root hS').symm, hu.symm⟩
  refine walk_eq_pending_of_checkpoint h.castFrame.finite hΦ.1 h.castFrame.rooted.1 h.mem
    (h.slot.trans h.castSlot.symm) (by simpa only [h.slot] using h.slots) ?_ (fun _ => c)
    (fun _ _ _ => ⟨hcQ, hcReach⟩) ?_
  · intro a d hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans hqDom))
    exact walk_anchor_below_live h.cast h.castDomain (hAnchored h.mem _) hLocks
  intro a d hd B C st hB hC hBind _ hCheckpoint hCQ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans hqDom))
  rw [← (walk_head_eq h.cast h.castDomain).1, h.slot]
  have hCQa := anc_of_nodes hΦ.1 hC rfl h.mem rfl hCQ
  have hBQa : q.frame.Anc B Q := hCQa.head ⟨hB, hC, hBind.1⟩
  have hBs := Nat.lt_succ_iff.mp (hBind.2.1.trans_le (h.slots C hC))
  have hBfl := hcG B hB st hCheckpoint
  have hCfl : q.frame.Anc G C := hBfl.tail ⟨hB, hC, hBind.1⟩
  have hBp := hLine hB hBfl .refl hBQa hBs
  have hPrefixC : Extends p.frame c ⟨B.root, st⟩ := extends_reflect_of_line hΦ.1 hB
    (fun X hX i hx hXB => hLine hX (hcG X hX i hx) hXB hBQa hBs) hCheckpoint
  have hPrefixP := hcP.trans hPrefixC
  have hResolved : st ≠ .pending := by
    rintro rfl
    exact hBind.2.2
  -- the proposer's walk passes an old child of the line, and stops at the proposal's parent
  have hOld (hCs : C.slot ≤ k) :
      Extends p.frame ⟨C.root, .pending⟩ (AC.walk sp P p.frame p.time true).2.1 := by
    rw [hTip]
    refine extends_proposer_tip_of_line hΦ.1 hR h.mem hBindQ (fun X hX i hCX hXR => ?_)
      (fun he => ?_) hCQ
    · exact hLine hX (hCfl.trans (anc_of_nodes hΦ.1 hC rfl hX rfl hCX)) hXR
        (.single ⟨hR, h.mem, hBindQ.1⟩) hRs
    · have := congrArg Goldilocks.Block.slot (hΦ.1 hC h.mem (congrArg Node.root he))
      have := h.slot
      omega
  have hFinal (hCs : C.slot = k + 1) : B = R ∧ st = u := by
    obtain rfl := h.unique C hC hCs
    obtain rfl := hΦ.1 hB hR (Option.some.inj (hBind.1.symm.trans hBindQ.1))
    exact ⟨rfl, child_binding_unique hBind hBindQ⟩
  refine ⟨fun _ => ?_, h.child_best hB hC hBp hBind hBfl hCQa hPrefixP hOld
    (fun hCs => by obtain ⟨rfl, rfl⟩ := hFinal hCs; exact ⟨hRV, hTip⟩) (hDomain hC hCQ)⟩
  by_cases he : ap = ⟨B.root, st⟩
  · obtain rfl : c = ⟨B.root, st⟩ := extends_antisymm hPFin hRoot hPrefixC (he ▸ hcP)
    rw [← h.castSlot]
    exact hPrefixEnd B hB rfl hResolved
  have hChosen : chooseStatus p.frame ap (k + 1) B p.heads
      (AC.splitCount sp P p.frame (k + 1) true B) dp P.holds id = st := by
    rcases (h.slots C hC).lt_or_eq with hCs | hCs
    · have hCs := Nat.lt_succ_iff.mp hCs
      rw [← h.proposerSlot]
      exact (proposer_edge_best h.proposer h.proposerDomain hRoot hFp hBp
        (hLine hC hCfl .refl hCQa hCs) hBind hPrefixP (hOld hCs)).1 he
    · obtain ⟨rfl, rfl⟩ := hFinal hCs
      exact hFinalStatus he
  have hPath : Extends q.frame ⟨B.root, st⟩ ⟨Q.root, .pending⟩ :=
    hCQ.head ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hBind⟩⟩
  have hPHeld (hd : dp ⟨B.root, .full⟩) : FullHeld P.holds id B := by
    obtain ⟨D, hD, hDr, hr⟩ := (proposer_tally_domain sp P p.frame p.time h.proposer).2 ap dp
      h.proposerDomain _ hd
    obtain rfl := hRoot hD.1 hBp hDr
    obtain ⟨E, hHeld, hBinds, -⟩ := (hr.resolve_left nofun).1 rfl
    exact ⟨E, hHeld, hBinds⟩
  have hFullBound (hFresh : B.slot = k) : AC.fullBound sp A q.frame (k + 1) B ↔ st = .full := by
    have hCs : C.slot = k + 1 := by have := hBind.2.1; have := h.slots C hC; omega
    obtain rfl := h.unique C hC hCs
    refine ⟨fun ⟨D, hD, hBD⟩ => ?_, fun he => ⟨C, h.castSlot ▸ hProposal, he ▸ hBind⟩⟩
    exact child_binding_unique hBind (h.unique D hD.1 hD.2.1 ▸ hBD)
  have hPtc (hFresh : B.slot = k) := splitCount_toward_binding sp P A p.frame q.frame (k + 1) B
    (hFresh.symm ▸ hFrozenPtc) (hFresh.symm ▸ hLivePtc)
  refine split_replay hBs hResolved hChosen (hDomain hB hPath) (fun he hd hcase => ?_)
    (fun he => hSplitE B C hB hC (he ▸ hBind) (he ▸ hPrefixC) hCQ) (fun he => ?_) hPHeld
    (h.share.score B hBp hBs hBfl) (fun hFresh => ?_) h.card
    (fun hFresh he => (hPtc hFresh).1 ((hFullBound hFresh).mpr he))
    (fun hFresh he => (hPtc hFresh).2 fun hb => by cases he.symm.trans ((hFullBound hFresh).mp hb))
  · subst he
    rcases hcase with ⟨hs, hm⟩ | ⟨hs, hw⟩
    · exact hSplitF B C hB hC hBind hPrefixC hCQ hd hs hm
    -- an older FULL rival of an EMPTY split is in the proposer's domain, from its readiness
    · exact split_rival_of_subset h.proposer h.cast h.proposerDomain h.castDomain hΦ
        h.proposerFrame.rooted.2 h.share h.viableBack h.walkSet h.nonempty h.slots h.unique hB hC
        hBfl hBind hCQa (by decide) (by decide) hd (h.mem_viableTree hB hBQa)
        fun _ _ _ => hSplitOlder B C hB hC hBind hPrefixC hCQ hd hs hw
  · obtain ⟨E, hHeld, hBinds, -⟩ := hReady B hB (he ▸ hPath)
    exact ⟨E, hHeld, hBinds⟩
  -- a fresh split has no HEAD support on either side
  · rw [← h.share.score B hBp hBs hBfl, ← h.share.score B hBp hBs hBfl]
    classical
    unfold Declaration.score
    congr 1
    ext v
    simp only [Finset.mem_filter]
    split
    · rfl
    · refine and_congr_right fun _ => iff_of_false ?_ ?_ <;> rintro ⟨a, -, hs, hpath⟩ <;>
        exact proposer_fresh_support_off_split h.proposer h.proposerSlot hPFin hRoot hBp hFresh
          (by decide) hs hpath

end Replay

/-- **The deadline replay result, the split inputs read on the proposer's line**, with the FULL and
EMPTY rival transports guarded by the proposer's walk from a checkpoint `c` (`Extends p.frame c`)
instead of the caster's frame, so that they also reach splits above a finalized block of the caster
newer than the proposer's. The checkpoint is any node of the proposer's walk from its anchor on: the
viability of shared blocks is needed only above it, and the caster's walk must reach it. -/
abbrev DeadlineReplaySubsetFor {sp : Goldilocks.AC.ACParams} (P A : State sp.n) (k : Nat)
    (p q : Tally sp.n) (Q : Beacon sp.n) (h : HeadVote sp.n) (post : State sp.n) : Prop :=
  ∃ ap aq dp dq, WalkInput sp q false A ∧
    p.walkDomain = some (ap, dp) ∧ q.walkDomain = some (aq, dq) ∧ A.ptc ⊆ post.ptc ∧
    ∀ c : Node, Extends p.frame ap c →
    Extends p.frame c (AC.walk sp P p.frame p.time true).2.1 →
    (∀ X ∈ p.frame.tree, X.slot ≤ k → (∃ C ∈ p.frame.tree, C.root = c.root ∧ p.frame.Anc C X) →
      X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) →
    (Q ∈ q.frame.viableHeads →
    CastLiveBelow A q ⟨Q.root, .pending⟩ →
    (∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ c →
      chooseStatus q.frame aq (sp.slot q.time) B q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = st) →
    (∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ c →
      let score (D : Beacon sp.n) := q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true
      (B ∉ q.frame.viableHeads ∨ C.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score C) ∧
      ∀ D ∈ q.frame.tree, ChildBinds B D st → D ≠ C → score D < score C) →
    (∀ B ∈ q.frame.tree, c.root = B.root → c.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) B q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = c.status) →
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame c ⟨B.root, .empty⟩ →
      Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ → dq ⟨B.root, .full⟩ →
      B.slot = k → directMajority B (AC.splitCount sp A q.frame (k + 1) false B) →
      dp ⟨B.root, .full⟩) →
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends p.frame c ⟨B.root, .empty⟩ →
      Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ → dq ⟨B.root, .full⟩ →
      B.slot < k → OlderFullWins q.frame q.heads B → ReadyPayload B P.holds P.sampled id) →
    (∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .full →
      Extends p.frame c ⟨B.root, .full⟩ →
      Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩) →
    (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
      t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) →
    (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v) →
    (AC.walk sp A q.frame q.time false).2.1 = ⟨Q.root, .pending⟩ ∧
    h.target = ⟨Q.root, .pending⟩)

/-- **The deadline replay, the proposer's old tree included in the caster's above both finalized
blocks.** Tree inclusion and the freeze condition on the caster's extra old blocks replace tree
equality. When the caster finalized a block newer than the proposer's (it is in the proposer's
tree), inclusion and the freeze condition are needed only above it, the two frames must agree on
roots, and the replay starts there. Viability is needed only from the caster to the proposer, for
blocks at or above a checkpoint of the proposer's walk that the caster's walk reaches, and for the
proposal's parent at the caster. The checkpoint is the proposer's anchor where the certificates of
both stores agree. In a run that starts above a finality height it is the start, if that is higher:
at exactly the start's height two stores may justify different blocks, so viability is compared only
above it. And an older split whose parent is viable at the proposer alone needs the caster's FULL
majority or a larger EMPTY score. -/
theorem deadline_walk_of_proposer_replay_of_subset {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {i j k : Nat} {y : V} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hQs : Q.slot = k + 1) {p q : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i) (hpk : p.kind = .proposer)
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hMem : Q ∈ q.frame.tree)
    {A : State (Family.params (Reads.atCut r y j)).n}
    (hCast : let sp := Family.params (Reads.atCut r y j)
      WalkInput sp q false A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
        sp.slot q.time = Q.slot ∧ AC.uniqueProposal sp A q.frame Q.slot Q ∧
        A.ptc ⊆ (Reads.atCut r y (j + 1)).node.ac.ptc ∧
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) ∧
        ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload B A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hFrameP : Goldilocks.FrameOK p.frame) (hFrameQ : Goldilocks.FrameOK q.frame)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree)
    (hExtra : ∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
      (∀ A, WalkInput (Family.params (Reads.atCut r y j)) q false A →
        (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
          (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1))
          ≤ A.targetStamp ⟨X.root, .pending⟩) ∧
      ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C)
    (hRootPQ : q.frame.F ∈ p.frame.tree →
      ∀ X ∈ p.frame.tree, ∀ Y ∈ q.frame.tree, X.root = Y.root → X = Y)
    (hParentV : ∀ R ∈ q.frame.tree, Q.parent = some R.root → R ∈ q.frame.viableHeads)
    (hCard : p.heads.participants.card = q.heads.participants.card)
    (hScore : ∀ Y ∈ p.frame.tree, Y.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ s : Status,
        p.heads.score (Extends p.frame ⟨Y.root, s⟩) true =
          q.heads.score (Extends q.frame ⟨Y.root, s⟩) true)
    {R : Beacon (Fintype.card V)} {u : Status} (hR : R ∈ q.frame.tree) (hBind : ChildBinds R Q u)
    (hResolved : (AC.walk (Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
      (∀ R ∈ p.frame.tree, ChildBinds R Q .empty → R ∈ p.frame.viableHeads ∨
        ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) :
    DeadlineReplaySubsetFor (sp := Family.params (Reads.atCut r y j))
      (eraseState (proposalRead ep r i (r.2.key Q.proposer)
        (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) A k p q Q h (Reads.atCut r y (j + 1)).node.ac := by
  classical
  let sp := Family.params (Reads.atCut r y j)
  let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
    (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
  have hCastBound := deadline_cast_frame_bound hq hh
  have hP : WalkInput sp p true P := proposed_read_walkInput r hQs hQ.1 hp hpk
  obtain ⟨-, hpFrame, hpTime, -, hPar, -⟩ := proposed_read_walk r hQs hQ.1 hp hpk
  have hpSlot : sp.slot p.time = k + 1 := hpTime ▸ slot_at_start r _ (k + 1)
  have hpSlots := deadline_proposer_frame_slot_le hv hQs hQ.1 hp hpk
  have hΦ := hFrameQ.coherent
  have hΨ := hFrameP.coherent
  obtain ⟨hA, ⟨self, e, he, hem⟩, hTime, hProposal, hPtc, hKeep, hReady⟩ := hCast
  have hTimeQ : sp.slot q.time = k + 1 := hTime.trans hQs
  have hRawS : ∀ X ∈ castWalkSet A q, X.slot ≤ k →
      (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) → X ∈ p.frame.tree := by
    intro X hXS hXs hXf
    by_contra hXp
    obtain ⟨hstamp, hdesc⟩ := hExtra X hXS.1 hXs hXp hXf
    rcases hXS.2 with hlt | ⟨C, hC, hCs, hXC⟩
    · exact (not_lt_of_ge (hstamp A hA hKeep)) (hTimeQ ▸ hlt)
    · exact hdesc C hC (hCs.trans hTimeQ) hXC
  have hRs : R.slot ≤ k := Nat.lt_succ_iff.mp (hBind.2.1.trans_eq hQs)
  -- the proposal's parent is the proposer's walk tip, a block of its frame
  have hRp : R ∈ p.frame.tree := by
    by_cases hF : q.frame.F ∈ p.frame.tree
    · exact hRawS R ⟨hR, Or.inr ⟨Q, hMem, hTime.symm, .single ⟨hR, hMem, hBind.1⟩⟩⟩ hRs
        fun h => (h hF).elim
    have hParent : Q.parent = some (AC.walk sp P p.frame p.time true).2.2.head.root := by
      simpa only [hpTime, hpFrame] using hPar
    obtain ⟨a, d, hd⟩ := recorded_domain_exists hP
    obtain ⟨S, hS, hHead, -, -⟩ := proposer_walk_tip_status sp P p.frame p.time
      hΨ.1 hFrameP.rooted.1 hP hd
    rw [hHead] at hParent
    obtain rfl : S = R := hΦ.1 (hSub S hS (hpSlots S hS) fun h => (hF h).elim) hR
      (Option.some.inj (hParent.symm.trans hBind.1))
    exact hS
  have hTip : (AC.walk sp P p.frame p.time true).2.1 = ⟨R.root, u⟩ :=
    recorded_proposer_tip_of_binding hQs hQ.1 hp hpk hFrameP hRp hBind
      (hResolved.imp_right fun hEmpty he => hEmpty R hRp (he ▸ hBind))
  obtain ⟨ap, dp, hPd⟩ := recorded_domain_exists hP
  obtain ⟨aq, dq, hQd⟩ := recorded_domain_exists hA
  have hqDom : (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (aq, dq) := by rw [show _ = _ from hA]; exact hQd
  have hProposalQ : AC.uniqueProposal sp A q.frame (sp.slot q.time) Q := hTime.symm ▸ hProposal
  have hReadyQ : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id := fun B hB hp => by
    obtain ⟨E, hHeld, hBinds, t, -, hObs⟩ := hReady B hB hp
    exact ⟨E, hHeld, hBinds, t, hObs⟩
  -- the floor of the replay: the later of the two finalized blocks on the proposer's tree
  let G := if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F
  have hShare : SharedAbove p q k G := deadline_shared_above hFrameP hFrameQ hSub hRootPQ hScore
  refine ⟨ap, aq, dp, dq, hA, hPd, hQd, hPtc,
    fun c₀ hc₀ hAp hViable hQViable hLocks hPrefixStatus hPrefixChild hPrefixEnd
      hSplitF hSplitOlder hSplitE hFrozenPtc hLivePtc => ?_⟩
  change Extends p.frame c₀ (AC.walk sp P p.frame p.time true).2.1 at hAp
  rw [hTip] at hAp
  obtain ⟨A₀, hA₀, hA₀r⟩ : ∃ X ∈ p.frame.tree, X.root = c₀.root :=
    root_of_extends_left ⟨R, hRp, rfl⟩ hAp
  have hAnchored {C : Beacon (Fintype.card V)} (hC : C ∈ q.frame.tree) (st : Status) :
      Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨C.root, st⟩ :=
    anchored_of_bound hFrameQ.rooted.2 hCastBound ⟨C, hC, rfl⟩
  have hAnchor : Extends q.frame aq ⟨Q.root, .pending⟩ :=
    walk_anchor_below_live hA hQd (hAnchored hMem _) hLocks
  have hAnchorReach := recorded_anchor_extends hFrameQ.rooted.1 hqDom
  -- the cast walk reaches the checkpoint once it lies on the proposal's line
  have reach (hL : Extends q.frame c₀ ⟨Q.root, .pending⟩) :
      Extends q.frame c₀ (AC.walk sp A q.frame q.time false).2.1 := by
    rcases extends_total hΦ.1 hL hAnchor with h | h
    · exact h.trans hAnchorReach
    · obtain ⟨B, hB, hBr⟩ := root_of_extends_left ⟨Q, hMem, rfl⟩ hL
      refine walk_through hA hQd hFrameQ.finite hΦ.1 hB hBr.symm h hPrefixStatus ?_
        (hPrefixEnd B hB hBr.symm)
      intro X C st hX hC hBind hCast hCap
      obtain ⟨hGate, hBest⟩ := hPrefixChild X C st hX hC hBind hCast hCap
      exact ⟨⟨cast_domain_of_proposal_line hA hQd hFrameQ.finite hΦ.1 hFrameQ.rooted.1
        hProposalQ hReadyQ hQViable _ (hAnchored hC _) (hCap.trans hL), hGate⟩, hBest⟩
  -- a proposer path to its tip from a node above the caster's finalized block is a caster path
  have lift {Y : Beacon (Fintype.card V)} (hY : Y ∈ p.frame.tree)
      (hAbove : q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) {i : Status}
      (h : Extends p.frame ⟨Y.root, i⟩ ⟨R.root, u⟩) :
      Extends q.frame ⟨Y.root, i⟩ ⟨Q.root, .pending⟩ :=
    ((extends_iff_above_deadline_floor hΨ hΦ hFrameP.rooted.2 hFrameQ.rooted.2 hSub hRootPQ hY
      (hpSlots Y hY) hAbove hRp hRs rfl i).mp h).tail
        ⟨R, hR, rfl, Or.inr ⟨rfl, Q, hMem, rfl, hBind⟩⟩
  -- the replay from a checkpoint `c` above `G`
  have finish (c : Node) (hcQ : Extends q.frame c ⟨Q.root, .pending⟩)
      (hcReach : Extends q.frame c (AC.walk sp A q.frame q.time false).2.1)
      (hcG : ∀ Z ∈ q.frame.tree, ∀ i, Extends q.frame c ⟨Z.root, i⟩ → q.frame.Anc G Z)
      (hcP : Extends p.frame c₀ c)
      (hEnd : ∀ B ∈ q.frame.tree, c.root = B.root → c.status ≠ .pending →
        chooseStatus q.frame aq (sp.slot q.time) B q.heads
          (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = c.status) :
      (AC.walk sp A q.frame q.time false).2.1 = ⟨Q.root, .pending⟩ := by
    -- share from the checkpoint's block on, where viability passes back to the proposer
    obtain ⟨C, hC, hCr⟩ := root_of_extends_left ⟨Q, hMem, rfl⟩ hcQ
    have hGC := hcG C hC c.status (by rw [hCr])
    obtain ⟨hShareC, hViableC⟩ := shared_viableBack_above hΨ.1 hShare hViable hC hGC (i := c.status)
      (by rw [hCr]; exact hcP)
    have h : Replay p q P A ap aq dp dq k C Q :=
      { proposer := hP, cast := hA, proposerDomain := hPd, castDomain := hQd
        proposerFrame := hFrameP, castFrame := hFrameQ, proposerSlot := hpSlot, castSlot := hTimeQ
        mem := hMem, slot := hQs, viable := hQViable
        slots := fun B hB => (cast_frame_slot_le hv hq hh B hB).trans_eq (hs.trans hQs)
        unique := fun D hD hDs => hΦ.1 hD hMem (show (eraseBlock D).root = Q.root from
          congrArg _ (slot_succ_tree_unique r hv hQs hQ.1 hq hh (ht.symm ▸ hQ.2) D hD hDs))
        card := hCard, share := hShareC, viableBack := hViableC
        walkSet := fun X hX hXs hCX => hRawS X hX hXs fun hF =>
          (show G = p.frame.F from ite_eq_right hF) ▸ hGC.trans hCX }
    exact h.walk_eq_pending hCastBound hLocks hProposalQ hReadyQ hEnd hcQ hcReach
      (fun Z hZ i h => anc_of_nodes hΦ.1 hC hCr hZ rfl h) (hc₀.trans hcP) hR hRp
      (hParentV R hR hBind.1) hBind hTip
      (fun B C hB hC hBC h => hSplitF B C hB hC hBC (hcP.trans h))
      (fun B C hB hC hBC h => hSplitOlder B C hB hC hBC (hcP.trans h))
      (fun B C hB hC hBC h => hSplitE B C hB hC hBC (hcP.trans h)) hFrozenPtc hLivePtc
  have hAp' : Extends p.frame ⟨A₀.root, c₀.status⟩ ⟨R.root, u⟩ := by rwa [hA₀r]
  have hWalk : (AC.walk sp A q.frame q.time false).2.1 = ⟨Q.root, .pending⟩ := by
    by_cases hAbove : q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F A₀
    · have hL : Extends q.frame c₀ ⟨Q.root, .pending⟩ := by
        simpa only [hA₀r] using lift hA₀ hAbove hAp'
      refine finish c₀ hL (reach hL) (fun Z hZ i h => ?_) .refl hPrefixEnd
      by_cases hF : q.frame.F ∈ p.frame.tree
      · rw [show G = q.frame.F from ite_eq_left hF]
        exact hFrameQ.rooted.2 Z hZ
      have hSubF X (hX : X ∈ p.frame.tree) (hXs : X.slot ≤ k) := hSub X hX hXs fun h => (hF h).elim
      rw [show G = p.frame.F from ite_eq_right hF]
      exact (anc_transport_of_sub hΨ hSubF (hFrameP.rooted.2 A₀ hA₀) (hpSlots A₀ hA₀)).trans
        (anc_of_nodes hΦ.1 (hSubF A₀ hA₀ (hpSlots A₀ hA₀)) hA₀r hZ rfl h)
    -- the checkpoint is below the caster's newer finalized block `T`: start at `T`'s PENDING node
    obtain ⟨hTp, hA₀T⟩ := Classical.not_imp.mp hAbove
    have hG : G = q.frame.F := ite_eq_left hTp
    have hTR : p.frame.Anc q.frame.F R := (hShare.reflect _ hFrameQ.rooted.1 R hRp hRs
      (hG ▸ .refl) (hFrameQ.rooted.2 R hR)).2
    have hA₀T' := (Goldilocks.Anc.total hΨ (anc_of_nodes hΨ.1 hA₀ hA₀r hRp rfl hAp)
      hTR).resolve_right hA₀T
    obtain ⟨hApT, hTR'⟩ := extends_split_at_pending hΨ.1 hΨ hAp hA₀ hA₀r hA₀T'
      (fun he => hA₀T (he ▸ .refl)) hRp rfl hTR
    have hcQ := lift hTp (fun _ => .refl) hTR'
    refine finish ⟨q.frame.F.root, .pending⟩ hcQ ?_
      (fun Z hZ _ _ => hG ▸ hFrameQ.rooted.2 Z hZ) hApT fun _ _ _ h => absurd rfl h
    rcases extends_total hΦ.1 hcQ hAnchor with h | h
    · exact h.trans hAnchorReach
    obtain ⟨X, hX, hXr⟩ := root_of_extends_left ⟨Q, hMem, rfl⟩ hAnchor
    have h' : Extends q.frame ⟨X.root, aq.status⟩ ⟨q.frame.F.root, .pending⟩ := by
      rw [hXr]; exact h
    obtain rfl := Goldilocks.Anc.antisymm hΦ (anc_of_nodes hΦ.1 hX hXr hFrameQ.rooted.1 rfl h)
      (hFrameQ.rooted.2 X hX)
    have hs := status_pending_of_extends hΦ.1 hΦ hX h'
    rwa [show aq = ⟨q.frame.F.root, .pending⟩ from (Node.mk.injEq ..).mpr ⟨hXr.symm, hs⟩]
      at hAnchorReach
  refine ⟨hWalk, tryHead_target_of_ready_walk hΦ.1 hMem hTime.symm hWalk ?_ he hem⟩
  intro B hB hp
  have hd : q.time = sp.ts (sp.slot q.time) + sp.Δ := by rw [hTime]; exact ht
  exact hd ▸ hReady B hB hp

end Consensus.EpbsGoldilocks

end
