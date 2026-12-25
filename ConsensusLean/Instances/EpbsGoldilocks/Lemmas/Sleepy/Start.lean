module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Where a sleepy proof starts

A run whose honest validators may sleep keeps its votes on one line from any slot at which they are
on one line. A `Start` names such a slot, the block they vote for there, the time from which the
network is synchronous, and a finality height. `StartsAt` says what the proofs use about the time
before the slot: whatever honest validators still act on lies at or below that block. At genesis
there is no earlier time, and `StartsAt` holds of every valid run. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks FGProjection.RunCuts

/-- A slot `slot`, the root of a block, a time `gst` and a finality height. -/
structure Start where
  slot : Nat
  root : Nat
  gst : Time
  height : Nat

/-- The block of the start, whatever its payload. -/
abbrev Start.node (s : Start) : Node := ⟨s.root, .pending⟩

/-- The start of the chain: slot 0, the genesis block, time 0 and height 0. -/
abbrev Start.genesis (ep : EpbsParams) : Start := ⟨0, ep.genesisRoot, 0, 0⟩

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Time `t` is after the slot of the start. At the start of the chain every time is. -/
def Start.Past (s : Start) (r : (epbsSystem ep V).Run) (t : Time) : Prop :=
  s.slot = 0 ∨ 4 * r.1.ΔAC * (s.slot + 1 : Nat) ≤ t

theorem Start.past_iff {s : Start} {r : (epbsSystem ep V).Run} {t : Time} :
    s.Past r t ↔ s.slot = 0 ∨ 4 * r.1.ΔAC * (s.slot + 1 : Nat) ≤ t := Iff.rfl

/-- **What a proof from `s` uses about the time before it.** -/
structure StartsAt (r : (epbsSystem ep V).Run) (s : Start) : Prop where
  gst : s.gst ≤ 4 * r.1.ΔAC * s.slot
  /-- The honest votes of the slot extend the block. -/
  votes : ∀ a j, EmittedAt r a j → a.slot = s.slot → RunExtends r s.node a.target
  /-- An honest validator's lock from an earlier slot that can still be live after the slot is at or
  below the block. -/
  locks : ∀ y j, HonestCut r y j → ∀ l ∈ (Reads.atCut r y j).node.ac.locks, l.slot < s.slot →
    s.slot < l.slot + ep.k → RunExtends r l.target s.node
  /-- An honest finality vote above the height, signed before the next slot, is for a block at or
  below the block. -/
  rows : ∀ y j a, SignAt r y j a → r.2.point.HonestAt y (evtTime r j) → s.height < a.h →
    evtTime r j < 4 * r.1.ΔAC * (s.slot + 1 : Nat) → RunExtends r ⟨a.T, .pending⟩ s.node
  /-- An honest store that justifies nothing above the height finalizes at or below the block. -/
  low : ∀ (hn : 0 < (Model.pubOf r.1).n)
    (st : Goldilocks.Store (sp ep r.1 hn).toParams (Header (Fintype.card V))),
    HonestStore r r.2.horizon st → st.hj ≤ s.height → RunExtends r ⟨st.F.root, .pending⟩ s.node
  /-- The block is above the height. -/
  high : ∀ y j, HonestCut r y j → ∀ X ∈ (Reads.atCut r y j).node.fg.tree, X.root = s.root →
    s.height < ((Reads.atCut r y j).node.fg.σ X.root).h

/-- From time `t₀` through the horizon, the ready honest members of every nonempty selected
committee outnumber the faulty ones. -/
abbrev CommitteeSleepyFrom (r : (epbsSystem ep V).Run) (t₀ : Time) : Prop :=
  ((epbsSystem ep V).pt r).CommitteeSleepyOn
    ((epbsProgress ep V).selected ((epbsSystem ep V).pt r).env ((epbsProgress ep V).ext r))
    (epbsContract ep).params.θ 0 ((epbsSystem ep V).cDur (epbsContract ep) r)
    ((epbsSystem ep V).committeeAheadDur (epbsContract ep) r) t₀ r.2.horizon

/-- **A sleepy run from the start `s`**: clean, never certified by the faulty validators alone, and
from the slot of `s` through the horizon the ready honest validators outnumber the faulty ones,
among all validators and in every nonempty committee. -/
structure SleepyFrom (r : (epbsSystem ep V).Run) (s : Start) : Prop where
  clean : CleanRun r
  fail : FaultyShort r
  start : StartsAt r s
  population : ((epbsSystem ep V).pt r).SleepyOn (epbsContract ep).params.θ
    ((epbsSystem ep V).cDur (epbsContract ep) r) ((epbsSystem ep V).aheadDur (epbsContract ep) r)
    (4 * r.1.ΔAC * s.slot) r.2.horizon
  committee : CommitteeSleepyFrom r (4 * r.1.ΔAC * s.slot)

/-- **A read of a ready validator from the start on**: after the update of the start's slot, it
covers the block of the start, and if it is below the validator's record, then that record was
confirmed from the start on. -/
structure ReadFrom (r : (epbsSystem ep V).Run) (s : Start) (y : V) (i : Nat) : Prop where
  ready : ReadyCut r y i
  past : s.slot = 0 ∨ 4 * r.1.ΔAC * s.slot + 6 * r.1.ΔAC < r.2.cutTime i
  above : RunExtends r s.node (confirmedReadAtCut r y i)
  record : ∀ j p m, j < i →
    SlottedConfirmation r y j p m (Reads.atCut r y i).node.ac.latestConfirmed →
    RunExtends r (confirmedReadAtCut r y i) (Reads.atCut r y i).node.ac.latestConfirmed → s.slot ≤ m

theorem ReadFrom.honest {r : (epbsSystem ep V).Run} {s : Start} {y : V} {i : Nat}
    (h : ReadFrom r s y i) : HonestCut r y i := ⟨h.ready.1, h.ready.2.1⟩

/-- The network is synchronous by the HEAD deadline of every slot from the start on. -/
theorem SleepyFrom.gst_le_deadline {r : (epbsSystem ep V).Run} {s : Start} (h : SleepyFrom r s)
    {m : Nat} (hm : s.slot ≤ m) : s.gst ≤ 4 * r.1.ΔAC * m + r.1.ΔAC := by
  have h1 := mul_le_mul_of_nonneg_left (show (s.slot : Int) ≤ m by exact_mod_cast hm)
    (show 0 ≤ 4 * r.1.ΔAC by linarith [r.1.ΔAC_pos])
  linarith [h.start.gst, r.1.ΔAC_pos]

end Consensus.EpbsGoldilocks

end
