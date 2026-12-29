module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionOverlap
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StateTrace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenCall

/-! # Later selections of an optimistic write's event extend it

Proof of `SelectionStable`. From the write's AC entry on, every lock the node holds is
comparable with `x` in the honest tree, and the HEAD pool keeps the ballots that gave the write
its three-quarter support. A later selection meets that support in a signer good at the bound
time, whose only ballot of the slot extends `x`; so it extends `x`, and when the gate is open
one exists. -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-! ### Pool and receipts carried inside a call -/

/-! ### Locks after the write -/

end AC

/-! ### Frames of an event's stores -/

section Stores

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {st st' : Goldilocks.Store sp.toParams (Header sp.n)}
  (hr : st.Reachable (epbsAC sp).genesisPayload) (hr' : st'.Reachable (epbsAC sp).genesisPayload)
  (hsub : st.tree ⊆ st'.tree) (hF : st'.Anc st.F st'.F)
include hr hr' hsub hF

/-- **A block of the later frame named by a block of the earlier store is in the earlier
frame**: the finalized block only moves forward. -/
theorem erase_frame_back {r₀ : Nat} (hheld : ∃ Z ∈ st.tree, Z.root = r₀)
    {X : Beacon sp.n} (hX : X ∈ (eraseFrame st'.toFrame).tree) (hXr : X.root = r₀) :
    X ∈ (eraseFrame st.toFrame).tree := by
  obtain ⟨Z, hZ, hZr⟩ := hheld
  obtain ⟨X₀, ⟨hX₀, hFX₀⟩, rfl⟩ := hX
  obtain rfl : Z = X₀ :=
    (Goldilocks.Store.accepted_tree _ _ _ st' hr').2.1.1 (hsub hZ) hX₀ (hZr.trans hXr.symm)
  exact ⟨Z, ⟨hZ, Store.anc_of_sub hr hr' hsub hZ (hF.trans hFX₀)⟩, rfl⟩

/-- **The lock chain moves to a later store of the event** when every lock is held. -/
theorem lockChain_later {A : State sp.n}
    (hheld : ∀ l ∈ A.locks, ∃ Z ∈ st.tree, Z.root = l.target.root)
    (hA : AC.LockChain (eraseFrame st.toFrame) A) :
    AC.LockChain (eraseFrame st'.toFrame) A := by
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ st' hr').2.1.1
  refine AC.lockChain_transport ?_ ?_ (fun l hl X hX hXr => erase_frame_back hr hr' hsub hF
    (hheld l hl) hX hXr) hA
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    rw [hinj (hsub hB.1) hC.1 he]
  · rintro _ ⟨B, ⟨hB, hFB⟩, rfl⟩ _ ⟨C, ⟨hC, -⟩, rfl⟩ hp
    exact ⟨C, ⟨hsub hC, hFB.tail ⟨hB, hsub hC, hp⟩⟩, rfl⟩

end Stores

/-! ### The lock chain before every entry of an event -/

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Before every entry of an event, the node's locks are held by its store and chained in
the store's frame.** -/
theorem entry_lockChain (hv : (epbsSystem ep V).Valid r) (v : V) (a : Nat) :
    ∀ q e, (eventLog r v a)[q]? = some e →
      (∀ l ∈ e.acPre.locks, ∃ X ∈ (fgBeforeCall r v a q).tree, X.root = l.target.root) ∧
      AC.LockChain (eraseFrame (fgBeforeCall r v a q).toFrame) e.acPre := by
  obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (a + 1))
  have hbq (q : Nat) : BoundTree (fgBeforeCall r v a q).tree :=
    boundTree_iff.mpr fun C hC P hP hp => boundTree_iff.mp hb C
      ((fgBeforeCall_tree_bounds v a q).2 hC) P ((fgBeforeCall_tree_bounds v a q).2 hP) hp
  have later (q : Nat) {A : State (Family.params (Reads.atCut r v a)).n}
      (hh : ∀ l ∈ A.locks, ∃ X ∈ (fgBeforeCall r v a q).tree, X.root = l.target.root)
      (hc : AC.LockChain (eraseFrame (fgBeforeCall r v a q).toFrame) A) :
      (∀ l ∈ A.locks, ∃ X ∈ (fgBeforeCall r v a (q + 1)).tree, X.root = l.target.root) ∧
      AC.LockChain (eraseFrame (fgBeforeCall r v a (q + 1)).toFrame) A := by
    obtain ⟨hs, hF⟩ := fgBeforeCall_mono (r := r) v a (Nat.le_succ q)
    refine ⟨fun l hl => ?_, lockChain_later (reachable_fgBeforeCall v a q)
      (reachable_fgBeforeCall v a (q + 1)) hs hF hh hc⟩
    obtain ⟨X, hX, hXr⟩ := hh l hl
    exact ⟨X, hs hX, hXr⟩
  refine (eventLog_ac_forward (r := r) (y := v) (j := a)
    (P := fun q A => (∀ l ∈ A.locks, ∃ X ∈ (fgBeforeCall r v a q).tree,
      X.root = l.target.root) ∧ AC.LockChain (eraseFrame (fgBeforeCall r v a q).toFrame) A)
    (fun q A B hl _ _ _ _ _ h => ⟨fun l hlB => h.1 l (hl ▸ hlB),
      AC.lockChain_of_locks_eq hl.symm h.2⟩) ?_ ?_).2
  · obtain ⟨-, -, hheld, hc⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v a)
    exact ⟨hheld, hc⟩
  · intro q e he ⟨hh, hc⟩
    have hem := List.mem_of_getElem? he
    cases hcut : e.cut with
    | fg f =>
      have hl := eventLog_fg_locks hem hcut
      exact later q (fun l hlP => hh l (hl ▸ hlP)) (AC.lockChain_of_locks_eq hl hc)
    | ac ℓ =>
      obtain ⟨self, hst⟩ := eventLog_ac_step r hv hem hcut
      have hΦ := acCall_frame_eq_replay he hcut
      have hrq := reachable_fgBeforeCall (r := r) v a q
      have hpost : e.acPost = ((epbsAC _).step self e.acPre ℓ.frame (evtTime r a) ℓ.call).1 := by
        rw [hst]
      rw [hpost]
      rw [hΦ]
      refine later q ?_ (AC.lockChain_step (AC.erase_finite hrq) (AC.erase_injOn hrq)
        (AC.erase_anchored (hbq q)) hc self ℓ.call)
      exact AC.step_targets (R := fun r₀ => ∃ X ∈ (fgBeforeCall r v a q).tree, X.root = r₀)
        (fun _ ⟨X, hX, he⟩ => ⟨X, hX.1, he ▸ rfl⟩) (AC.erase_F_mem hrq) hh self ℓ.call

end Consensus.EpbsGoldilocks

end
