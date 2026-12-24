module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageArmedCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageCallDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HonestHead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SelectionTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredLockFast
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredLockSlow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkReady
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkTiming
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty

/-! # The anchor of an honest cast is below genesis or an earlier honest HEAD

The anchor of an honest HEAD cast's walk is the finalized root's PENDING node or a target of a
live lock of the post-unlock state; that target is below the finalized root or below a stored
lock of the walk input (`AC.anchor_cases`, `AC.mem_live`, `AC.unlock_target`). A stored lock of
the walk input is a lock of the cut, below an earlier honest HEAD (`restored_fast_lock_supporter`,
`restored_slow_lock_supporter`), or written by an optimistic tally earlier in the casting event,
whose quorum excludes the caster's own ballot (`optimistic_supporter_before_cast`); a regular
tally never shares an event with a HEAD cast. A non-genesis finalized root is named by an honest
row of the cast store, which was released strictly before the cast's event and is below its
supporter (`released_row_supporter`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- **The anchor of an honest cast is below genesis or below an honest HEAD emitted at a
strictly earlier event.** -/
theorem restored_cast_anchor_provenance {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    (hfail : FaultyShort r)
    {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {w : HeadVote (Fintype.card V)} {k : Nat} {qw : Tally (Fintype.card V)}
    (hqw : qw ∈ Reads.talliesAt r (r.2.key w.signer) k) (hqww : qw.emittedHead = some w)
    (hwh : r.2.point.HonestAt (r.2.key w.signer) qw.time)
    {a : Node} {d : Node → Prop} (hwd : qw.walkDomain = some (a, d)) :
    RunExtends r a ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ (b : HeadVote (Fintype.card V)) (m : Nat), m < k ∧ EmittedAt r b m ∧
        RunExtends r a b.target := by
  have hv := clean.1
  set y := r.2.key w.signer
  obtain ⟨send, htime, lo, hi⟩ := head_cast_sends hv hqw hqww
  have hk : k < r.2.events.length := send.2.1
  have hy : r.2.point.HonestAt y (evtTime r k) := htime.symm ▸ hwh
  have hcut : HonestCut r y (k + 1) := ⟨hk, hy⟩
  have lift {x z : Node} (h : Extends qw.frame x z) : RunExtends r x z :=
    runExtends_of_tally hv hk hy hqw h
  let Low (z : Node) := RunExtends r z ⟨ep.genesisRoot, .pending⟩ ∨
    ∃ (b : HeadVote (Fintype.card V)) (m : Nat), m < k ∧ EmittedAt r b m ∧ RunExtends r z b.target
  have low {z z' : Node} (h : RunExtends r z z') : Low z' → Low z :=
    Or.imp h.trans fun ⟨b, m, hm, hb, hp⟩ => ⟨b, m, hm, hb, h.trans hp⟩
  -- the cast store's finalized root
  have finalized : Low ⟨qw.frame.F.root, .pending⟩ := by
    obtain ⟨st, hr, -, hf, -, hsub, -⟩ := Family.castStore_in_cut hqw hqww
    have hroot : qw.frame.F.root = st.F.root := by rw [hf]; rfl
    have self := lift (.refl : Extends qw.frame ⟨qw.frame.F.root, .pending⟩ _)
    rcases (certRows_inEvent clean hfail hcut hr hsub).cache_row hr st.F (Or.inr rfl) with
      hg | ⟨_, _, _, _, _, row, _, ⟨hT, _⟩, hrow⟩
    · rw [show qw.frame.F.root = ep.genesisRoot from hroot.trans hg] at self ⊢
      exact Or.inl self
    obtain ⟨j', hj', hsign, hwj⟩ := honestRow_iff.1 hrow
    obtain ⟨t', o, hs, ho, hm⟩ := signAt_released hsign
    obtain ⟨b, m, hb, hmj, hpath⟩ := released_row_supporter clean hout hs ho hm hwj
    exact Or.inr ⟨b, m, hmj.trans_lt hj', hb, (hroot.trans hT.symm) ▸ hpath⟩
  -- the walk input's anchor
  obtain ⟨A, idx, hidx, hWI, -, lockWriters, -⟩ :=
    walkInput_of_head_cast_emit_order_retained r hv hqw hqww
  -- every stored lock of the walk input is below an earlier honest HEAD
  have stored (l) (hl : l ∈ A.locks) : Low l.target := by
    have hsubH := store_subset_honestBlocks hv hcut.1 hcut.2
    have hF := hsubH (Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (k + 1))).1).1
    rcases lockWriters l hl with ⟨l₀, hl₀, -, -, -, hpath⟩ |
      ⟨i', q', hq', hlt, -, -, ⟨x, hcx, hpath⟩, -, -⟩
    · refine low (runExtends_of_local hsubH hF hpath) (Or.inr ?_)
      have hy' := honestCut_of_le hv (Nat.le_succ k) hcut
      cases hf : l₀.fast
      · exact restored_slow_lock_supporter clean hout pre post y k hy' l₀ hl₀ hf
      · exact restored_fast_lock_supporter hv hout hy' hl₀ hf
    refine low (runExtends_of_local hsubH hF hpath) ?_
    have hq'm := List.mem_of_getElem? hq'
    rcases Compat.confirms_iff.mp hcx with ⟨hkind, -⟩ | ⟨hkind, -⟩
    · -- a regular tally runs at `+2Δ` of a slot, a HEAD cast in its slot's first `Δ`
      exfalso
      obtain ⟨p', e', he', hq'e⟩ := (mem_talliesAt_iff hv).mp hq'm
      obtain ⟨ℓ', hℓ'⟩ := tallyDelta_ac he' hq'e
      have hreg := logged_regular_time hv he' hℓ' ((tallyDelta_eq e').symm ▸ hq'e) hkind
      change 4 * r.1.ΔAC * w.slot ≤ evtTime r k at lo
      change evtTime r k ≤ 4 * r.1.ΔAC * w.slot + r.1.ΔAC at hi
      rw [hreg] at lo hi
      have hΔ := r.1.ΔAC_pos
      push_cast at lo hi
      have h : (w.slot : Time) < q'.slot + 1 + 1 := by nlinarith
      have h' := Int.le_of_lt_add_one h
      nlinarith
    · obtain ⟨b, m, hm, hb, -, hxb⟩ := optimistic_supporter_before_cast hv
        (outage_optimistic_committee_budget hv hout) (Nat.zero_le _) hq'm hkind hy hcx
        (emittedAt_iff.mpr ⟨qw, hqw, hqww, hwh⟩) le_rfl
        (fun _ => own_head_absent_of_tally_lt hv hy hidx hqww hq' hlt hkind)
      exact Or.inr ⟨b, m, hm, hb, hxb⟩
  -- the anchor is the finalized root or below a live, hence a stored, lock
  change Low a
  rw [walkInput_anchor hWI hwd]
  rcases AC.anchor_cases with hF | ⟨l, hl, hla⟩
  · rw [hF]
    exact finalized
  rw [← hla]
  obtain ⟨l₀, hl₀, -, -, -, -, -, -, hll₀⟩ := AC.mem_live hl
  obtain ⟨l₁, hl₁, hfin | hl₀l₁⟩ := AC.unlock_target hl₀
  · rw [hfin] at hll₀
    exact low (lift hll₀) finalized
  obtain ⟨l₂, hl₂, -, -, -, -, -, -, hl₁l₂⟩ := AC.mem_live hl₁
  exact low (lift (hll₀.trans (hl₀l₁.trans hl₁l₂))) (stored l₂ hl₂)

end Consensus.EpbsGoldilocks.Correct

end
