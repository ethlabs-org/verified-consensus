module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Lemmas.Model.Canonical.Unforgeable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Bids
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionOverlap
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Member
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Offered
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Paid
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Submitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ReadSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.ProtocolBlocks.Lemmas.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Head
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Proposes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.SameState
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Replay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Lemmas.Model.Causal

public section

/-! # An honest outside builder is good on a calm run

`Calm r T`: up to `T` each validator is either honest and awake all the time or never both, and what
is sent arrives at once, a tick's messages within the time of the tick. On such a run the payload
that an honest proposer takes from another builder has every available transaction
(`outside_goodBuilder`). It is out one delay into the slot (`outside_payloadOut`) if enough of the
HEAD committee is there: by then their votes for the block are with the builder, which was waiting
for them. So every slot with an honest, ready proposer is good, if enough of its two committees is
there (`goodSlot_of_followed`).

What this needs of the fork choice is a hypothesis, `Followed`: the nodes vote for the block. It
holds in every sleepy run (`sleepyFollowed` in `Slots/EpbsSteady` of the layers). -/

namespace Consensus.EpbsGoldilocks

open Family Wire Model

variable {ep : EpbsParams}

open Classical in
/-- **A quiet release has fired** when the node holds a block of another proposer with its own bid,
and may release for it. -/
private theorem released_of_outside {p : Model.Public} {L : Local ep p} (hq : QuietRelease L)
    {B : Beacon p.n} {u : Time} (hB : (B, u) ∈ L.node.ac.blocks) (hk : B.proposer ≠ L.key)
    (hb : B.acPayload.bid.builder = L.key) (hs : B.slot = (params L).slot L.time)
    (hp : B.parent.isSome) (ho : (L.offered.lookup B.acPayload.bid).isSome)
    (he : if ep.eager L.key.val then L.reservations.lookup B.acPayload.bid = some B.root else
      L.time ≤ (params L).ts B.slot + p.ΔAC ∧ releaseCount (params L).committeeSize ≤
        (((L.node.ac.headView (Goldilocks.Node.frame L.node) B.slot ⊤).support.filter
          fun v => v.target.root = B.root).image Ballot.signer).card) :
    ∃ b ∈ L.released, b.slot = (params L).slot L.time := by
  by_contra hno
  have hany : L.released.any (·.slot == (params L).slot L.time) = false := by
    refine List.any_eq_false.mpr fun b hb' h => hno ⟨b, hb', beq_iff_eq.mp h⟩
  let cs := (L.node.ac.blocks.map Prod.fst).filter fun B =>
    B.acPayload.bid.builder == L.key && B.slot == (params L).slot L.time && B.parent.isSome
  have hBc : B ∈ cs := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hB, rfl⟩, by
    simp only [hb, hs, hp, beq_self_eq_true, Bool.and_self]⟩
  rw [quietRelease_iff] at hq
  unfold Family.release at hq
  dsimp only at hq
  simp only [hany, Bool.false_eq_true, ite_false] at hq
  split at hq
  · rename_i hn
    have := List.find?_eq_none.mp hn B hBc
    simp only [decide_eq_true_eq, hk, ite_false] at this
    refine this ⟨ho, ?_⟩
    split
    · rename_i hw
      rwa [ite_eq_left hw] at he
    · rename_i hw
      rw [ite_eq_right hw] at he
      rw [← hs]
      refine ⟨he.1.trans (le_add_of_nonneg_right (le_min p.ΔAC_pos.le (Int.natCast_nonneg _))),
        he.2.trans (le_of_eq ?_)⟩
      congr!
  · have := congrArg List.length hq
    simp at this

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- `v` is honest up to `T` and always awake. -/
abbrev Here (r : (epbsSystem ep V).Run) (T : Time) (v : V) : Prop :=
  r.2.point.HonestAt v T ∧ ∀ t, r.1.awake v t = true

/-- **Calm up to `T`**: each validator is honest and awake all the time, or never both; every
signature was released by its signer; and a message reaches everybody there at every later time up
to `T`, and at the time of its sending if a tick sends it. -/
structure Calm (r : (epbsSystem ep V).Run) (T : Time) : Prop where
  people : ∀ v, Here r T v ∨
    ∀ t, 0 ≤ t → t ≤ T → r.2.point.HonestAt v t → r.1.awake v t = false
  causal : r.2.Causal
  recv : ∀ {i e}, r.2.events[i]? = some e → ∀ o ∈ r.2.releasesAt i, ∀ t,
    (e.time < t ∨ ∃ v, e = .tick v t) → t ≤ T → ∀ w, Here r T w → r.2.receives w o t

variable {T : Time}

private theorem Here.at {v : V} (h : Here r T v) {t : Time} (ht : t ≤ T) :
    r.2.point.HonestAt v t := fun hf => h.1 (r.2.point.faultyAt_mono ht hf)

theorem Here.mono {v : V} {T' : Time} (h : Here r T v) (hT : T' ≤ T) : Here r T' v :=
  ⟨Here.at h hT, h.2⟩

private theorem Calm.here (h : Calm r T) {v : V} {t : Time} (h0 : 0 ≤ t) (ht : t ≤ T)
    (hh : r.2.point.HonestAt v t) (ha : r.1.awake v t = true) : Here r T v :=
  (h.people v).resolve_right fun hf => by
    have := (hf t h0 ht hh).symm.trans ha
    cases this

theorem Calm.mono {T' : Time} (h : Calm r T) (h0 : 0 ≤ T') (hT : T' ≤ T) : Calm r T' where
  people v := (h.people v).imp (·.mono hT) fun hf t h0 ht => hf t h0 (ht.trans hT)
  causal := h.causal
  recv he o ho t ht htT w hw := h.recv he o ho t ht (htT.trans hT) w (h.here h0 hT hw.1 (hw.2 _))

/-- Whoever sends is there. -/
private theorem Calm.sender (h : Calm r T) (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {t : Time} (hs : r.2.SendsAt v j t) (ht : t ≤ T) : Here r T v := by
  have hv' : r.2.ExecutionValid := hv
  rcases hs with he | ⟨o, he⟩ <;> have hm := List.mem_of_getElem? he
  · exact h.here (hv'.in_horizon _ hm).1 ht (hv'.honest_only _ hm) (hv'.tick_awake _ _ hm)
  · exact h.here (hv'.in_horizon _ hm).1 ht (hv'.honest_only _ hm) (hv'.deliver_awake _ _ _ hm)

private theorem Here.no_restart {v : V} (h : Here r T v) (hv : (epbsSystem ep V).Valid r) (k : Nat)
    (t : Time) : r.2.events[k]? ≠ some (.restart v t) := fun he => by
  have hv' : r.2.ExecutionValid := hv
  have := (hv'.restart_at_wake v t (List.mem_of_getElem? he)).2.2
  rw [h.2] at this
  cases this

/-- The builder of an honest proposal is there, if it is not the proposer, and it has sent the bid
before. -/
private theorem Calm.builder (h : Calm r T) (clean : CleanRun r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hT : 4 * r.1.ΔAC * (B.slot : Time) ≤ T) (hout : B.acPayload.bid.builder ≠ B.proposer) :
    Here r T (r.2.key B.acPayload.bid.builder) ∧ ∃ j < i + 1, ∃ t,
      r.2.SendsAt (r.2.key B.acPayload.bid.builder) j t ∧
      (acObj B.acPayload.bid.builder (.bid B.acPayload.bid) : Object (Fintype.card V)) ∈
        r.2.releasesAt j := by
  have hv := clean.1
  have hpos := proposed_slot_pos hB.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1.1).1
  have hBt := proposal_held_after hv clean.2 hB hpos
  have hn0 : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨r.2.key B.proposer⟩
  rcases FGProjection.Calls.prov_iff.1 ((FGProjection.Calls.treeFrom_stateBefore r.2 (hn' := hn0)
    (i + 1) (r.2.key B.proposer)).prov hBt) with hg | ⟨o, ho, -, -, -, -, -, hbid⟩
  · exact absurd (congrArg (·.slot) hg) hpos.ne'
  obtain ⟨j, hj, t, hse, hoj⟩ := r.2.released_before_of_causal h.causal
    (part_in_view r.2 ho (hbid hout)) rfl
  refine ⟨h.sender hv hse ?_, j, hj, t, hse, hoj⟩
  have htj : t = evtTime r j := by
    rcases hse with h | ⟨_, h⟩ <;> exact (evtTime_of_getElem h).symm
  have h1 : evtTime r j ≤ evtTime r i := evtTime_mono hv (by omega) hil
  have h2 : evtTime r i = 4 * r.1.ΔAC * (B.slot : Time) := proposed_time hB.1
  rw [htj]
  exact h1.trans (h2.le.trans hT)

/-- A ballot that a node is told is in its pool at the next cut, if its signer is honest. -/
private theorem head_pooled_of_call (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    {a : HeadVote (Fintype.card V)} (hc : MsgCallAt r y k (.head a))
    (ht : evtTime r k ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC)
    (hh : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (k + 1))) :
    ∃ u, (a, u) ∈ (Reads.atCut r y (k + 1)).node.ac.heads := by
  obtain ⟨ℓ, ⟨hk, e, he, hecut⟩, hℓ⟩ := hc
  have hP := poolInv hv y k
  have hE : AC.HeadIn a (evtTime r k) (Reads.atCut r y (k + 1)).node.ac := by
    have hE : HeadEntry a e := headEntry_iff.mpr ⟨ℓ, hecut, hℓ⟩
    have hS := sends_of_entry he fun h => h.head a hE
    refine (hS.frame hv).hit (poolBound_atCut hv y hk hP) (poolInv_iff.mp hP).1 a ?_ e he hE
    by_contra hw
    have h := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y k))
      (evtTime_nonneg hv k) ((a.slot : Int) + 2)).2 (by omega)
    change 4 * r.1.ΔAC * ((a.slot : Int) + 2) ≤ evtTime r k at h
    linarith [r.1.ΔAC_pos]
  rcases AC.headIn_iff.mp hE with ⟨u, -, hu⟩ | ⟨b, c, hne, -, -, hb, hc, hbs, hcs, ⟨_, -, hbm⟩,
    _, -, hcm⟩
  · exact ⟨u, hu⟩
  · exact (hne (pool_ballot_unique hv hk hbm hcm (hb.trans hc.symm) (hbs.trans hcs.symm)
      (hb ▸ hh))).elim

/-- A held block with the slot of an honest proposal is the proposal. -/
private theorem held_eq_proposal (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) {y : V} {n : Nat}
    (hcut : HonestCut r y n) (hh : r.2.point.HonestAt (r.2.key B.proposer) (r.2.cutTime n))
    {e : Beacon (Fintype.card V) × Time} (he : e ∈ (Reads.atCut r y n).node.ac.blocks)
    (hp : e.1.parent.isSome) (hs : e.1.slot = B.slot) : e.1 = B := by
  obtain ⟨D, o, hDe, hDo, hoV⟩ := (heldBlock_signed (headers_atCut r y n) he hp).1
  have hDB : D = B := signedProposal_eq_of_view hv hB (by rw [← hs, ← hDe]; rfl) hDo hoV hcut.1
    hcut.2 hh
  rw [← hDe, hDB]
  obtain ⟨-, -, -, it, -, -, hbit⟩ := hB
  rw [hbit]; rfl

/-- **The nodes follow the block `B`**: whoever is there up to `T` votes for it, no node has
finalized anything against it by one delay into its slot, and whoever is there has it by then. -/
structure Followed (r : (epbsSystem ep V).Run) (T : Time) (B : Beacon (Fintype.card V)) :
    Prop where
  votes : ∀ a j, Here r T (r.2.key a.signer) → EmittedAt r a j → a.slot = B.slot →
    a.target = ⟨B.root, .pending⟩
  root : ∀ y n, HonestCut r y n → r.2.cutTime n ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC →
    RunExtends r ⟨(Reads.atCut r y n).node.fg.F.root, .pending⟩ ⟨B.root, .pending⟩
  held : ∀ y g, Here r (4 * r.1.ΔAC * B.slot + r.1.ΔAC) y →
    r.2.events[g]? = some (.tick y (4 * r.1.ΔAC * B.slot + r.1.ΔAC)) →
      ∀ n, g < n → HonestCut r y n → r.2.cutTime n ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC →
        B ∈ (Reads.atCut r y n).node.fg.tree

open Classical in
/-- **The payload of an outside builder is out one delay into the slot** on a calm run. -/
theorem outside_payloadOut (clean : CleanRun r) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) {T' : Time} (hT' : 4 * r.1.ΔAC * B.slot + r.1.ΔAC ≤ T')
    (follow : Followed r T' B)
    (hTh : 4 * r.1.ΔAC * B.slot + r.1.ΔAC ≤ r.2.horizon)
    (calm : Calm r (4 * r.1.ΔAC * B.slot + r.1.ΔAC))
    (hhon : r.2.point.HonestAt (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot))
    (hseats : releaseCount (r.2.sel (.c1 B.slot)).card ≤ ((r.2.sel (.c1 B.slot)).filter fun k =>
      Here r T' (r.2.key k)).card)
    (hout : B.acPayload.bid.builder ≠ B.proposer) : PayloadOut r.2 B := by
  classical
  intro _
  have hv := clean.1
  have hv' : r.2.ExecutionValid := hv
  have hΔ := r.1.ΔAC_pos
  set T : Time := 4 * r.1.ΔAC * B.slot + r.1.ΔAC with hT
  have hts : 0 ≤ 4 * r.1.ΔAC * (B.slot : Time) := mul_nonneg (by linarith) (Int.natCast_nonneg _)
  have hT0 : 0 ≤ T := by linarith
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  -- the proposer and the builder are there
  have hpr : Here r T (r.2.key B.proposer) :=
    calm.here hts (by linarith) hhon (hv'.tick_awake _ _ (List.mem_of_getElem? hB.1))
  have hHP : HonestProposal r i B := ⟨hB, hpr.at le_rfl⟩
  have hyr := (calm.builder clean hHP (by linarith) hout).1
  have hpos := proposed_slot_pos hB
  have hte := proposed_time hB
  -- the builder, its last cut, and its tick
  set y := r.2.key B.acPayload.bid.builder with hy
  set n := ((epbsSystem ep V).trace r).endCut T with hn
  have hnl : n ≤ r.2.events.length := Nat.findGreatest_le _
  have hnT : r.2.cutTime n ≤ T := cutTime_endCut_le hv hT0
  have hcut : HonestCut r y n := ⟨hnl, hyr.at hnT⟩
  have before {m : Nat} (hm : m < r.2.events.length) (h : evtTime r m ≤ T) : m < n :=
    Nat.le_findGreatest (P := fun j => r.2.cutTime j ≤ T) hm h
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 (hv'.tick_total y T hT0 hTh (hyr.at le_rfl)
    (hyr.2 _))
  have hgl : g < r.2.events.length := (List.getElem?_eq_some_iff.mp hg).1
  have htg : evtTime r g = T := evtTime_of_getElem hg
  have hgn : g < n := before hgl htg.le
  let L := Reads.atCut r y n
  have hkey : L.key = B.acPayload.bid.builder :=
    (atCut_key r y n).trans (r.2.key.symm_apply_apply _)
  have htime : L.time = T := by
    have key : ∀ m, g + 1 ≤ m → m ≤ n → T ≤ (Reads.atCut r y m).time ∧
        (Reads.atCut r y m).time ≤ T := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        intro _
        rw [atCut_time_of_sends hv (.inl hg)]
        exact ⟨le_rfl, le_rfl⟩
      | succ m hm ih =>
        intro hmn
        refine time_succ (fun e he _ => ?_) (.inl (ih (by omega)))
        have hml := (List.getElem?_eq_some_iff.mp he).1
        rw [← evtTime_of_getElem he]
        exact ⟨htg ▸ evtTime_mono hv (by omega) hml,
          (hl.cutTime_mono (m + 1) n hmn hnl).trans hnT⟩
    obtain ⟨h1, h2⟩ := key n hgn le_rfl
    exact le_antisymm h2 h1
  have hslot : (params L).slot L.time = B.slot := by
    have h1 := ProtocolBlocks.slot_eq (params L) (htime ▸ hT0)
    change (((params L).slot L.time : Nat) : Int) = L.time / (4 * r.1.ΔAC) at h1
    have h2 : T / (4 * r.1.ΔAC) = (B.slot : Int) := by
      rw [hT, add_comm, Int.add_mul_ediv_left _ _ (by linarith : (4 * r.1.ΔAC : Int) ≠ 0),
        Int.ediv_eq_zero_of_lt hΔ.le (by linarith), zero_add]
    rw [htime, h2] at h1
    rw [htime]
    exact_mod_cast h1
  -- the builder holds the block
  have hFb : RunExtends r ⟨L.node.fg.F.root, .pending⟩ ⟨B.root, .pending⟩ :=
    follow.root y n hcut hnT
  have hBt : B ∈ L.node.fg.tree := follow.held y g hyr hg n hgn hcut hnT
  obtain ⟨u, hBu⟩ : ∃ u, (B, u) ∈ L.node.ac.blocks := by
    obtain ⟨⟨C, u⟩, hBu, hC⟩ := List.mem_map.mp ((store_header_retained r y n B).mp hBt)
    exact ⟨u, (show C = B from hC) ▸ hBu⟩
  have hBΦ : B ∈ (Goldilocks.Node.frame L.node).tree := target_frame clean hcut hBt rfl hFb
  have hp : B.parent.isSome := by
    obtain ⟨-, o, -, it, -, -, hb⟩ := id hB
    exact Option.isSome_iff_exists.mpr ⟨_, congrArg Goldilocks.Block.parent hb⟩
  have held {e : Beacon (Fintype.card V) × Time} (he : e ∈ L.node.ac.blocks)
      (hp : e.1.parent.isSome) (hs : e.1.slot = B.slot) : e.1 = B :=
    held_eq_proposal hv hB hcut (hpr.at hnT) he hp hs
  have hbs : B.acPayload.bid.slot = B.slot :=
    ((headers_iff _).1 (headers_atCut r y n) _ hBu).1.symm
  -- it has sent the bid
  have ho : (L.offered.lookup B.acPayload.bid).isSome := by
    have hn0 : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
    rcases FGProjection.Calls.prov_iff.1 ((FGProjection.Calls.treeFrom_stateBefore r.2 (hn' := hn0)
      n y).prov hBt) with hg | ⟨o, ho, -, -, -, -, -, hbid⟩
    · exact absurd (congrArg (·.slot) hg) hpos.ne'
    · obtain ⟨j, hj, t, hse, hoj⟩ := r.2.signed_seen_released hv' hnl
        (part_in_view r.2 ho (hbid hout)) (hyr.at hnT) rfl
      exact offered_of_released hv hse hoj rfl hj
  have hel : if ep.eager L.key.val then L.reservations.lookup B.acPayload.bid = some B.root else
      L.time ≤ (params L).ts B.slot + r.1.ΔAC ∧ releaseCount (params L).committeeSize ≤
        (((L.node.ac.headView (Goldilocks.Node.frame L.node) B.slot ⊤).support.filter
          fun v => v.target.root = B.root).image Ballot.signer).card := by
    split
    · rename_i hw
      obtain ⟨e, he, hlook, heb, hep⟩ := reserved_atCut hv y n hw hBu hp hkey.symm
      rw [← held he hep (by rw [((headers_iff _).1 (headers_atCut r y n) _ he).1, heb, hbs])]
      exact (held he hep (by rw [((headers_iff _).1 (headers_atCut r y n) _ he).1, heb, hbs])).symm
        ▸
        hlook
    -- the vote of every committee member that is there is in its pool
    refine ⟨htime.le, ?_⟩
    rw [← sel_c1_card hv B.slot L]
    refine hseats.trans (Finset.card_le_card fun k hk => ?_)
    obtain ⟨hk, hkr'⟩ := Finset.mem_filter.1 hk
    have hkr := hkr'.mono hT'
    have hkk : r.2.ownKey (r.2.key k) = k := r.2.key.symm_apply_apply k
    obtain ⟨kt, hkt⟩ := List.mem_iff_getElem?.1 (hv'.tick_total (r.2.key k) T hT0 hTh
      (hkr.at le_rfl) (hkr.2 _))
    have hktl := (List.getElem?_eq_some_iff.mp hkt).1
    obtain ⟨a, j, hjk, hE, hsg, has⟩ := seat_casts_by_deadline hv hkt (hkk.symm ▸ hk) (by
      rcases restartTime_atCut (r := r) (r.2.key k) kt with h | ⟨m, -, w, hw, -⟩
      · rw [h]; exact bot_le
      · exact absurd hw (hkr.no_restart hv m w)) (hkr.at le_rfl)
    rw [hkk] at hsg
    obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.mp hE
    obtain ⟨hsend, -, -, hjT⟩ := head_cast_sends hv hq hqa
    rw [has] at hjT
    obtain ⟨O, o, hO, -, hoO, hom, hoa, hoc, hnf, -⟩ := publication_of_sendOrAdmit hv
      (hsg.symm ▸ hkr.at hjT) hsend
    obtain ⟨e, he, het⟩ := cast_event r hv hq hqa
    have hej : e.time = evtTime r j := (evtTime_of_getElem he).symm
    have hsoon : e.time < T ∨ ∃ v, e = .tick v T := by
      rcases (hej.trans_le hjT).lt_or_eq with h | h
      · exact .inl h
      refine .inr ?_
      rcases hjk.lt_or_eq with hlt | rfl
      · have hkl := List.pairwise_iff_getElem.mp hv'.sorted j kt (hlt.trans hktl) hktl hlt
        rw [(List.getElem?_eq_some_iff.mp he).2, (List.getElem?_eq_some_iff.mp hkt).2] at hkl
        rcases hkl with h' | ⟨-, h'⟩
        · exact absurd h (ne_of_lt h')
        · cases e with
          | tick w t => exact ⟨w, congrArg _ h⟩
          | deliver w o t => exact absurd h' (by simp [Event.phase])
          | restart w t => simp [Model.Run.releasesAt, he] at hO
      · exact ⟨_, Option.some.inj (he.symm.trans hkt)⟩
    obtain ⟨m, hm⟩ := calm.recv he O hO T hsoon le_rfl y hyr
    have hml := (List.getElem?_eq_some_iff.mp hm).1
    have hmT : evtTime r m = T := evtTime_of_getElem hm
    obtain ⟨k', hk', hcall⟩ := (msgCallAt_of_deliver hv hm hoO hom hoa hoc).resolve_right
      (hnf y m T hm)
    have hkT : evtTime r k' ≤ T := hmT ▸ evtTime_mono hv hk' hml
    obtain ⟨w, hw⟩ := head_pooled_of_call hv hcall (by rw [has]; exact hkT)
      (hsg.symm ▸ hkr.at hkT)
    have hwn := heads_persist hv y (Nat.succ_le_of_lt (hk'.trans_lt (before hml hmT.le)))
      (fun j _ _ w => hyr.no_restart hv j w) _ hw
    have hat := follow.votes a j (hsg.symm ▸ hkr') hE has
    refine Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨mem_headView_top_support.2
      ⟨⟨w, hwn, has⟩, ?_⟩, by rw [hat]⟩, hsg⟩
    unfold State.headStamp
    rw [ite_eq_left ⟨B, hBΦ, by rw [hat], has.ge, fun _ => by rw [hat]⟩, hat]
    unfold State.targetStamp
    simp only [reduceCtorEq, ite_false]
    exact (AC.stamp_lt_top_iff _ _).2 ⟨(B, u), hBu, rfl⟩
  -- it has released for the slot
  obtain ⟨b, hb, hbslot⟩ := released_of_outside (quietRelease_atCut r hv y n) hBu
    (fun h => hout (h.trans hkey).symm) hkey.symm hslot.symm hp ho hel
  obtain ⟨e, he, heb, hep, hheld⟩ := paid_atCut hv y hnl b hb
  have heB : e.1 = B := held he hep (by
    rw [((headers_iff _).1 (headers_atCut r y n) _ he).1, heb, hbslot, hslot])
  rw [heB] at hheld
  exact ⟨y, n, _, ⟨hnl, hcut.2⟩, hnT, hheld, rfl, rfl, rfl, rfl⟩

/-- **An honest outside builder is a good builder**, from three delays after the network is
synchronous on: it bids what it had two delays before the slot. -/
theorem outside_goodBuilder {g : Time} (hsync : ((epbsSystem ep V).log r).PSync r.2.point g)
    (hv : (epbsSystem ep V).Valid r) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hg : g + 3 * r.1.ΔAC < 4 * r.1.ΔAC * B.slot)
    (hTh : 4 * r.1.ΔAC * B.slot ≤ r.2.horizon) (calm : Calm r (4 * r.1.ΔAC * B.slot))
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hout : B.acPayload.bid.builder ≠ B.proposer) : GoodBuilder r.2 B := by
  rintro x ⟨s, ⟨w, τ, h0, hτ, hsub⟩, hs⟩
  have hv' : r.2.ExecutionValid := hv
  have hΔ := r.1.ΔAC_pos
  have hpos := proposed_slot_pos hB.1
  have hBt := proposal_held_after hv hnc hB hpos
  obtain ⟨hyr, j, -, t, hse, hoj⟩ := calm.builder ⟨hv, hnc⟩ hB le_rfl hout
  set y := r.2.key B.acPayload.bid.builder
  have htj : t = evtTime r j := by
    rcases hse with h | ⟨_, h⟩ <;> exact (evtTime_of_getElem h).symm
  have ht0 : 0 ≤ t := htj ▸ evtTime_nonneg hv j
  have hbt := released_bid_time r.2 ⟨j, hse, hoj⟩ rfl ht0
  have hbs : B.acPayload.bid.slot = B.slot := by
    obtain ⟨⟨C, u⟩, hBu, hC⟩ := List.mem_map.mp
      ((store_header_retained r (r.2.key B.proposer) (i + 1) B).mp hBt)
    have hC : C = B := hC
    exact hC ▸ ((headers_iff _).1 (headers_atCut r _ (i + 1)) _ hBu).1.symm
  rw [hbs] at hbt
  change t + 2 * r.1.ΔAC = 4 * r.1.ΔAC * B.slot at hbt
  refine .inr ?_
  rw [released_bid r.2 ⟨j, hse, hoj⟩ rfl, Blocks.decode_encodeTxs]
  refine tx_mem_mempool_of_ready hsync ⟨w, τ, h0, hτ.trans (le_max_left s g), hsub⟩
    (le_max_right s g) ?_ ⟨ht0, le_trans (by linarith) hTh, hyr.at (by linarith),
      fun _ _ _ => hyr.2 _⟩
  rcases max_choice s g with h | h <;> rw [h] <;> linarith

open Classical in
/-- **A slot with an honest, ready proposer is good on a calm run**, once the network is
synchronous, if the nodes follow its block and enough of its two committees is there: of the HEAD
committee what a waiting builder asks for, and more than half of the payload committee. -/
theorem goodSlot_of_followed (clean : CleanRun r) {g : Time}
    (hsync : ((epbsSystem ep V).log r).PSync r.2.point g) {s : Nat}
    (hg : g + 3 * r.1.ΔAC < 4 * r.1.ΔAC * s)
    (hTh : 4 * r.1.ΔAC * s + 5 * r.1.ΔAC ≤ r.2.horizon)
    {T' : Time} (hT' : 4 * r.1.ΔAC * s + 5 * r.1.ΔAC ≤ T')
    (calm : Calm r (4 * r.1.ΔAC * s + 5 * r.1.ΔAC))
    (follow : ∀ i B, HonestProposal r i B → B.slot = s → Followed r T' B)
    (hlead : Blocks.HonestReadyIn r.2.point r.2.key (fun s => r.2.sel (.proposer s)) s
      (delays r.2 (epbsAdvert ep).params.catchUp) (4 * r.1.ΔAC * s) (delays r.2 1))
    (hhead : releaseCount (r.2.sel (.c1 s)).card ≤ ((r.2.sel (.c1 s)).filter fun k =>
      Here r T' (r.2.key k)).card)
    (hptc : (r.2.sel (.ptc s)).card < 2 * ((r.2.sel (.ptc s)).filter fun k =>
      Here r (4 * r.1.ΔAC * s + 5 * r.1.ΔAC) (r.2.key k)).card) : GoodSlot r.2 s := by
  classical
  have hv := clean.1
  have hv' : r.2.ExecutionValid := hv
  have hΔ := r.1.ΔAC_pos
  have look (W : Time) (hW : W ≤ 5 * r.1.ΔAC) :
      r.2.point.lookAhead W (4 * r.1.ΔAC * s) ≤ 4 * r.1.ΔAC * s + 5 * r.1.ΔAC :=
    (min_le_left _ _).trans (by linarith)
  refine ⟨hlead, fun B hB => ?_, ?_⟩
  · obtain ⟨u, t, o, it, k, ⟨i, hse, ho⟩, hm, ha, hits, rfl⟩ := hB
    obtain ⟨hpos, ht, he⟩ := released_proposer_item_tick_at (r := r) hse ho hm ha
    have hku : r.2.key k = u := FGProjection.RunCuts.releasesAt_signed r.2 hse ho ha
    set B := it.beacon ep.genesisRoot (r.2.hash it) k with hBdef
    have hBs : B.slot = s := hits
    have hBt : 4 * r.1.ΔAC * (B.slot : Time) = 4 * r.1.ΔAC * s := by rw [hBs]
    subst ht
    have hB : Proposed ep r i B := by
      refine ⟨?_, o, ho, it, hm, ?_, rfl⟩
      · change r.2.events[i]? = some (.tick (r.2.key k) (4 * r.1.ΔAC * B.slot))
        rw [hBs, hku]; exact he
      · rw [hBs]; exact ha
    have hs0 : 0 ≤ 4 * r.1.ΔAC * (B.slot : Time) :=
      mul_nonneg (by linarith) (Int.natCast_nonneg _)
    have hme := List.mem_of_getElem? hB.1
    have hhon : r.2.point.HonestAt (r.2.key B.proposer) (4 * r.1.ΔAC * B.slot) :=
      hv'.honest_only _ hme
    have hpr := calm.here hs0 (by linarith) hhon (hv'.tick_awake _ _ hme)
    have hHP : HonestProposal r i B :=
      ⟨hB, hpr.at (by change 4 * r.1.ΔAC * (B.slot : Time) + r.1.ΔAC ≤ _; linarith)⟩
    by_cases hout : B.acPayload.bid.builder = B.proposer
    · exact ⟨own_goodBuilder hsync hB (hBt ▸ hg) ⟨hs0, by linarith, hhon,
        fun _ _ _ => hpr.2 _⟩ hout, own_payloadOut clean hHP hout⟩
    · exact ⟨outside_goodBuilder hsync hv hHP (hBt ▸ hg) (by linarith)
        (calm.mono (by linarith) (by linarith)) clean.2 hout,
        outside_payloadOut clean hB (by linarith) (follow i B hHP hBs) (by linarith)
          (calm.mono (by linarith) (by linarith)) hhon (by rw [hBs]; exact hhead) hout⟩
  · unfold PayloadCommittee
    dsimp only
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt (hptc.trans_le
      (Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.monotone_filter_right _
        fun _ _ h => ?_))))
    exact ⟨⟨h.at (look _ (by linarith)), fun _ _ _ => h.2 _⟩, h.at (look _ le_rfl)⟩

/-- **Every slot is good while everybody is there**, on a calm run on which the nodes follow the
blocks of honest proposers. -/
theorem goodSlot_of_everybody [Nonempty V] (clean : CleanRun r) {g : Time}
    (hsync : ((epbsSystem ep V).log r).PSync r.2.point g) {s : Nat}
    (hg : g + 3 * r.1.ΔAC < 4 * r.1.ΔAC * s)
    (hTh : 4 * r.1.ΔAC * s + 5 * r.1.ΔAC ≤ r.2.horizon)
    {T' : Time} (hT' : 4 * r.1.ΔAC * s + 5 * r.1.ΔAC ≤ T')
    (calm : Calm r (4 * r.1.ΔAC * s + 5 * r.1.ΔAC))
    (follow : ∀ i B, HonestProposal r i B → B.slot = s → Followed r T' B)
    (all : ∀ v, Here r T' v) : GoodSlot r.2 s := by
  classical
  have hv' : r.2.ExecutionValid := clean.1
  have hΔ := r.1.ΔAC_pos
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have all' : ∀ v, Here r (4 * r.1.ΔAC * s + 5 * r.1.ΔAC) v := fun v => (all v).mono hT'
  have one : delays r.2 1 = r.1.ΔAC := by change ((1 : Nat) : Time) * r.1.ΔAC = _; simp
  refine goodSlot_of_followed clean hsync hg hTh hT' calm follow ⟨?_, fun k _ =>
    ⟨⟨(all' _).at (by linarith), fun _ _ _ => (all _).2 _⟩, (all' _).at ?_⟩⟩ ?_ ?_
  · refine Finset.card_pos.1 ?_
    rw [show (r.2.sel (.proposer s)).card = min 1 (Fintype.card V) from
      hv'.selValid (.proposer s)]
    omega
  · rw [one]
    exact (min_le_left _ _).trans (by linarith)
  · rw [Finset.filter_true_of_mem fun k _ => all _]
    unfold releaseCount
    omega
  · rw [Finset.filter_true_of_mem fun k _ => all' _, show (r.2.sel (.ptc s)).card =
      min ep.ptcSeats (Fintype.card V) from hv'.selValid (.ptc s)]
    have := ep.ptcSeats_pos
    omega

/-- A run on which everybody is awake and nothing is late is calm as long as everybody is
honest. -/
theorem calm_of_eager (hv : (epbsSystem ep V).Valid r) (eager : r.2.log.EagerFrom r.2.point 0)
    (served : r.2.TicksServed) (causal : r.2.Causal) (awake : ∀ v t, r.1.awake v t = true)
    (hT : T ≤ r.2.horizon) (honest : r.2.faultyAt T = ∅) :
    Calm r T ∧ ∀ v, Here r T v := by
  have hv' : r.2.ExecutionValid := hv
  have here (v : V) : Here r T v := ⟨fun hf => by
    change v ∈ r.2.faultyAt T at hf
    rw [honest] at hf
    exact Finset.notMem_empty _ hf, awake v⟩
  refine ⟨⟨fun v => .inl (here v), causal, fun {i e} he o ho t hte htT w _ => ?_⟩, here⟩
  have ht0 : 0 ≤ e.time := (hv'.in_horizon _ (List.mem_of_getElem? he)).1
  have hle : e.time ≤ t := by
    rcases hte with h | ⟨v, rfl⟩
    · exact h.le
    · exact le_rfl
  have sent (v : V) (hse : r.2.SendsAt v i e.time) (hlt : e.time < t) : r.2.receives w o t :=
    eager.recv v o e.time ⟨i, hse, ho⟩ ((here v).at (hle.trans htT)) w t
      (max_lt hlt (ht0.trans_lt hlt)) (htT.trans hT) ((here w).at htT) (awake w t)
  cases e with
  | tick v s =>
    rcases hte with h | ⟨v', h⟩
    · exact sent v (.inl he) h
    · cases h
      exact r.2.ticksServed_iff.1 served i v t he o ho w ((here w).at htT) (awake w t)
  | deliver v m s =>
    rcases hte with h | ⟨v', h⟩
    · exact sent v (.inr ⟨m, he⟩) h
    · cases h
  | restart v s => simp [Model.Run.releasesAt, he] at ho

omit [Fintype V] [DecidableEq V] in
/-- A slot starts within four delays after every time. -/
theorem exists_slot_after {E : Env V} {t : Time} (h0 : 0 ≤ t) :
    ∃ s : Nat, t < 4 * E.ΔAC * (s : Time) ∧ 4 * E.ΔAC * (s : Time) ≤ t + 4 * E.ΔAC := by
  have h4 : (0 : Time) < 4 * E.ΔAC := by linarith [E.ΔAC_pos]
  have h1 := Int.emod_add_mul_ediv t (4 * E.ΔAC)
  have h2 := Int.emod_nonneg t h4.ne'
  have h3 := Int.emod_lt_of_pos t h4
  refine ⟨(t / (4 * E.ΔAC)).toNat + 1, ?_⟩
  push_cast
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg h0 h4.le), mul_add, mul_one]
  constructor <;> linarith

end Run

end Consensus.EpbsGoldilocks

end
