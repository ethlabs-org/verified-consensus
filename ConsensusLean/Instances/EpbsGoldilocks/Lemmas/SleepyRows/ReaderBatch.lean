module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant

/-! # The reader's regular update confirms above every node that the slot's honest votes extend

Under Sleepy, the slot's committee members ready at `t_m + Δ` and honest through the update
outnumber those compromised by then (`honest_participants_majority`, the committee clause of
`Sleepy` with `θ = ½`). `ReadyUpdate` is the update of slot `m` by a reader ready shortly after. Its
restarts are at or before `t_m`, so what an honest node sends or accepts by `t_m + Δ` reaches it
before the cutoff `t_m + 2Δ` (`SlotReader`). So each ready member's HEAD counts, every other
participant is compromised, and the honest participants outnumber the rest (`confirms_above`). Stock
counterpart: `update_confirms_extended_from`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start}

/-- **An honest signer has one ballot per slot in a pool**: both are its emissions. -/
theorem pool_ballot_unique (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    (hi : i ≤ r.2.events.length) {a b : HeadVote (Fintype.card V)} {t u : Time}
    (ha : (a, t) ∈ (Reads.atCut r y i).node.ac.heads)
    (hb : (b, u) ∈ (Reads.atCut r y i).node.ac.heads) (hs : a.signer = b.signer)
    (hsl : a.slot = b.slot) (hon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i)) :
    a = b := by
  obtain ⟨j, -, hj⟩ := pool_ballot_emitted hv hi ha hon
  obtain ⟨j', -, hj'⟩ := pool_ballot_emitted hv hi hb (hs ▸ hon)
  exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a b j j' hj hj' hs hsl

/-- **A store block of a node above its finalized root in the run is in its frame.** -/
theorem target_frame (hclean : CleanRun r) {y : V} {k : Nat} (hcut : HonestCut r y k)
    {x : Node} {T : Beacon (Fintype.card V)} (hTk : T ∈ (Reads.atCut r y k).node.fg.tree)
    (hTr : T.root = x.root)
    (hFx : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ x) :
    T ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree := by
  have hz : ∃ Z ∈ (storeFrame r y k).tree, Z.root = x.root := by
    refine ⟨eraseBlock T, ?_, hTr⟩
    rw [storeFrame_tree]
    exact ⟨T, hTk, rfl⟩
  obtain ⟨hext, -⟩ := extends_store_of_run hclean hcut hz hFx
  obtain ⟨-, -, hFm, -, -⟩ := Family.frame_wellFormed_atCut r y k
  obtain ⟨-, Z, hZ, hZr⟩ := extends_frame_of_store hclean hcut ⟨_, hFm, rfl⟩ hext
  obtain ⟨Q, ⟨hQ, hFQ⟩, rfl⟩ := hZ
  obtain ⟨hr, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1
  have hQT : Q = T := hinj hQ hTk (show Q.root = T.root from hZr.trans hTr.symm)
  subst hQT
  exact ⟨hTk, hFQ⟩

/-- The cutoff `t_m + 2Δ` of a confirmation of slot `m`. -/
abbrev cutoff (r : (epbsSystem ep V).Run) (m : Nat) : Time := 4 * r.1.ΔAC * m + 2 * r.1.ΔAC

/-- **A reader of the votes of slot `m`**: an honest AC call of `y` in event `k`, not before the
cutoff of slot `m`, of a node that last restarted by `t_m`. What honest nodes send or accept by
`t_m + Δ` reaches it before the cutoff. -/
structure SlotReader (r : (epbsSystem ep V).Run) (g : Time) (y : V) (k m : Nat) : Prop where
  clean : CleanRun r
  service : ACService r g r.2.horizon
  gst_le : g ≤ 4 * r.1.ΔAC * m + r.1.ΔAC
  honest : r.2.point.HonestAt y (evtTime r k)
  cutoff_le : cutoff r m ≤ evtTime r k
  restarts : ∀ i ≤ k, RestartAt r y i → evtTime r i ≤ 4 * r.1.ΔAC * m
  call : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y k)))
    (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y k)))),
    (eventLog r y k)[q]? = some e ∧ e.cut = .ac ℓ

namespace SlotReader

variable {g : Time} {y : V} {k m : Nat} (R : SlotReader r g y k m)
include R

end SlotReader

/-- The confirmation of slot `m` by `y` at event `k`, by a reader ready at `u`, in a run that is
sleepy from `st` on, a start at or before `m`. -/
structure ReadyUpdate (r : (epbsSystem ep V).Run) (st : Start) (y : V) (k m : Nat) (u : Time) :
    Prop where
  run : SleepyFrom r st
  service : ACService r st.gst r.2.horizon
  start_le : st.slot ≤ m
  tick : r.2.events[k]? = some (.tick y (updateTime r m))
  ready : ReadyRead ep r y u
  le : updateTime r m ≤ u
  upper : u ≤ updateTime r m + 4 * r.1.ΔAC
  joined : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
    (updateTime r m)

namespace ReadyUpdate

variable {y : V} {k m : Nat} {u : Time} (U : ReadyUpdate r st y k m u)
include U

theorem time_eq : evtTime r k = updateTime r m := by
  simp only [evtTime, Model.Run.cutTime, U.tick]; rfl

theorem cutoff_le : cutoff r m ≤ evtTime r k := by
  rw [U.time_eq]; unfold updateTime; linarith [r.1.ΔAC_pos]

/-! ### The reading -/

end ReadyUpdate

end Consensus.EpbsGoldilocks

end
