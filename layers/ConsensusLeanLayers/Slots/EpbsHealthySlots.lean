module
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.EpbsRunRecovery
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
import ConsensusLeanLayers.Slots.EpbsBlocks
import ConsensusLeanLayers.Slots.EpbsClock
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.EpbsRunSettling
import ConsensusLeanLayers.Slots.EpbsSigns
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SignedRow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NetDeliver
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnBlock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.CallSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLeanLayers.Slots.EpbsCatchUp

public section

/-! # What holds in a healthy run of today's ePBS engine from the start

* **Few validators offend** (`fewOffend`). What offends in the text is slashable, and an honest
  validator never releases two votes like that.
* **There is room** for the renewal before the heal point (`by_heal`).
* **For a fixed set the certified bounds give what a run needs of its quorums** (`noneAlone_of`,
  `quorate`).

That the slots are good is `engineHealthyGood`. Nothing here uses that the run is renewed. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Model Blocks TodayEpbs Optimistic Chain

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-! ## Few offend -/

/-- **An honest validator does not offend.** -/
theorem offends_faulty (hc : Faithful r) {v : V} (h : (record r).Offends v) : v ∈ r.2.faultyAt r.2.horizon := by
  by_contra hh
  obtain ⟨b, b', e, T, T', hne, ⟨p, ⟨y, ⟨-, B, -, ⟨hB, -⟩, hy⟩, p₁, hp, rfl⟩, h1⟩, ⟨p', ⟨y', ⟨-, B', -, ⟨hB', -⟩, hy'⟩, rfl⟩, h2⟩⟩ := h
  obtain ⟨h1, h1'⟩ := Prod.mk.inj h1
  obtain rfl : r.2.key y.val = v := h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
  have hT := (Prod.mk.inj (Prod.mk.inj h2).2).2
  subst hT
  have h2' : r.2.key y'.val = r.2.key y.val := (Prod.mk.inj h2).1
  have h3 : y'.h = p₁.1 := (Prod.mk.inj (Prod.mk.inj h2).2).1
  exact sign_safe hc hB hB' hy hy' hh ⟨(r.2.key.injective h2').symm, .inl ⟨p₁, by rw [hp]; exact List.mem_singleton_self _, h3, fun e => hne (by rw [← e])⟩⟩

/-- **Few validators offend in a healthy run.** -/
theorem fewOffend : FewOffend r := by
  intro gst hc h
  have hf : 3 * (r.2.faultyAt r.2.horizon).card < Fintype.card V := by
    have h1 : ((r.2.faultyAt r.2.horizon).card : ℚ) < 1 / 3 * (Fintype.card V : ℚ) := h.2.1.1
    have h2 : 3 * ((r.2.faultyAt r.2.horizon).card : ℚ) < Fintype.card V := by linarith
    exact_mod_cast h2
  rw [Nat.card_eq_fintype_card]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 3 ?_) hf
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard fun v hv => offends_faulty hc hv

/-! ## The time -/

omit [Nonempty V] in
/-- **Slots up to the bound, and `X` more, are over by the heal point.** -/
theorem by_heal {X : ℕ+} {gst : Time} {s₀ n : Nat} {till : Time} (h : ServiceRun r X gst s₀ till) (hn : n ≤ 24 * ep.k + 20 * ep.timeout + 36 * (X : Nat) + 60) :
    time r (4 * s₀ + n) ≤ healFrom (epbsAdvert ep) r.2 .available X gst := by
  rw [time_add]
  exact heal_after h.first hn

omit [Nonempty V] in
/-- A healthy run in the words of the library. -/
theorem run_healthy (hc : Clean r) {g : Time} (h : Healthy (epbsAdvert ep) r.2 g) : RunHealthy r g := by
  have : ep.Stock := ⟨hc.quorum⟩
  refine runHealthy_of_healthy ⟨hc.exec, hc.digests⟩ ⟨(sysOf_delivers_iff r.2 _ _).2 h.1, h.2.1, (sysOf_slowWithin_iff r.2 _ _).2 h.2.2.1, ?_⟩
  have com := h.2.2.2
  rw [← selected_eq r.2] at com
  exact com

/-! ## For a fixed set -/

omit [Nonempty V] in
/-- What a healthy run asks beside the bound on the faulty. -/
theorem healthy_service {gst : Time} (h : Healthy (epbsAdvert ep) r.2 gst) : Consensus.Dynamic.HealthyService (epbsAdvert ep) r.2 gst := ⟨h.1, h.2.1.2, h.2.2.1, h.2.2.2⟩

omit [Nonempty V] in
/-- A run that is healthy to its end. -/
theorem whole {gst : Time} (h : Consensus.Dynamic.HealthyService (epbsAdvert ep) r.2 gst) : Service (epbsAdvert ep) r.2 (lookAhead r) gst r.2.horizon :=
  .of_healthy (Int.mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le) le_rfl h

omit [Nonempty V] in
/-- A healthy run with leaders, for any quorum rule. -/
theorem LedRun.service {X : ℕ+} {gst : Time} {s₀ : Nat} (h : LedRun r X gst s₀) : ServiceRun r X gst s₀ r.2.horizon := { h with service := whole (healthy_service h.healthy) }

/-- The facts about quorums that the library proves of a run, together. -/
theorem Quorate.of (hc : Faithful r) (h : Goldilocks.QuorumFacts (FGProjection.RunCuts.runTrace r.2 Fintype.card_pos) (FGProjection.RunCuts.honestAt r.2) r.2.horizon) : Quorate r where
  faulty := h.faulty
  pass := h.pass
  agree := fun hy hz => by
    have store : ∀ {y i}, HonestCut r y i → HonestStore r r.2.horizon (hn := Fintype.card_pos) (Reads.atCut r y i).node.fg := fun {y i} hy =>
      honestStore_atCut hy.1 (cutTime_pos hc.exec hy.1) (by cases i with | zero => exact hc.valid.horizon_nonneg | succ k => exact (Family.cutTime_succ_mem hc.exec hy.1).2) (fun k hk => cutTime_up hc.exec (i := k + 1) hk hy.1) hy.2
    exact (store hy).agree h.agree (store hz)
  entry := h.entry

/-- **More than a third are honest**: then the faulty are not two thirds. -/
theorem noneAlone_of (hc : Clean r) (h : 3 * (honest r)ᶜ.ncard < 2 * Nat.card V) : NoneAlone r := by
  have h : 3 * (r.2.faultyAt r.2.horizon).card < 2 * Fintype.card V := by
    rwa [show (honest r)ᶜ = ↑(r.2.faultyAt r.2.horizon) from Set.ext fun v => not_not, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h
  have : ep.Stock := ⟨hc.quorum⟩
  have hrun := FGProjection.RunCuts.fgLocalRun r Fintype.card_pos hc.exec hc.digests
  refine Goldilocks.faultyFail_of_card (fun i => hrun.time_nonneg i) fun t _ ht => ?_
  have e : (FGProjection.RunCuts.honestAt r.2 t)ᶜ.ncard = (r.2.point.faultyAt t).card :=
    (congrArg (fun A => Set.ncard Aᶜ) (Set.ext fun _ => FGProjection.RunCuts.mem_honestAt r.2)).trans (honestKeys_compl_ncard r t)
  have h1 := Finset.card_le_card (r.2.faultyAt_mono ht)
  refine lt_of_eq_of_lt e ?_
  change (r.2.faultyAt t).card < (2 * Fintype.card V + 2) / 3
  omega

/-- **Fewer than a third are faulty**: then all facts about the quorums hold. -/
theorem quorate (hc : Clean r) {gst : Time} (h : Healthy (epbsAdvert ep) r.2 gst) : Quorate r := .of hc.toFaithful ((run_healthy hc h).healthy.quorum _)

end Consensus.Layers.Slots.EpbsRun
end
