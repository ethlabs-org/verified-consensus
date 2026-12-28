module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealthyRows
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.AnchorWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.LeaderFacts
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Main
import ConsensusLean.Proofs.RegimesRealizable.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Adequate
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Final
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealedSafe
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.FinalWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Laws
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Nested
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.NonFraming
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderAssembly
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OfflineRows
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutagePostWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Regime
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.PayloadLive
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SteadyLive
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepySafe
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalParent
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Layer1
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.HeadsWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastLockLines
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineViableSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastMemSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineReplayCompareSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.LocalReadPoint.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.HealDrained
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotRoots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowProposalCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Tactic.Linarith

import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {rh : Nat}

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- The availability-free rows on the unrestricted system. -/
theorem safety_unrestricted [ep.Stock] : EpbsSafetyUnrestricted (V := V) ep :=
  ⟨laws_unrestricted, nonFraming_unrestricted, nested_unrestricted, finalMonotone_unrestricted,
    finalAccountable_unrestricted⟩

/-- **ePBS Goldilocks is safe whatever the builders do** (G4(a) without its liveness). The healthy
rows come from `HealthyRows`, the sleepy and outage rows from `OfflineRows`, on the network service
of every valid run (`regimeService_of_valid`). -/
theorem safe_of_valid [ep.Stock] : EpbsGoldilocksSafe (V := V) ep := fun h3 =>
  have ht := HealTimeout.of_three h3
  ⟨contractAdmissible, serves, safety_unrestricted, sleepySafe_of sleepyRowInputs,
    healedSafe_of ht resetHealBudgetSupply
      (fun r g rh a u z hc hd => heal_after_reset_of_drained r g rh a u z hc hd) healthyReadPoint,
    persists_of_outageReadPoint regimeService_of_valid
      (outageReadPoint_of_joint outage_post_window_carry_and_lines),
    adequate, realizable⟩

/-! ### The headline, on single runs -/

/-- The stock fractions are optimal. -/
theorem optimalFaultTolerance : (epbsAdvert ep).params.OptimalFaultTolerance := ⟨rfl, rfl, rfl⟩

theorem advert_contract : (epbsAdvert ep).contract = epbsContract ep := rfl

section Regimes
open Model Blocks Goldilocks FGProjection.RunCuts

private theorem confirmed_of {cap : Capability} {out : Output} (hcap : cap ≠ .final)
    (h : epbsSchema.output cap = some out) :
    (cap = .available ∨ cap = .stable) ∧ out = .confirmed := by
  cases cap
  · exact ⟨.inl rfl, (Option.some.inj h).symm⟩
  · exact ⟨.inr rfl, (Option.some.inj h).symm⟩
  · exact (hcap rfl).elim

/-- **The sleepy guarantees of ePBS**, at any timeout and quorum rule, for all sleepy and outage
regimes that have the premises of the proofs. -/
theorem sleepyCorrect_of {R : Regimes (epbsFamily ep)}
    (sleepy : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
      {rho : Model.Run (epbsFamily ep) E}, 1 ≤ (pubOf E).n → rho.ExecutionValid →
      ¬ rho.HashCollision → R.sleepy rho → RunSleepy (⟨E, rho⟩ : (epbsSystem ep V).Run))
    (outage : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
      {rho : Model.Run (epbsFamily ep) E} (hn : 1 ≤ (pubOf E).n), rho.ExecutionValid →
      ¬ rho.HashCollision → ∀ {T b₀ b₁}, R.outage rho T b₀ b₁ →
      Outage (epbsAdvert ep) rho T b₀ b₁ ∧
        FaultyFail (runTrace rho hn) (honestAt rho) rho.horizon) :
    EpbsSleepyCorrect ep R := by
  intro V _ _ E rho hs
  refine or_failure_of_valid hs fun hv hc => ?_
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    exact ⟨fun _ _ _ _ _ => ⟨fun u => isEmptyElim u, fun u => isEmptyElim u⟩, fun _ =>
      ⟨fun _ _ _ _ _ => ⟨fun u => isEmptyElim u, fun u => isEmptyElim u⟩,
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ v => isEmptyElim v,
        fun _ _ _ _ _ _ u => isEmptyElim u⟩⟩
  have safe : ∀ cap g, cap ≠ .final → epbsSchema.output cap = some g → R.sleepy rho →
      (reads rho).ReadySafe (delays rho (epbsAdvert ep).params.catchUp) g 0 := by
    intro cap g hcap hg h
    obtain ⟨-, rfl⟩ := confirmed_of hcap hg
    exact readySafe_of_runSleepy sleepyRowInputs (sleepy hn hv hc h)
  refine ⟨safe, fun N => ⟨fun cap g hcap hg h => safe cap g hcap hg h.1,
    fun cap g hcap hg i h _ => ?_, fun g hg T b₀ b₁ h => ?_⟩⟩
  · obtain ⟨hcap, rfl⟩ := confirmed_of hcap hg
    have live := txLive_sleepy (sleepy hn hv hc h.1) h.2
    rcases hcap with rfl | rfl <;> exact live
  · obtain ⟨ho, hf⟩ := outage hn hv hc h
    exact persists_of_faultyFail hn hv hc ho hf hg

/-- **The healthy guarantees of ePBS**, at any quorum rule, if the timeout is at least two FG
gaps and six slots, for every healthy regime that has the premises of the proofs. -/
theorem healthyCorrect_of (h2 : 2 * ep.fgSlots ≤ ep.timeout) (h6 : 6 ≤ ep.timeout)
    {R : Regimes (epbsFamily ep)}
    (healthy : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
      {rho : Model.Run (epbsFamily ep) E} (hn : 1 ≤ (pubOf E).n), rho.ExecutionValid →
      ¬ rho.HashCollision → ∀ {g}, R.healthy rho g → HealthyFacts hn rho g) :
    EpbsHealthyCorrect ep R := by
  have ht : HealTimeout ep := ⟨by omega, h6⟩
  intro V _ _ E rho hs
  refine or_failure_of_valid hs fun hv hc => ?_
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    exact ⟨fun _ _ _ _ _ _ _ _ => ⟨fun u => isEmptyElim u, fun u => isEmptyElim u⟩, fun _ =>
      ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ v => isEmptyElim v,
        fun _ _ _ _ _ _ _ _ => ⟨fun u => isEmptyElim u, fun u => isEmptyElim u⟩⟩⟩
  have safe : ∀ cap g, cap ≠ .final → epbsSchema.output cap = some g → ∀ X gst,
      R.healthy rho gst →
      LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho gst)
        (healFrom (epbsAdvert ep) rho cap X gst) →
      (reads rho).ReadySafe (delays rho (epbsAdvert ep).params.catchUp) g
        (healFrom (epbsAdvert ep) rho cap X gst) :=
    fun cap g hcap hg X gst h led => healedSafe_of_facts ht hv hc (healthy hn hv hc h) hcap hg led
  refine ⟨safe, fun N => ⟨fun cap g hg X gst h led => ?_,
    fun cap g hcap hg X gst h led => safe cap g hcap hg X gst h.1 led⟩⟩
  have run := runHealthy_of_facts hv hc (healthy hn hv hc h.1)
  by_cases hcap : cap = .final
  · subst hcap
    obtain rfl : Output.finalized = g := Option.some.inj hg
    exact txLive_final ht run h.2 (ledInTime_of_led rho h2 led)
  · obtain ⟨hcap, rfl⟩ := confirmed_of hcap hg
    have live := txLive_healthy ht run h.2 hcap led
    rcases hcap with rfl | rfl <;> exact live

/-- With the stock rule, a sleepy run has the premises of the sleepy proofs. -/
theorem runSleepy_of_stock [ep.Stock] {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    {rho : Model.Run (epbsFamily ep) E} (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) (h : Sleepy (epbsAdvert ep) rho) :
    RunSleepy (⟨E, rho⟩ : (epbsSystem ep V).Run) :=
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  runSleepy_of_sleepy ⟨hv, hc⟩ (by
    rw [epbsLeaders_progress]
    exact (sleepy_iff (K := epbsAdvert ep) _).2 h)

/-- The sleepy guarantees of ePBS, at any timeout. -/
theorem sleepyCorrect [ep.Stock] :
    EpbsSleepyCorrect ep (regimes (epbsAdvert ep)) :=
  sleepyCorrect_of
    (fun hn hv hc h => runSleepy_of_stock hn hv hc h)
    (fun hn hv hc T b₀ b₁ h => ⟨h, outage_faultyFail (T := T) (b₀ := b₀) (b₁ := b₁)
      (r := ⟨_, _⟩) ⟨hv, hc⟩ (by
        have := Fintype.card_pos_iff.1 hn
        exact (outage_iff (O := epbsSchema) (K := epbsAdvert ep) _ _ _ _).2 h) hn⟩)

/-- With the stock rule, a healthy run has the premises of the healthy proofs. -/
theorem healthyFacts_of_healthy [ep.Stock] {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    {rho : Model.Run (epbsFamily ep) E} (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) {g : Time} (h : Healthy (epbsAdvert ep) rho g) :
    HealthyFacts hn rho g :=
  healthyFacts_iff_healthyFor.2 (healthyFor_of_healthy (r := ⟨_, _⟩) ⟨hv, hc⟩ (by
    rw [epbsLeaders_progress]
    exact (healthy_iff (K := epbsAdvert ep) _ _).2 h))

/-- The healthy guarantees of ePBS, if the timeout is at least two FG gaps and six slots. The
certified statement asks for three gaps. The gap covers slow delivery of votes only: the ePBS model
has no schedule of one finality vote per round, so this says nothing about validators that vote once
per round. -/
theorem healthyCorrect [ep.Stock] (h2 : 2 * ep.fgSlots ≤ ep.timeout) (h6 : 6 ≤ ep.timeout) :
    EpbsHealthyCorrect ep (regimes (epbsAdvert ep)) :=
  healthyCorrect_of h2 h6 fun hn hv hc _ h => healthyFacts_of_healthy hn hv hc h

/-- **The final ledger of ePBS is live on every healthy run that is led in time**, if good slots
recur in every `N` slots. The honest proposers of a window come in time (`RunLedInTime`): one is in
its first slot, and one directly before its last slot does not count. The others may be anywhere, as
with proposers drawn at random. From the heal point on, a transaction
is final for every ready reader `4(N + X + L) + 3` delays after it was submitted to an honest node
(and one delay to arrive), or cryptography failed.

This says nothing about validators that cast one finality vote per round. The ePBS model has no such
schedule: every validator reports at every slot's close, and `fgSlots` counts only the delivery. -/
theorem finalLive_of_ledInTime (hq : ∀ gp, ep.quorum gp = .stock gp.n gp.hn)
    (ht : HealTimeout ep) {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (rho : Model.Run (epbsFamily ep) E) (hs : rho.StructuralValid) {X N : ℕ+} {L : Nat} {gst : Time}
    (healthy : Healthy (epbsAdvert ep) rho gst)
    (good : GoodSlotsOn rho N (readyFrom (epbsAdvert ep) rho gst) rho.horizon)
    (led : RunLedInTime (ep := ep) ⟨E, rho⟩ L X gst) :
    (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) .finalized
        (healFrom (epbsAdvert ep) rho .final X gst) (delays rho (4 * ((N : Nat) + X + L) + 3)) ∨
      rho.Forgery ∨ rho.HashCollision := by
  have : ep.Stock := ⟨hq⟩
  refine or_failure_of_valid hs fun hv hc => ?_
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · -- without validators nothing is submitted
    have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    exact fun x t t' _ _ _ v => isEmptyElim v
  exact txLive_final ht (runHealthy_of_facts hv hc (healthyFacts_of_healthy hn hv hc healthy)) good
    led

end Regimes

/-- **ePBS Goldilocks is correct**, on single runs. -/
theorem correct_all : EpbsCorrect := by
  refine ⟨fun c => by cases c <;> rfl, fun ep hq => ?_⟩
  have : ep.Stock := ⟨hq⟩
  exact ⟨fun V _ _ _ rho hs => epbs_always rho hs (epbs_finalAccountable rho hs),
    optimalFaultTolerance, sleepyCorrect,
    fun h3 => healthyCorrect (by omega) (HealTimeout.of_three h3).six⟩

open Outages in
/-- **The regimes of ePBS occur**, at any timeout: on the quiet runs. -/
theorem occurs_of_room [ep.Stock] {V : Type} [Fintype V] [DecidableEq V]
    (hr : (epbsAdvert ep).params.Room (Fintype.card V)) :
    Occurs (epbsLeaders ep) (epbsAdvert ep) (regimes (epbsAdvert ep)) V := by
  have real : Consensus.Realizable
      ((Model.sysOf epbsSchema (epbsFamily ep) V).withValid (QuietRun ep V))
      (((epbsLeaders ep).progress V).withValid (QuietRun ep V)) (epbsAdvert ep).contract := by
    rw [← epbsLeaders_progress]
    exact realizable_quiet hr
  exact occurs_of_realizable_on (fun _ h => h.1) real
    (fun _ _ _ _ h => h) (fun _ _ _ h => h)
    (outagesOccur hr (fun hv hc _ => runSleepy_of_stock (by
      have := room_population (ep := ep) hr; omega) hv hc) fun _ _ _ _ _ _ _ h => h)

private theorem healthyCastFrame {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {b : Beacon (Fintype.card V)}
    (hP : Proposed ep r i b) (hbH : b ∈ HonestBlocks r)
    {w : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r w j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hext : Extends q.frame ⟨b.root, .pending⟩ a.target) :
    (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
      Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree := by
  obtain ⟨A, -, hslot, -, -, hinj, -, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast r hv hq ha
  obtain ⟨ev, hev, ht⟩ := cast_event r hv hq ha
  have ht0 : 0 ≤ q.time := ht ▸ (hv.in_horizon _ (List.mem_of_getElem? hev)).1
  refine ⟨?_, hinj, ?_⟩
  · intro B hB
    have hBs := cast_frame_slot_le hv hq ha B hB
    exact (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r w j)) ht0 B.slot).2
      (hslot ▸ (by exact_mod_cast hBs))
  · have hF := cast_frame_F_mem r hv hq ha
    obtain ⟨D, hD, hDr⟩ := tryHead_target_root A q.frame q.time self hF e he a hem
    obtain ⟨C, hC, hCr⟩ := root_of_extends_left ⟨D, hD, hDr⟩ hext
    obtain ⟨st, -, -, hf, -, hhi, -⟩ := Family.castStore_in_cut hq ha
    rw [hf] at hC
    obtain ⟨X, hX, rfl⟩ := hC
    have hXb : X = b := (heldBlocks_coherent hv hnc).1
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hhi hX.1⟩) (honestBlocks_subset_held hbH) hCr
    subst X
    have hbe : eraseBlock b = b := by
      obtain ⟨-, -, -, it, -, -, hbit⟩ := hP
      rw [hbit]; rfl
    rw [hf]
    exact ⟨b, hX, hbe⟩

private theorem healthyPromptBallots {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {b : Beacon (Fintype.card V)}
    (hP : Proposed ep r i b) (hb : b ∈ HonestBlocks r) {den : Nat} (hden : 1 ≤ den)
    (hB : HealthyBatch ep r b.slot den ⟨b.root, .pending⟩)
    (hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon) :
    (∀ a j, EmittedAt r a j → a.slot = b.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.target.root = b.root) ∧
    ∃ a j, EmittedAt r a j ∧ a.slot = b.slot ∧ a.target.root = b.root ∧
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC := by
  classical
  have hΔ := r.1.ΔAC_pos
  have hFrame : ∀ (w : V) j, ∀ q ∈ Reads.talliesAt r w j, q.kind = .voter →
      (∃ a : HeadVote (Fintype.card V), q.emittedHead = some a ∧ a.slot = b.slot ∧
        Extends q.frame ⟨b.root, .pending⟩ a.target) → r.2.point.HonestAt w q.time →
      (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
        Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree := by
    intro w j q hq _ hcast _
    obtain ⟨a, ha, -, hext⟩ := hcast
    exact healthyCastFrame hv hnc hP hb (w := w) (j := j) hq ha hext
  have hRoot : ∀ a j, EmittedAt r a j → a.slot = b.slot →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.target.root = b.root :=
    fun _ _ ha hs hh => healthyBallot_root hv hB hH hFrame ha hh (hs ▸ emittedAt_seated hv ha) hs
  refine ⟨hRoot, ?_⟩
  let seats := (r.2.sel (.c1 b.slot)).map r.2.key.toEmbedding
  have hfb : den * (seats ∩ r.2.point.faultyAt r.2.horizon).card < seats.card := hB.1
  have hne : (seats \ r.2.point.faultyAt r.2.horizon).Nonempty := by
    by_contra! h
    rw [Finset.inter_eq_left.mpr (Finset.sdiff_eq_empty_iff_subset.mp h)] at hfb
    exact (not_lt_of_ge (Nat.le_mul_of_pos_left _ hden)) hfb
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hk, hhon⟩ := Finset.mem_sdiff.mp hw
  change w ∈ (r.2.sel (.c1 b.slot)).map r.2.key.toEmbedding at hk
  obtain ⟨k, hks, rfl⟩ := Finset.mem_map.mp hk
  obtain ⟨j, _, _, a, -, hu, -, -, -, -, hka, has, q, hq, -, he, hqu, -, -⟩ :=
    hB.2 k hks (fun hf => hhon (r.2.point.faultyAt_mono hH hf))
  have hhonq : r.2.point.HonestAt (r.2.key k) q.time := by
    rw [hqu]
    exact fun hf => hhon (r.2.point.faultyAt_mono (by linarith) hf)
  have ha : EmittedAt r a j := emittedAt_iff.mpr ⟨q, hka ▸ hq, he, hka ▸ hhonq⟩
  have hr := hRoot a j ha has (hka ▸ hhon)
  have haj : r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC :=
    has ▸ (emittedAt_time hv ha).2
  exact ⟨a, j, ha, has, hr, haj⟩

/-- The drain gives the healed proposal margin at every covered read from six delays on. -/
theorem healthyBeacon [ep.Stock] : Batch.HealthyBeacon (V := V) ep := by
  dsimp only [Batch.HealthyBeacon]
  intro r hv hnc i b hP hready z hz hDr hprop v hread
  obtain ⟨g, a, hw⟩ := hDr
  have hd := drainedFrom_of_window hv hnc hw
  apply onChain_of_runExtends ⟨hv, hnc⟩ hP hread
  refine healthyReadPoint_proposal_of_drained r g _ a i b z ⟨hv, hnc⟩
    ⟨hP, hprop⟩ ?_ hd ?_ v z ?_ le_rfl hread
  · rw [proposed_evtTime hP]; exact hready
  · rw [proposed_evtTime hP]; linarith only [gst_margin_of_drained hd, r.1.ΔAC_pos]
  · rw [proposed_evtTime hP]; exact hz

/-- The reset signature supplies the seed. A prompt ballot for the proposal carries it,
so the seed's PENDING node is already on the proposal's line without a proposer walk premise. -/
private theorem seedCarry_of_openingBallot {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR z : Time} {b : Beacon (Fintype.card V)}
    (hD : DrainedFrom r g rh aR b.slot z)
    (hK : JointCarryStep r rh ((g / (4 * r.1.ΔAC)).toNat + 3) g rh)
    {c : HeadVote (Fintype.card V)} {k : Nat} (hc : EmittedAt r c k) (hcs : c.slot = b.slot)
    (hcr : c.target.root = b.root) (hcz : r.2.cutTime (k + 1) ≤ z) :
    SeedCarry r rh (b.slot - ep.k) b := by
  obtain ⟨tR, hr, htR, htz⟩ := hD.reset.start.reset
  obtain ⟨y, i, att, hy, hs, hah, hia⟩ := hr.1
  have htS := slot_le_of_within (resetCut_nonneg.trans hD.reset.start.cut_lt.le) htR
  obtain ⟨l, hL, hls, -⟩ := highLock_of_signAt hv hnc hD hs hy (by omega)
  have hi : i < r.2.events.length := by obtain ⟨_, hi, _⟩ := hs; exact hi
  have hiz : evtTime r i ≤ z := hia ▸ htz
  have hbz : slotStart r b.slot ≤ z := hcs ▸ (emittedAt_time hv hc).1.trans hcz
  have hd := hD.drain
  unfold drainTime at hd
  rw [hia] at hls
  have hcarry := highCarry_of_drained hv hnc hD hK l (i + 1) hL hi hiz
  have hbind := honestChildBinds hv hnc
  obtain ⟨R, hR, hRr, T, _, hTr, hRT⟩ := ballotAbove_iff.mp (hcarry c k hc hcz (by omega))
  refine seedCarry_iff.mpr ⟨⟨l.target.root, .pending⟩, (highLock_iff.mp hL).2, ?_, ?_⟩
  · rw [← hRr, ← hcr, ← hTr]
    exact runExtends_pending_of_anc hbind hR hRT .pending
  · intro d j hj _ _ hds hjt
    obtain ⟨P, hP, hPr, U, _, hUr, hPU⟩ :=
      ballotAbove_iff.mp (hcarry d j hj (hjt.le.trans hbz) (by omega))
    have h := runExtends_pending_of_anc hbind hP hPU d.target.status
    rw [hPr, hUr] at h
    exact h

/-- The early optimistic beacon read is independent of the five correctness rows. -/
theorem optimisticBeacon [ep.Stock] : Batch.OptimisticBeacon (V := V) ep := by
  classical
  intro r hv hnc i b hP _ _ _ hB hRD hprop v hRR hAJ
  obtain ⟨g, aR, hWindow, -⟩ := hRD
  have hD := drainedFrom_of_window hv hnc hWindow
  have : Nonempty V := ⟨v⟩
  have hΔ := r.1.ΔAC_pos
  have hs := proposed_slot_pos hP
  have hb := honestBlocks_of_proposal_held hv ⟨hP, hprop⟩
    (proposal_held_after hv hnc ⟨hP, hprop⟩ hs)
  obtain ⟨hRoot, c, k, hc, hcs, hcr, hck⟩ :=
    healthyPromptBallots hv hnc hP hb (by decide) hB hRR.2.1
  have hK := jointCarryStep_of_rowSources hv hnc (g := g) (rh := resetHeight r g)
    (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)
  have hcz : r.2.cutTime (k + 1) ≤ 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC := by linarith
  have hA := attSourcedByLock_of_drained hv hnc hD
  have hseed := seedCarry_of_openingBallot hv hnc hD hK hc hcs hcr hcz
  have hti := proposed_evtTime hP
  obtain ⟨tR, hr, htR, -⟩ := hD.reset.start.reset
  obtain ⟨q, hq, _, hqa⟩ := post_snapshot_event_of_reset hr (hD.bound.cut_lt_reset hr)
  have hbefore : tR < slotStart r b.slot :=
    (lt_drain_of_within (resetCut_nonneg.trans hD.reset.start.cut_lt.le) htR).trans_le
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hD.drain) (by positivity))
  have hqi : q < i := lt_of_evtTime_lt hv hq (hti.symm ▸ hqa.trans_lt hbefore)
  have hy : r.2.point.HonestAt (r.2.key b.proposer) (evtTime r i) := by
    rw [hti]
    exact fun hf => hprop (r.2.point.faultyAt_mono (le_add_of_nonneg_right hΔ.le) hf)
  have hi := (List.getElem?_eq_some_iff.mp hP.1).1
  have hcut : HonestCut r (r.2.key b.proposer) i :=
    ⟨hi.le, honestAt_of_le (cutTime_le hv (Nat.le_succ i) hi) hy⟩
  have hz : slotStart r b.slot ≤ slotStart r b.slot + 2 * r.1.ΔAC :=
    le_add_of_nonneg_right (by positivity)
  have hFLC := fastLocksComparable_of_drained_run hv hnc hD hP
    (show b.slot = b.slot - 1 + 1 by omega) (show i = i - 1 + 1 by omega) hb hcut hy (hti.symm ▸ hz)
  let m := ((epbsSystem ep V).trace r).endCut (slotStart r b.slot - 1)
  have hm : m ≤ r.2.events.length := Nat.findGreatest_le _
  have hmC : r.2.cutTime m < slotStart r b.slot :=
    (cutTime_endCut_le hv (Int.sub_nonneg_of_le (Int.add_one_le_iff.mpr
      (Int.mul_pos (by positivity) (show (0 : Int) < b.slot by omega))))).trans_lt
      (sub_lt_self _ (by decide))
  have slow : ∀ l ∈ (Reads.atCut r v m).node.ac.locks, l.fast = false → b.slot ≤ l.expiry →
      NodesComparable r ⟨b.root, .pending⟩ l.target := by
    intro l hl hf he
    have hlt := lock_slot_lt_of_cut hv hm hmC hl
    by_cases hgap : l.slot + 2 ≤ b.slot
    · have hExp := Family.lockExpiry_atCut r v m l hl
      change l.expiry ≤ l.slot + ep.k at hExp
      have hDrain := hD.drain
      unfold drainTime at hDrain
      have hRead := (sub_le_self (slotStart r b.slot) (by decide : (0 : Time) ≤ 1)).trans hz
      have hsrc : SourceLock r (b.slot - ep.k) l m := sourceLock_iff.mpr
        (Or.inr ⟨hm, v, readAt_honest hRR hRead, hl, by omega⟩)
      exact nodesComparable_iff.mpr (Or.inr (slowLock_runExtends_proposal_of_ballotCarry
        hv hnc ⟨hP, hprop⟩ hD hsrc (hmC.le.trans hz) hf (by omega) hgap
        (hti.symm ▸ hz) hmC hseed))
    · exact (no_prevSlot_slowLock hv hm (hmC.trans_le hz) hl hf (by omega)).elim
  obtain ⟨hfb, hPH⟩ := hB
  let Hn := (r.2.sel (.c1 b.slot)).filter
    (fun k => r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
  have hFault := honestSeats_fault hfb hRR.2.1
  have hHne : Hn.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    change 4 * (r.2.sel (.c1 b.slot) \ Hn).card < (r.2.sel (.c1 b.slot)).card at hFault
    rw [he, Finset.sdiff_empty] at hFault
    omega
  suffices hline : ∀ u, 4 * r.1.ΔAC * b.slot ≤ u → u < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC →
      HonestTargetsOnLineBefore r (resetCut r g) (resetHeight r g) b
        (((epbsSystem ep V).trace r).endCut u) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        resetHeight r g + 1 ≤ ((localAt ep r v u).node.fg.σ b.root).h) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F b) by
    exact optimisticBeacon_read hv (honestBlocks_rootInj hv hnc) hb v Hn hs
      (Finset.filter_subset _ _) hFault (sel_c1_card hv b.slot)
      (fun k hk => (Finset.mem_filter.mp hk).2) hHne hPH hAJ
      (window_arrivals hv (honestBlocks_rootInj hv hnc) hb hPH hRR Hn (Finset.filter_subset _ _)
        fun k hk => (Finset.mem_filter.mp hk).2)
      hFLC (readAt_honest hRR (by linarith)) slow hD
      (fun u h₀ h₁ => (hline u h₀ h₁).2.2)
      fun u h₀ h₁ => ⟨readAt_honest hRR (by linarith), readAt_honestRead hRR hAJ h₀ h₁,
        readAt_slot hv hRR hAJ h₀ h₁, (hline u h₀ h₁).1, (hline u h₀ h₁).2.1,
        fun Y hY => (readAt_store_slot hv h₁ Y hY).trans (Nat.le_succ _)⟩
  intro u hu₀ hu₁
  have hvoted := lineVotedBy_iff.mpr ⟨c, k, hc, hcz, hcs.ge,
    ballotAbove_iff.mpr ⟨b, hb, rfl, b, hb, hcr.symm, .refl⟩⟩
  let j := ((epbsSystem ep V).trace r).endCut u
  have hj : j ≤ r.2.events.length := Nat.findGreatest_le _
  have hjt : r.2.cutTime j ≤ u :=
    cutTime_endCut_le hv ((by positivity : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot).trans hu₀)
  have hlines l n (hn : n ≤ j)
      (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n) :
      RootsComparable r l.target.root b.root := by
    refine rootsComparable_high hv hnc hD hb hK hvoted hl (hn.trans hj)
      ((cutTime_le hv hn hj).trans (hjt.trans hu₁.le)) ?_
    intro d m hd hdh hm hds B hB hBr
    have hmt := (cutTime_le hv (by omega : m + 1 ≤ j) hj).trans hjt
    have hs : d.slot = b.slot := by
      by_contra h
      have hnext : (4 * r.1.ΔAC * (b.slot + 1 : Nat) : Time) ≤ 4 * r.1.ΔAC * d.slot :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (show b.slot + 1 ≤ d.slot by omega))
          (by linarith)
      push_cast at hnext
      linarith [(emittedAt_time hv hd).1]
    have hBb := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hB)
      (honestBlocks_subset_held hb) (hBr.trans (hRoot d m hd hs hdh))
    subst B
    exact Or.inl .refl
  have hh : b ∈ (Reads.atCut r v j).node.fg.tree → _ :=
    hHigh_of_drained hv hnc hD hK hc hcz hcs.ge hb hcr
  refine ⟨honestTargetsOnLineBefore_of_lines (heldBlocks_coherent hv hnc) hA hlines, hh, ?_⟩
  intro hheld
  have hvj := readAt_honest hRR hu₁.le
  exact finalized_anc_candidate hv hnc hD hA hj hvj hheld (by have := hh hheld; omega)
    hj hvj hlines hheld (fun B hB => (readAt_store_slot hv hu₁ B hB).trans (Nat.le_succ _))

end Consensus.EpbsGoldilocks.Correct

end
