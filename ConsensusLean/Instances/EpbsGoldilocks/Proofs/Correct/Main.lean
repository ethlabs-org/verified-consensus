module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealthyRows
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Adequate
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Final
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealedSafe
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealthyLive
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
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepyLive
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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.HeadsWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {rh : Nat}

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Assemble the restricted-system theorem once its remaining behaviour rows hold. -/
theorem correct_of_rows (nonFraming : NonFraming ep V) (finalMonotone : FinalMonotone ep V)
    (finalAccountable : FinalAccountable ep V) (healthyLive : HealthyLive ep V)
    (sleepySafe : SleepySafe ep V) (sleepyLive : SleepyLive ep V) (healedSafe : HealedSafe ep V)
    (persists : Persists ep V) : EpbsGoldilocksCorrect (V := V) ep := by
  intro htimeout
  have hfg := ep.two_le_fgSlots
  exact ⟨⟨laws, contractAdmissible hfg htimeout, serves, nonFraming, nested, finalMonotone,
    finalAccountable, healthyLive, sleepySafe, sleepyLive, healedSafe, persists⟩,
    adequate, realizable hfg htimeout⟩

/-- **ePBS Goldilocks is correct** (G4(a)). The healthy rows come from `HealthyRows`, the sleepy and
outage rows from `OfflineRows`, on the network service of every valid run
(`regimeService_of_valid`). -/
theorem correct_of_valid [ep.Stock] : EpbsGoldilocksCorrect (V := V) ep := fun ht =>
  correct_of_rows nonFraming finalMonotone finalAccountable
    (healthyLive_of ht resetHealBudgetSupply healthyReadPoint localReadPoint)
    (sleepySafe_of sleepyRowInputs)
    (sleepyLive_of sleepyRowInputs sleepyReadInputs)
    (healedSafe_of ht resetHealBudgetSupply
      (fun r g rh a u z hc hd => heal_after_reset_of_drained r g rh a u z hc hd) healthyReadPoint)
    (persists_of_outageReadPoint regimeService_of_valid
      (outageReadPoint_of_joint outage_post_window_carry_and_lines)) ht

open Model Blocks in
/-- **The regime proofs of ePBS, for any quorum rule**, on every valid run without a hash collision
when the FG timeout is at least three FG gaps. -/
theorem regimeProofs (ht : 3 * ep.fgSlots ≤ ep.timeout) {E : Env V}
    {rho : Model.Run (epbsFamily ep) E} (hn : 1 ≤ (Model.pubOf E).n) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) : RegimeProofs ep V E hn rho where
  healthyLive _ h _ _ hout _ hled := healthyLive_of_facts ht hv hc h hout hled
  healedSafe _ h _ _ hcap hout _ hled := healedSafe_of_facts ht hv hc h hcap hout hled
  anchorWindow _ h _ hled := anchorWindow_of_facts ht hv hc h hled
  healedFrom _ h _ hled hh _ hs := healedFrom_of_facts ht hv hc h hled hh hs
  sleepySafe hs hf _ _ hcap hout := sleepySafe_of_faultyFail hn hv hc hs hf hcap hout
  sleepyLive hs hf _ _ hcap hout _ hled := sleepyLive_of_faultyFail hn hv hc hs hf hcap hout hled
  persists _ _ _ ho hf _ hout := persists_of_faultyFail hn hv hc ho hf hout

/-- The availability-free rows on the unrestricted system. -/
theorem safety_unrestricted [ep.Stock] : EpbsSafetyUnrestricted (V := V) ep :=
  ⟨laws_unrestricted, nonFraming_unrestricted, nested_unrestricted, finalMonotone_unrestricted,
    finalAccountable_unrestricted⟩

/-! ### The headline, on single runs -/

/-- The stock fractions are optimal. -/
theorem optimalFaultTolerance : (epbsAdvert ep).params.OptimalFaultTolerance := ⟨rfl, rfl, rfl⟩

theorem advert_contract : (epbsAdvert ep).contract = epbsContract ep := rfl

/-- The sleepy guarantees of ePBS, at any timeout. -/
theorem sleepyCorrect [ep.Stock] : SleepyCorrect (epbsLeaders ep) (epbsAdvert ep) := by
  intro V _ _ E rho hs
  refine or_failure_of_valid hs (sleepyRun_of_rows epbsLeaders_observes ?_ ?_ ?_ rho)
  · rw [← epbsLeaders_progress, advert_contract]
    exact sleepySafe_of sleepyRowInputs
  · rw [← epbsLeaders_progress, advert_contract]
    exact sleepyLive_of sleepyRowInputs sleepyReadInputs
  · rw [← epbsLeaders_progress, advert_contract]
    exact persists_of_outageReadPoint regimeService_of_valid
      (outageReadPoint_of_joint outage_post_window_carry_and_lines)

/-- The healthy guarantees of ePBS, if the timeout is at least three FG gaps. -/
theorem healthyCorrect [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout) :
    HealthyCorrect (epbsLeaders ep) (epbsAdvert ep) :=
  .of_system epbsLeaders_observes fun V _ _ => by
    rw [← epbsLeaders_progress]; exact (correct_of_valid (V := V) (ep := ep) ht).behaviour

/-- **ePBS Goldilocks is correct**, on single runs. -/
theorem correct_all : EpbsCorrect := by
  refine ⟨fun c => by cases c <;> rfl, fun ep hq => ?_⟩
  have : ep.Stock := ⟨hq⟩
  exact ⟨fun V _ _ _ rho hs => epbs_always rho hs (epbs_finalAccountable rho hs),
    optimalFaultTolerance, sleepyCorrect, healthyCorrect⟩

/-- **The regimes of ePBS occur**, at any timeout: on the quiet runs. -/
theorem regimes_occur : EpbsRegimesOccur := by
  intro ep V _ _ _ hr
  have real : Consensus.Realizable
      ((Model.sysOf epbsSchema (epbsFamily ep) V).withValid (QuietRun ep V))
      (((epbsLeaders ep).progress V).withValid (QuietRun ep V)) (epbsAdvert ep).contract := by
    rw [← epbsLeaders_progress]
    exact realizable_quiet hr
  exact occurs_of_realizable_on epbsLeaders_observes (fun _ h => h.1) real
    (fun _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h)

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
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r rh ((g / (4 * r.1.ΔAC)).toNat + 3) g rh)
    {c : HeadVote (Fintype.card V)} {k : Nat} (hc : EmittedAt r c k) (hcs : c.slot = b.slot)
    (hcr : c.target.root = b.root) (hcz : r.2.cutTime (k + 1) ≤ z) :
    SeedCarry r rh (b.slot - ep.k) b := by
  obtain ⟨y, i, att, hy, hs, hah, hia⟩ := hD.reset.isReset.1
  obtain ⟨l, hL, hls, -⟩ := highLock_of_signAt hv hnc hD hF hs hy (by omega)
  have hi : i < r.2.events.length := by obtain ⟨_, hi, _⟩ := hs; exact hi
  have hiz : evtTime r i ≤ z := hia ▸ hD.reset.le
  have hbz : slotStart r b.slot ≤ z := hcs ▸ (emittedAt_time hv hc).1.trans hcz
  have hd := hD.drain
  unfold drainTime at hd
  rw [hia] at hls
  have hcarry := highCarry_of_drained hv hnc hD hF hK l (i + 1) hL hi hiz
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

end Consensus.EpbsGoldilocks.Correct

end
