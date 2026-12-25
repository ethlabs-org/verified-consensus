module
public import ConsensusLeanTest.EpbsGoldilocks.LostPayload.Run
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SleepyService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Genesis
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOlderEvents
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineViableSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Problem.Constant
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A late payload: the blocks

Validator `0` proposes a block in every slot. Every HEAD vote of slot 1 is for the block of slot 1,
and the block of slot 2 is its child (`chain`), as the lemmas on sleepy runs give it. -/

namespace Consensus.EpbsGoldilocks.LostPayload
open Model

variable {Δ d : Time} {hΔ : 0 < Δ}

/-- The run in the system. -/
noncomputable abbrev R (hΔ : 0 < Δ) (d : Time) : (epbsSystem (par Δ) (Fin 4)).Run :=
  ⟨env hΔ, run hΔ d⟩

theorem cleanRun (hd : 0 ≤ d) : CleanRun (R hΔ d) := ⟨valid hd, clean⟩

theorem ready (c t : Time) (v : Fin 4) : (run hΔ d).point.Ready c v t :=
  ⟨honest v t, fun _ _ _ => rfl⟩

theorem readyRead {t : Time} (h0 : 0 ≤ t) (hh : t ≤ 16 * Δ) (v : Fin 4) :
    ReadyRead (par Δ) (R hΔ d) v t := ⟨h0, hh.trans run_horizon.ge, ready _ t v⟩

instance : (par Δ).Stock := ⟨fun _ => rfl⟩

theorem runSleepy (hd : 0 ≤ d) (hdΔ : d < Δ) (h1 : 1 < Δ) : RunSleepy (R hΔ d) := by
  classical
  have hret : ∀ e, (run hΔ d).point.retain e = (run hΔ d).point :=
    EnvPoint.retain_eq fun t => (run_faulty t).trans (run_faulty 0).symm
  have hr : ∀ c t, (run hΔ d).point.readyAt c t = Finset.univ := fun c t =>
    Finset.filter_true_of_mem fun v _ => ready c t v
  have hf : ∀ t, (run hΔ d).point.faultyAt t = ∅ := run_faulty
  refine runSleepy_of_sleepy (cleanRun hd)
    ⟨(sysOf_delivers_iff _ _ _).2 (sync hd hdΔ h1), fun t _ _ => ?_, fun t _ _ hne => ?_⟩
  · change EnvPoint.ReadyAbove ((run hΔ d).point.retain _) (1 / 2 : ℚ) _ t
    unfold EnvPoint.ReadyAbove EnvPoint.faultCount
    rw [hret, hr, hf]
    norm_num
  · have hp := Finset.card_pos.2 hne
    change if (0 : Time) ≤ 0 then
      (1 / 2 : ℚ) * ((((((run hΔ d).point.retain _).readyAt _ t ∩ _).card +
        (((run hΔ d).point.retain _).faultyAt t ∩ _).card : Nat)) : ℚ) <
          ((((run hΔ d).point.retain _).readyAt _ t ∩ _).card : ℚ) else _
    rw [ite_eq_left le_rfl]
    simp only [hret, hr, hf, Finset.univ_inter, Finset.empty_inter, Finset.card_empty, add_zero]
    have hq : (0 : ℚ) < ((_ : Finset (Fin 4)).card : ℚ) := Nat.cast_pos.2 hp
    linarith

theorem service (hd : 0 ≤ d) (hdΔ : d < Δ) (h1 : 1 < Δ) :
    ACServiceBefore (R hΔ d) (R hΔ d).2.horizon :=
  regimeService_sleepy _ (valid hd) clean (runSleepy hd hdΔ h1).sleepy

/-- Validator `0` proposes a block in every slot of the run. -/
theorem proposes (hd : 0 ≤ d) {s : Nat} (hs : 0 < s) (h4 : s ≤ 4) :
    ∃ i B, HonestProposal (R hΔ d) i B ∧ B.proposer = 0 ∧ B.slot = s := by
  have h0 : (0 : Time) ≤ 4 * Δ * s := by positivity
  have h4' : (4 : Time) * Δ * s ≤ 16 * Δ := by
    have : (s : Time) ≤ 4 := by exact_mod_cast h4
    nlinarith
  obtain ⟨i, B, hB, hp, hBs, -⟩ := ready_proposer_proposes (r := R hΔ d) (valid hd) hs (k := 0)
    (by change _ ∈ (run hΔ d).sel _; rw [run_sel]; exact Finset.mem_singleton_self _)
    (readyRead h0 h4' _)
  exact ⟨i, B, ⟨hB, honest _ _⟩, hp, hBs⟩

/-- A node above a block and of no later slot is on that block. -/
theorem root_eq_of_extends {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a b : Node} (h : Extends Φ a b)
    {A D : Beacon n} (hA : A ∈ Φ.tree) (ha : A.root = a.root) (hD : D ∈ Φ.tree)
    (hb : D.root = b.root) (hs : D.slot ≤ A.slot) : a.root = b.root := by
  induction h with
  | refl => rfl
  | @tail x y hx he ih =>
    obtain ⟨X, hX, hXx, ⟨-, hy, -⟩ | ⟨-, C, hC, hCy, hbind⟩⟩ := he
    · exact (ih (hb.trans (hy.trans hXx))).trans (hXx.symm.trans hy.symm)
    · obtain ⟨X', hX', hr, hle⟩ := slot_le_of_extends hRoot hx hA ha
      obtain rfl := hRoot hX' hX (hr.trans hXx.symm)
      obtain rfl := hRoot hC hD (hCy.trans hb.symm)
      exact absurd (hbind.2.1.trans_le hs) (not_lt.2 hle)

/-- **Every HEAD vote of slot 1 is for the block of slot 1**, and the block of slot 2 is its
child. -/
theorem chain (hd : 0 ≤ d) (hdΔ : d < Δ) (h1 : 1 < Δ) {i j : Nat} {B C : Beacon 4}
    (hB : HonestProposal (R hΔ d) i B) (hBs : B.slot = 1)
    (hC : HonestProposal (R hΔ d) j C) (hCs : C.slot = 2) :
    (∀ a k, EmittedAt (R hΔ d) a k → a.slot = 1 → a.target = ⟨B.root, .pending⟩) ∧
      C.parent = some B.root := by
  have hv : (epbsSystem (par Δ) (Fin 4)).Valid (R hΔ d) := valid hd
  have sl := (runSleepy (hΔ := hΔ) hd hdΔ h1).fromGenesis
  have svc : ACService (R hΔ d) 0 (R hΔ d).2.horizon := service hd hdΔ h1
  have time {i : Nat} {B : Beacon 4} (hB : HonestProposal (R hΔ d) i B) (h4 : B.slot ≤ 4) :
      ReadyRead (par Δ) (R hΔ d) ((R hΔ d).2.key B.proposer) (evtTime (R hΔ d) i) := by
    have : (B.slot : Time) ≤ 4 := by exact_mod_cast h4
    rw [proposed_time hB.1]
    change ReadyRead _ _ _ (4 * Δ * (B.slot : Time))
    exact readyRead (by positivity) (by nlinarith) _
  have votes := fun a k (hE : EmittedAt (R hΔ d) a k) (ha : a.slot = B.slot) =>
    heads_target_heldProposal hv hB (Correct.sleepyReadInputs.deadlineCast _ _ sl svc hB.1
      (by rw [hBs]; exact Nat.zero_lt_one) (time hB (by omega)) (honest _ _)) hE ha
  refine ⟨fun a k hE ha => votes a k hE (ha.trans hBs.symm), ?_⟩
  have hh : (R hΔ d).2.horizon = 16 * Δ := run_horizon
  have sl' := sl.restart svc hB (by rw [hBs]; exact Nat.zero_lt_one) votes (by
    rw [hh, hBs]; change 4 * Δ * ((1 : Nat) : Time) + 6 * Δ ≤ _; push_cast; linarith)
  have hBC := start_le_heldProposal sl' svc hC.1 (by change B.slot < C.slot; omega)
    (time hC (by omega)) (honest _ _)
  have hinj : Set.InjOn (fun B : Beacon 4 => B.root) (HonestBlocks (R hΔ d)) :=
    honestBlocks_root_inj (cleanRun hd)
  have hBh := honestProposal_mem_honestBlocks hv (cleanRun hd).2 hB (by omega)
  have hCh := honestProposal_mem_honestBlocks hv (cleanRun hd).2 hC (by omega)
  obtain ⟨G, -, hext⟩ := hBC
  rcases Relation.ReflTransGen.cases_tail hext with
    he | ⟨z, hz, D, hD, hDz, h | ⟨-, X, hX, hXC, hb⟩⟩
  · have := congrArg Goldilocks.Block.slot (hinj hCh hBh (congrArg Node.root he))
    omega
  · exact (h.2.2 rfl).elim
  · obtain rfl := hinj hX hCh hXC
    have hlt := hb.2.1
    have := root_eq_of_extends (Φ := ⟨HonestBlocks (R hΔ d), G, ∅⟩) hinj hz hBh rfl hD hDz
      (by omega)
    rw [hb.1, hDz, ← this]

end Consensus.EpbsGoldilocks.LostPayload
end
