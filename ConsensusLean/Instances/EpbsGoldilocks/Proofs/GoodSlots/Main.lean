module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.GoodSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Outside
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Genesis
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.LeaderFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Proofs.RegimesRealizable.Main
import Mathlib.Tactic.Ring

public section

/-! # Good slots occur

The run is that of `Shape.exists_awakeRun_of` with nobody faulty. Everybody is awake and nothing is
late, so every slot after the first is good, up to five delays before the horizon
(`goodSlot_of_all`). -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Correct

/-- **Good slots occur** (`EpbsGoodSlotsOccur`). -/
theorem epbs_goodSlots_occur : EpbsGoodSlotsOccur := by
  intro ep V _ _ hq hr X Δ hΔ1 K
  have : ep.Stock := ⟨hq⟩
  have h5 := room_population (ep := ep) hr
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hΔ0 := zero_lt_one.trans hΔ1
  let E : Env V := ⟨Δ, hΔ0, fun _ _ => true⟩
  have hΔ : (0 : Time) < E.ΔAC := hΔ0
  obtain ⟨D, -, -, -, -, hD⟩ := canLead (ep := ep) (by omega) E
  obtain ⟨-, q, S, hS, -, run⟩ := Shape.exists_awakeRun_of (L := epbsLeaders ep) (K := K)
    (E := E) optimalFaultTolerance (fun _ _ => rfl) hΔ1 D
    (fun q => let ⟨sel, h1, h2, h3, _⟩ := hD q; ⟨sel, h1, h2, h3⟩) (m := 0) (by omega)
  obtain rfl := Finset.card_eq_zero.1 hS
  obtain ⟨w, hw⟩ : ∃ w, w ≠ q := Fintype.exists_ne_of_one_lt_card (by omega) q
  -- the run ends when the finalized ledger owes the transaction
  let H : Time := ((K.params.heal .final X + 1 +
    (epbsTxAdvert ep 3).params.latency .final X : Nat) : Time) * E.ΔAC
  have hH : 0 ≤ H := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  obtain ⟨rho, R, -, hhor, hsub⟩ := run 0 H (fun v t => if v = q ∧ t = 0 then [0] else []) hH
  have hfa (t : Time) : rho.faultyAt t = ∅ := by rw [R.faulty]; split_ifs <;> rfl
  have hon (v : V) (t : Time) : rho.point.HonestAt v t := fun h => by
    change v ∈ rho.faultyAt t at h
    rw [hfa] at h
    exact Finset.notMem_empty _ h
  have hv := R.valid
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  have clean : CleanRun r := ⟨hv, R.clean⟩
  have hsl : (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r := by
    rw [epbsLeaders_progress]
    exact (sleepy_iff (K := epbsAdvert ep) rho).2 R.sleepy
  have sleepy := (runSleepy_of_sleepy clean hsl).fromGenesis
  have svc := sleepyRowInputs.service r clean.1 clean.2 hsl
  obtain ⟨calm, here⟩ := calm_of_eager (r := r) hv R.eager R.served R.causal R.awake le_rfl
    (hfa _)
  have lead (s : Nat) (c h : Time) {t : Time} : HonestReadyIn rho.point rho.key
      (fun s => rho.sel (.proposer s)) s c t h := by
    refine ⟨Finset.card_pos.1 ?_, fun k _ => ⟨⟨hon _ _, fun _ _ _ => R.awake _ _⟩, hon _ _⟩⟩
    rw [show (rho.sel (.proposer s)).card = min 1 (Fintype.card V) from
      hv.selValid (.proposer s)]
    omega
  refine ⟨E, rho, ⟨rfl, hv.toStructuralValid, hv.unforged, R.clean⟩, R.sleepy,
    ⟨R.eager.psync le_rfl hΔ1, ⟨?_, fun v t _ _ _ => R.awake v t⟩,
      R.eager.slowWithin le_rfl hΔ1, R.committee _ _⟩, fun t h0 h1 h2 => ?_, fun cap i =>
    patternRecurrence_of_all fun s j _ => lead (s + j) _ _, 0, 0, H, q, w, le_rfl, hon q 0,
    R.awake q 0, ?_, hw, fun τ h => ?_, ?_, hhor.ge, hon w H, fun _ _ _ => R.awake _ _⟩
  · change ((rho.faultyAt rho.horizon).card : ℚ) < 1 / 3 * Fintype.card V
    rw [hfa, Finset.card_empty, Nat.cast_zero]
    have : (0 : ℚ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    linarith
  · have h0 : 0 ≤ t := (le_max_right _ _).trans h0
    have hd : delays rho (4 * ((3 : ℕ+) : Nat)) = 12 * E.ΔAC := by
      change ((4 * ((3 : ℕ+) : Nat) : Nat) : Time) * E.ΔAC = _
      norm_num
    rw [hd] at h2 ⊢
    obtain ⟨s, h3, h4⟩ := exists_slot_after (E := E) h0
    have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => by subst h; simp at h3; linarith
    have hs1 : (1 : Time) ≤ s := by exact_mod_cast hs0
    have hs4 : 4 * E.ΔAC ≤ 4 * E.ΔAC * (s : Time) := le_mul_of_one_le_right (by linarith) hs1
    have hle : 4 * E.ΔAC * (s : Time) + 5 * E.ΔAC ≤ rho.horizon := by linarith
    refine ⟨s, h3, by linarith, goodSlot_of_all (r := r) (g := 0) sleepyReadInputs sleepy svc
      ((sysOf_delivers_iff (F := epbsFamily ep) rho _ _).2 R.sleepy.1) hs0 ?_ hle
      (calm.mono ?_ hle) fun v => (here v).mono hle⟩
    · change (0 : Time) + 3 * E.ΔAC < 4 * E.ΔAC * s
      linarith
    · change (0 : Time) ≤ 4 * E.ΔAC * s + 5 * E.ΔAC
      linarith
  · change 0 ∈ rho.submit q 0
    rw [hsub]; simp
  · change 0 ∈ rho.submit w τ at h
    rw [hsub] at h
    simp [hw] at h
  · refine le_of_eq ?_
    change max 0 (max 0 0 + ((K.params.heal .final X : Nat) : Time) * E.ΔAC) + E.ΔAC +
      (((epbsTxAdvert ep 3).params.latency .final X : Nat) : Time) * E.ΔAC = H
    rw [max_self, zero_add, max_eq_right (mul_nonneg (Int.natCast_nonneg _) hΔ.le)]
    dsimp only [H]
    push_cast
    ring

end Consensus.EpbsGoldilocks

end
