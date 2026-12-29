module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Calm
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.LeaderFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # Good slots occur, if the nodes follow the blocks of honest proposers

The run is that of `Shape.exists_awakeRun_of` with nobody faulty and one transaction. Everybody is
awake and nothing is late, so every slot after the first is good, up to five delays before the
horizon (`goodSlot_of_everybody`). `goodSlotsOccur_if` is for all regimes that such runs meet. That
the nodes follow a block (`Followed`) is a hypothesis, so any proof of it will do. -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Correct

/-- **Good slots occur** at every regime that holds on the runs with nobody faulty, everybody awake,
nothing late and one transaction, if the nodes follow the blocks of honest proposers there. -/
theorem goodSlotsOccur_if {ep : EpbsParams} {R : Regimes (epbsFamily ep)} {V : Type} [Fintype V]
    [DecidableEq V] (hr : (epbsAdvert ep).params.Room (Fintype.card V))
    (facts : ∀ {E : Env V} {rho : Model.Run (epbsFamily ep) E} {x : Tx}, 1 < E.ΔAC →
      Shape.AwakeRun (epbsLeaders ep) (epbsAdvert ep) rho ∅ 0 →
      (∀ w t, ∀ y ∈ rho.submit w t, y = x) →
      (∀ i B, HonestProposal (⟨E, rho⟩ : (epbsSystem ep V).Run) i B →
        4 * E.ΔAC * (B.slot : Time) + 5 * E.ΔAC ≤ rho.horizon →
          Followed (⟨E, rho⟩ : (epbsSystem ep V).Run) rho.horizon B) ∧
        R.sleepy rho ∧ R.healthy rho 0) :
    GoodSlotsOccur ep R V := by
  intro x X Δ hΔ1 K
  have h5 := room_population (ep := ep) hr
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hΔ0 := zero_lt_one.trans hΔ1
  let E : Env V := ⟨Δ, hΔ0, fun _ _ => true⟩
  have hΔ : (0 : Time) < E.ΔAC := hΔ0
  obtain ⟨D, _, _, -, -, hD⟩ := canLead (ep := ep) (by omega) E
  obtain ⟨_, q, S, hS, -, run⟩ := Shape.exists_awakeRun_of (L := epbsLeaders ep) (K := K)
    (E := E) ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) hΔ1 D
    (fun q => let ⟨sel, h1, h2, h3, _⟩ := hD q; ⟨sel, h1, h2, h3⟩) (m := 0) (by omega)
  obtain rfl := Finset.card_eq_zero.1 hS
  obtain ⟨w, hw⟩ : ∃ w, w ≠ q := Fintype.exists_ne_of_one_lt_card (by omega) q
  -- the run ends when the finalized ledger owes the transaction
  let H : Time := ((K.params.heal .final X + 1 +
    (epbsTxAdvert ep 3).params.latency .final X : Nat) : Time) * E.ΔAC
  have hH : 0 ≤ H := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  obtain ⟨rho, A, -, hhor, hsub⟩ := run 0 H (fun v t => if v = q ∧ t = 0 then [x] else []) hH
  have hfa (t : Time) : rho.faultyAt t = ∅ := by rw [A.faulty]; split_ifs <;> rfl
  have hon (v : V) (t : Time) : rho.point.HonestAt v t := fun h => by
    change v ∈ rho.faultyAt t at h
    rw [hfa] at h
    exact Finset.notMem_empty _ h
  have hv := A.valid
  obtain ⟨follow, hs, hh⟩ := facts hΔ1 A fun w t y hy => by
    rw [hsub] at hy
    dsimp only at hy
    split_ifs at hy
    · exact List.mem_singleton.1 hy
    · cases hy
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  have clean : CleanRun r := ⟨hv, A.clean⟩
  obtain ⟨calm, here⟩ := calm_of_eager (r := r) hv A.eager A.served A.causal A.awake le_rfl
    (hfa _)
  have lead (s : Nat) (c h : Time) {t : Time} : HonestReadyIn rho.point rho.key
      (fun s => rho.sel (.proposer s)) s c t h := by
    refine ⟨Finset.card_pos.1 ?_, fun k _ => ⟨⟨hon _ _, fun _ _ _ => A.awake _ _⟩, hon _ _⟩⟩
    rw [show (rho.sel (.proposer s)).card = min 1 (Fintype.card V) from
      hv.selValid (.proposer s)]
    omega
  refine ⟨E, rho, ⟨rfl, hv.toStructuralValid, hv.unforged, A.clean⟩, hs, hh, fun t h0 h1 h2 => ?_,
    fun cap i => patternRecurrence_of_all fun s j _ => lead (s + j) _ _, 0, w,
    ⟨q, 0, le_rfl, le_rfl, hon q 0, A.awake q 0, ?_⟩, fun τ h => ?_,
    ⟨hon w _, fun _ _ _ => A.awake _ _⟩, ?_⟩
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
    refine ⟨s, h3, by linarith, goodSlot_of_everybody (r := r) (g := 0) clean
      ((sysOf_delivers_iff (F := epbsFamily ep) rho _ _).2 A.sleepy.1) ?_ hle hle
      (calm.mono ?_ hle) (fun i B hB hBs => follow i B hB (by rw [hBs]; exact hle)) here⟩
    · change (0 : Time) + 3 * E.ΔAC < 4 * E.ΔAC * s
      linarith
    · change (0 : Time) ≤ 4 * E.ΔAC * s + 5 * E.ΔAC
      linarith
  · change x ∈ rho.submit q 0
    rw [hsub]; simp
  · rw [hsub] at h
    simp [hw] at h
  · refine le_of_eq ?_
    rw [hhor]
    change max 0 (max 0 0 + ((K.params.heal .final X : Nat) : Time) * E.ΔAC) + E.ΔAC +
      (((epbsTxAdvert ep 3).params.latency .final X : Nat) : Time) * E.ΔAC = H
    rw [max_self, zero_add, max_eq_right (mul_nonneg (Int.natCast_nonneg _) hΔ.le)]
    dsimp only [H]
    push_cast
    ring

end Consensus.EpbsGoldilocks
end
