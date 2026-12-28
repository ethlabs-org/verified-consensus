module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.GoodSlots.Main
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # ePBS with a timeout shorter than the final window

For FG votes that take 10 slots to arrive, `EpbsCorrect` gives healthy guarantees from a timeout of
30 slots on. They hold already at 20 (`healthyCorrect_twenty`). At 16 the final ledger is live if
good slots recur and the honest proposers of windows of 40 slots come in time (`finalLive_sixteen`).
The first slot of such a window has an honest proposer, and one in the slot directly before the last
does not count; the others may be anywhere. Such runs exist (`ledInTime_occurs`). Every validator
still votes in every slot: this is not the case of one vote per round, which the ePBS model does not
have. -/

namespace ConsensusLeanTest.EpbsGoldilocks.ShorterTimeout
open Consensus Consensus.EpbsGoldilocks Consensus.Blocks

/-- Votes take 10 slots to arrive, and a height times out after `δ`. -/
def params (δ : Nat) : EpbsParams where
  k := 2
  two_le_k := le_rfl
  c := 2
  two_le_c := le_rfl
  fgSlots := 10
  two_le_fgSlots := by decide
  timeout := δ
  genesisRoot := 0
  headSeats := 5
  ptcSeats := 5
  headSeats_pos := by decide
  ptcSeats_pos := by decide

/-- The healthy guarantees of `EpbsCorrect` hold with a timeout of 20 slots, two thirds of what it
asks for. -/
theorem healthyCorrect_twenty :
    EpbsHealthyCorrect (params 20) (regimes (epbsAdvert (params 20))) :=
  have : (params 20).Stock := ⟨fun _ => rfl⟩
  Correct.healthyCorrect (ep := params 20) (by decide) (by decide)

/-- With a timeout of 16 the final ledger is live, `4(N + X + 40) + 3` delays after a submission and
one more for it to arrive, on every healthy run in which good slots recur in every `N` slots, and
every `X` slots have a start from which the honest proposers of 40 slots come in time. -/
theorem finalLive_sixteen {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (rho : Model.Run (epbsFamily (params 16)) E) (hs : rho.StructuralValid) {X N : ℕ+} {gst : Time}
    (healthy : Healthy (epbsAdvert (params 16)) rho gst)
    (good : GoodSlotsOn rho N (readyFrom (epbsAdvert (params 16)) rho gst) rho.horizon)
    (led : RunLedInTime (ep := params 16) ⟨E, rho⟩ 40 X gst) :
    (reads rho).TxLive (delays rho (epbsAdvert (params 16)).params.catchUp) .finalized
        (healFrom (epbsAdvert (params 16)) rho .final X gst)
        (delays rho (4 * ((N : Nat) + X + 40) + 3)) ∨ rho.Forgery ∨ rho.HashCollision :=
  Correct.finalLive_of_ledInTime (fun _ => rfl) ⟨by decide, by decide⟩ rho hs healthy good led

/-- A run whose every slot has an honest, ready proposer is led in time. -/
private theorem ledInTime_of_every {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (rho : Model.Run (epbsFamily (params 16)) E) (X : ℕ+)
    (h : LedOn (epbsLeaders (params 16)) (epbsAdvert (params 16)) rho .available (1 : ℕ+) 0
      rho.horizon) : RunLedInTime (ep := params 16) ⟨E, rho⟩ 40 X 0 := by
  have hΔ := E.ΔAC_pos
  let G : TimeGrid := ⟨4 * E.ΔAC, Int.mul_pos (by decide) hΔ⟩
  have h : PatternRecurrence rho.point rho.key (fun s => rho.sel (.proposer s)) G
      ⟨Pattern.single, 1, 1⟩ (delays rho (epbsAdvert (params 16)).params.catchUp) 0 rho.horizon := h
  have hG : (0 : Time) < G.slotLen := G.slotLen_pos
  have every (n : Nat) (hn : ((n + 1 : Nat) : Time) * G.slotLen ≤ rho.horizon) :
      HonestReadyIn rho.point rho.key (fun s => rho.sel (.proposer s)) (n + 1)
        (delays rho (epbsAdvert (params 16)).params.catchUp) (G.slotTime (n + 1))
        (((1 : Nat) : Time) * E.ΔAC) := by
    have hlen : ((⟨Pattern.single, 1, 1⟩ : Recurrence).len : Time) = 1 := rfl
    have hfit : (n : Time) * G.slotLen + 1 * G.slotLen ≤ rho.horizon := by
      push_cast at hn; linarith
    obtain ⟨s, h1, h2, h3⟩ := h ((n : Time) * G.slotLen)
      (by rw [max_self]; exact mul_nonneg (Int.natCast_nonneg _) hG.le)
      (by rw [hlen]; exact hfit) (by rw [hlen]; exact hfit)
    change (n : Time) * G.slotLen < (s : Time) * G.slotLen at h1
    change (s : Time) * G.slotLen ≤ (n : Time) * G.slotLen + 1 * G.slotLen at h2
    have h1' : (n : Time) < s := lt_of_mul_lt_mul_right h1 hG.le
    have h2' : (s : Time) ≤ (n : Time) + 1 := by
      refine le_of_mul_le_mul_right ?_ hG
      linarith
    obtain rfl : s = n + 1 := Nat.le_antisymm (by exact_mod_cast h2') (by exact_mod_cast h1')
    exact h3 0 (List.mem_singleton_self 0)
  intro t ht hstop _
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  change t + (((X : Nat) + 40 : Nat) : Time) * G.slotLen ≤ rho.horizon at hstop
  have hX : (1 : Time) ≤ ((X : Nat) : Time) := by exact_mod_cast X.pos
  have hd := Int.emod_add_mul_ediv t G.slotLen
  have hm := Int.emod_lt_of_pos t hG
  have hm0 := Int.emod_nonneg t hG.ne'
  have hq : ((t / G.slotLen).toNat : Time) = t / G.slotLen :=
    Int.toNat_of_nonneg (Int.ediv_nonneg ht0 hG.le)
  set q := (t / G.slotLen).toNat
  rw [← hq] at hd
  have hXm := mul_le_mul_of_nonneg_right hX hG.le
  refine ⟨q + 1, ?_, ?_, ?_⟩
  · change t < ((q + 1 : Nat) : Time) * G.slotLen
    push_cast; linarith
  · change ((q + 1 : Nat) : Time) * G.slotLen ≤ t + ((X : Nat) : Time) * G.slotLen
    push_cast; linarith
  · have mem {j : Nat} (hj : j ≤ 38) : j ∈ {j | (j ≤ 40 ∧ j + 1 ≠ 40) ∧
        HonestReadyIn rho.point rho.key (fun s => rho.sel (.proposer s)) (q + 1 + j)
          (delays rho (epbsAdvert (params 16)).params.catchUp) (G.slotTime (q + 1 + j))
          (((1 : Nat) : Time) * E.ΔAC)} := by
      refine ⟨⟨hj.trans (by decide), fun h => absurd (Nat.succ.inj h ▸ hj) (by decide)⟩, ?_⟩
      have e := every (q + j) (by
        have hj' : (j : Time) ≤ 38 := by exact_mod_cast hj
        have := mul_le_mul_of_nonneg_right hj' hG.le
        push_cast at hstop ⊢
        linarith)
      rwa [show q + 1 + j = q + j + 1 by omega]
    exact ⟨mem (by omega), 10, mem (by omega), 20, mem (by omega), le_rfl, le_rfl,
      fun e _ he => ⟨e, mem (by omega), e + 10, mem (by omega), le_rfl, le_rfl, by
        change e + 10 < e + 16; omega⟩⟩

/-- Such runs exist among five validators, for every transaction, every `X` and every message delay
above 1, and reach the deadline of `finalLive_sixteen` for a ready reader. So that guarantee is not
empty. -/
theorem ledInTime_occurs (x : Tx) (X : ℕ+) (Δ : Time) (hΔ : 1 < Δ) :
    ∃ (E : Env (Fin 5)) (rho : Model.Run (epbsFamily (params 16)) E), CleanAt Δ rho ∧
      Healthy (epbsAdvert (params 16)) rho 0 ∧ GoodSlotsOn rho 3 0 rho.horizon ∧
      RunLedInTime (ep := params 16) ⟨E, rho⟩ 40 X 0 ∧
      ∃ t v, rho.point.SubmittedToSome x t ∧
        rho.point.Ready (delays rho (epbsAdvert (params 16)).params.catchUp) v rho.horizon ∧
        max t (healFrom (epbsAdvert (params 16)) rho .final X 0) + E.ΔAC +
          delays rho (4 * (((3 : ℕ+) : Nat) + X + 40) + 3) ≤ rho.horizon := by
  obtain ⟨E, rho, clean, -, healthy, good, led, t, v, hx, -, hv, hd⟩ :=
    (Correct.regimes_occur (params 16) (Fin 5) (fun _ => rfl)
      ((Correct.optimalFaultTolerance (ep := params 16)).room_iff _ |>.mpr (by decide))).2 x
      (X + 10) Δ hΔ
  refine ⟨E, rho, clean, healthy, good, ledInTime_of_every rho X (led .available (1 : ℕ+)), t, v,
    hx, hv, le_trans ?_ hd⟩
  have hΔ := E.ΔAC_pos
  have h1 : healFrom (epbsAdvert (params 16)) rho .final X 0 ≤
      healFrom (epbsAdvert (params 16)) rho .final (X + 10) 0 := by
    refine add_le_add_right (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ?_) hΔ.le) _
    change 24 * 2 + 20 * 16 + 36 * (X : Nat) + _ ≤ 24 * 2 + 20 * 16 + 36 * ((X : Nat) + 10) + _
    omega
  have h2 : delays rho (4 * (((3 : ℕ+) : Nat) + X + 40) + 3) ≤
      delays rho ((epbsTxAdvert (params 16) 3).params.latency .final (X + 10)) := by
    refine mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ?_) hΔ.le
    change _ ≤ 4 * (((3 : ℕ+) : Nat) + ((X : Nat) + 10) + 3 * 10) + 3
    omega
  exact add_le_add (add_le_add_left (max_le_max le_rfl h1) _) h2

end ConsensusLeanTest.EpbsGoldilocks.ShorterTimeout
end
