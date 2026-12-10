module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.LongRun.Cuts
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Avail

@[expose] public section

/-! # The long two-validator run: released envelopes

Validator `1` has no event, so its node stays initial (`sb_one`). Every honestly released
envelope of the run is the proposed block's, released from time `4` (`released_envelope`). So
`releasedAvail R1`, the payloads of honestly released envelopes, holds for no payload before
time `4`. -/

namespace Consensus.EpbsGoldilocks.MultiNode.LongRun

open Goldilocks Kit Model

theorem v1_cases (v : V1) : v = 0 ∨ v = 1 := by revert v; decide

/-- Validator `1` has no event: its node stays initial. -/
theorem sb_one : ∀ i, run1.stateBefore i 1 = run1.initWorld 1
  | 0 => rfl
  | i + 1 => by
    by_cases hi : i < 15
    · rw [Run.stateBefore_succ run1 (evs_get i hi)]
      simp only [Run.step, ev]
      rw [Function.update_of_ne (by decide)]
      exact sb_one i
    · unfold Run.stateBefore
      rw [List.take_of_length_le (by rw [evs_length]; omega)]
      have := sb_one 15
      unfold Run.stateBefore at this
      rwa [List.take_of_length_le (by rw [evs_length])] at this

/-! ## Released envelopes -/

theorem sendsAt_tick {v : V1} {i : Nat} {τ : Time} (h : run1.SendsAt v i τ) :
    i < 15 ∧ τ = i := by
  rcases h with h | ⟨o, h⟩
  · have hi : i < 15 := evs_length ▸ (List.getElem?_eq_some_iff.1 h).1
    rw [evs_get i hi] at h
    simp only [ev, Option.some.injEq, Event.tick.injEq] at h
    exact ⟨hi, h.2.symm⟩
  · exact absurd h no_deliver

/-- Every honestly released envelope is the proposed block's, released from time `4`. -/
theorem released_envelope {b : PayloadId} {t : Time} (h : releasedAvail R1 b t) :
    ∃ P : Envelope pub1.n, b = ⟨P.slot, P.root, P.payload⟩ ∧ P.root = (blk it1).root ∧ 4 ≤ t := by
  obtain ⟨v, B, P, o, τ, hτ, -, -, hb, ⟨i, hs, ho⟩, hm, -, rfl⟩ := h
  obtain ⟨hi, rfl⟩ := sendsAt_tick hs
  have hg := (released_good i hi o ho).self
  rw [hm] at hg
  obtain ⟨hph, hr⟩ := hg.2.1 P rfl
  refine ⟨P, payloadId_of_binds hb, hr, le_trans ?_ hτ⟩
  simp only [decide_eq_true_eq] at hph
  exact_mod_cast hph

end Consensus.EpbsGoldilocks.MultiNode.LongRun
