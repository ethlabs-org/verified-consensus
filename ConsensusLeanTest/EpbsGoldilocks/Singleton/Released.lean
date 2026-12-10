module
public import ConsensusLeanTest.EpbsGoldilocks.Singleton.Cuts
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Avail

@[expose] public section

/-! # The silent singleton run: released envelopes

Every honestly released envelope of the run is the proposed block's, released from time `4`
(`released_envelope`). So `releasedAvail R1`, the payloads of honestly released envelopes, holds
for no payload before time `4`. -/

namespace Consensus.EpbsGoldilocks.Singleton

open Goldilocks Kit Model

theorem v1_eq (v : V1) : v = 0 := Subsingleton.elim v 0

/-! ## Released envelopes -/

theorem sendsAt_tick {v : V1} {i : Nat} {τ : Time} (h : run1.SendsAt v i τ) :
    i < 6 ∧ τ = i := by
  rcases h with h | ⟨o, h⟩
  · have hi : i < 6 := evs_length ▸ (List.getElem?_eq_some_iff.1 h).1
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

end Consensus.EpbsGoldilocks.Singleton
