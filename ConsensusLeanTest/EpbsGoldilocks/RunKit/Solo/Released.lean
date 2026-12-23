module
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Solo.Cuts
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Avail

@[expose] public section

/-! # A solo run: released envelopes

Every honestly released envelope of the run is the proposed block's, released from time `4`
(`released_envelope`). So `releasedAvail S.R`, the payloads of honestly released envelopes, holds
for no payload before time `4`. -/

namespace Consensus.EpbsGoldilocks.SoloRun

open Goldilocks Kit Model

variable {S : SoloRun}

/-! ## Released envelopes -/

theorem event_eq {i : Nat} {e : Event S.V S.P.Object} (h : S.run.events[i]? = some e) :
    i ≤ S.last ∧ e = .tick S.me (i : Int) := by
  have hi : i < S.last + 1 := S.length ▸ (List.getElem?_eq_some_iff.1 h).1
  have hi := Nat.lt_succ_iff.1 hi
  exact ⟨hi, Option.some.inj (h.symm.trans (S.tick i hi))⟩

theorem sendsAt_tick {v : S.V} {i : Nat} {τ : Time} (h : S.run.SendsAt v i τ) :
    i ≤ S.last ∧ τ = i := by
  rcases h with h | ⟨o, h⟩
  · obtain ⟨hi, he⟩ := event_eq h
    cases he
    exact ⟨hi, rfl⟩
  · cases (event_eq h).2

/-- Every honestly released envelope is the proposed block's, released from time `4`. -/
theorem released_envelope {b : PayloadId} {t : Time} (h : releasedAvail S.R b t) :
    ∃ P : Envelope S.pub1.n, b = ⟨P.slot, P.root, P.payload⟩ ∧ P.root = (S.blk S.it1).root ∧
      4 ≤ t := by
  obtain ⟨v, B, P, o, τ, hτ, -, -, hb, ⟨i, hs, ho⟩, hm, -, rfl⟩ := h
  obtain ⟨hi, rfl⟩ := sendsAt_tick hs
  have hg := (released_good S i hi o ho).self
  rw [hm] at hg
  obtain ⟨hph, hr⟩ := hg.2.1 P rfl
  refine ⟨P, payloadId_of_binds hb, hr, le_trans ?_ hτ⟩
  simp only [decide_eq_true_eq] at hph
  exact_mod_cast hph

end Consensus.EpbsGoldilocks.SoloRun
