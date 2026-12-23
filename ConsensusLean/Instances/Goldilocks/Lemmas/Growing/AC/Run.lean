module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool

public section

/-! # Retention of the AC run contract

The retained run keeps `U`. Its honest-object laws use the original laws at retained calls;
pool provenance, including at the final frozen state, goes through the call that put the vote in
the pool (`pool_origin_sent`).
-/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n}

/-- The prefix is an AC run for the validators still honest at its horizon, in the same `U`. -/
theorem ACRun.upTo {ini} (h : ACRun proposer tr H U ini) {d : Time} (hd : 0 ≤ d) :
    AC.ACRun proposer (tr.upTo d) (H d) U ini := by
  have hr := h.localRun.upTo hd
  have hm := h.localRun.time_mono
  have anti : ∀ {t}, t ≤ d → H d ⊆ H t := fun ht => h.localRun.antitone ht
  have msg : ∀ y ∈ H d, ∀ i ℓ v, (tr.upTo d).CallAt y i ℓ → ℓ.call = .message v → v.val ∈ H d →
      ∃ j < i, ∃ e, VoteAt (tr.upTo d) v.val j e ∧ e.msg = v := by
    intro y hy i ℓ v hc hl hvH
    obtain ⟨hid, hc⟩ := (Trace.upTo_callAt tr).mp hc
    obtain ⟨j, hj, e, hvote, hev⟩ := h.honest.message_vote y i ℓ v (anti hid hy) hc hl
      (anti hid hvH)
    exact ⟨j, hj, e, upTo_voteAt.mpr ⟨(hm hj.le).trans hid, hvote⟩, hev⟩
  refine ⟨hr, ⟨fun y hy i σ v hv hvH => ?_, msg, ?_, ?_⟩, h.vstart⟩
  · -- the call that put the vote in the pool emitted it or received it
    have hvs := state_pool_slot sp hr h.vstart hy i σ v hv
    obtain ⟨k, hki, ⟨ℓ, hc, hsend⟩, -⟩ := pool_origin_sent hr h.vstart hy i v (hvs ▸ hv)
    have own {e} (hem : e ∈ ℓ.emits) (hev : e.msg = v) :
        ∃ j < i, ∃ e, VoteAt (tr.upTo d) v.val j e ∧ e.msg = v :=
      ⟨k, hki, e, (hev ▸ (castAt_spec hr hy ⟨hc, hem⟩).1) ▸ ⟨ℓ, hc, hem⟩, hev⟩
    rcases hsend with ⟨e, hem, hev⟩ | ⟨hrs, hold, hnew⟩
    · exact own hem hev
    have he := hr.exec k ℓ hc.2 (hc.1 ▸ hy)
    rw [hc.1] at he
    rcases Compose.step_pool_insertion_source y _ _ _ _ hrs v hold (by rw [he]; exact hnew) with
      hmsg | ⟨e, hem, hev⟩
    · obtain ⟨j, hj, h⟩ := msg y hy k ℓ v hc hmsg hvH
      exact ⟨j, hj.trans hki, h⟩
    · rw [he] at hem
      exact own hem hev
  · rintro B ⟨y, hy, i, ℓ, hc, hB⟩ hg
    obtain ⟨hid, hc⟩ := (Trace.upTo_callAt tr).mp hc
    exact h.honest.proposer B ⟨y, i, ℓ, anti hid hy, hc, hB⟩ hg
  · rintro B B' ⟨y, hy, i, ℓ, hc, hB⟩ ⟨y', hy', i', ℓ', hc', hB'⟩ hp hpp hs
    obtain ⟨hid, hc⟩ := (Trace.upTo_callAt tr).mp hc
    obtain ⟨hid', hc'⟩ := (Trace.upTo_callAt tr).mp hc'
    exact h.honest.one_block_before h.localRun.antitone (anti hid hy) hc hB hid
      (anti hid' hy') hc' hB' hid' hp hpp hs

end Consensus.Goldilocks.AC.Growing

end
