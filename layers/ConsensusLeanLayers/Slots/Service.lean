module
public import ConsensusLean.Milestones.Continuation
public import ConsensusLean.Spec.Dynamic.Correct
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Lemmas.Problem.SleepyIn
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # What the network and the validators do from a time on

`Service K rho W gst z` is what the proofs about healing use of a run. Until time `z` every honest
validator is awake. Later honest validators may sleep, as long as in every committee those who are
ready outnumber the faulty.

Two situations give it: a run that is healthy to its end (`Service.of_healthy`), and one that is
healthy up to a hand-over `z` and sleepy from there on (`Service.of_handover`). Nothing is said
about how many of all validators are faulty. -/

namespace Consensus.Layers.Slots

open Model

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

/-- **What a run keeps from `gst` on.** Who turns faulty within `W` counts as faulty already. -/
structure Service (K : Advert) (rho : Run F E) (W gst z : Time) : Prop where
  /-- Messages arrive within a delay. -/
  sync : rho.log.PSync rho.point gst
  /-- Until `z` everybody honest is awake. -/
  awake : ∀ v t, max gst 0 ≤ t → t ≤ z → rho.point.HonestAt v t → E.awake v t = true
  /-- Slow messages arrive within their bound, until `z`. -/
  slow : rho.log.Arrives rho.point rho.log.slow
    (fun a => max a gst + delays rho K.params.slowDelay - 1) z
  /-- In every committee the ready members outnumber the faulty ones, until the run ends. -/
  half : rho.point.SleepyIn (committee rho) (1 / 2) 0 (delays rho K.params.catchUp) W
    (readyFrom K rho gst) rho.horizon
  within : z ≤ rho.horizon

/-- **A healthy run keeps this to its end**, whoever is faulty, if fewer than half of every
committee are. -/
theorem Service.of_healthy {K : Advert} {rho : Run F E} {W gst : Time} (hW : 0 ≤ W)
    (hK : K.params.βK ≤ 1 / 2) (h : Dynamic.HealthyService K rho gst) :
    Service K rho W gst rho.horizon := by
  refine ⟨h.1, h.2.1, h.2.2.1, EnvPoint.sleepyIn_iff_committee.2 fun t ht htb hne => ?_, le_rfl⟩
  have hc0 : 0 ≤ delays rho K.params.catchUp :=
    mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le
  have ht' : max gst 0 + delays rho K.params.catchUp + 1 ≤ t := ht
  set p := rho.point
  set C := committee rho t
  set D := p.lookAhead W t
  have htL : t ≤ D := le_min (le_add_of_nonneg_right hW) htb
  have hDz : D ≤ p.horizon := min_le_right _ _
  have hR : (p.retain D).readyAt (delays rho K.params.catchUp) t ∩ C = C \ p.faultyAt D := by
    ext v
    simp only [EnvPoint.readyAt, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hv, -⟩, hvC⟩
      exact ⟨hvC, hv⟩
    · rintro ⟨hvC, hv⟩
      refine ⟨⟨hv, fun u hu hut => h.2.1 v u ?_ (hut.trans htb) fun hf =>
        hv (p.faultyAt_mono (hut.trans htL) hf)⟩, hvC⟩
      linarith only [ht', hu, le_max_right 0 (t - delays rho K.params.catchUp - 1)]
  have hF : 2 * (p.faultyAt D ∩ C).card < C.card := by
    have h1 : ((p.faultyAt p.horizon ∩ C).card : ℚ) < K.params.βK * C.card :=
      h.2.2.2 t (by linarith only [ht', hc0]) htb hne
    have h2 := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℚ) C.card)
    have h3 : (2 : ℚ) * (p.faultyAt p.horizon ∩ C).card < C.card := by linarith
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card
      (Finset.inter_subset_inter_right (p.faultyAt_mono hDz)))) ?_
    exact_mod_cast h3
  have hsplit := Finset.card_sdiff_add_card_inter C (p.faultyAt D)
  rw [Finset.inter_comm C (p.faultyAt D)] at hsplit
  change (if (0 : Time) ≤ 0 then _ else _)
  simp only [le_refl, ↓reduceIte]
  change (1 / 2 : ℚ) * ((((p.retain D).readyAt (delays rho K.params.catchUp) t ∩ C).card +
    (p.faultyAt D ∩ C).card : Nat) : ℚ) <
      (((p.retain D).readyAt (delays rho K.params.catchUp) t ∩ C).card : ℚ)
  rw [hR]
  have h4 : (p.faultyAt D ∩ C).card < (C \ p.faultyAt D).card := by omega
  have h5 : ((p.faultyAt D ∩ C).card : ℚ) < (C \ p.faultyAt D).card := by exact_mod_cast h4
  push_cast
  linarith

/-- **So does a run that hands over at `T`**: healthy until then, and sleepy later. -/
theorem Service.of_handover {K : Advert} {rho : Run F E} {gst T : Time}
    (hθ : K.params.θ = 1 / 2) (hW : K.params.committeeAhead ≤ 6) (h : Handover K rho gst T)
    (hT : T ≤ rho.horizon) :
    Service K rho (delays rho K.params.committeeAhead) gst T where
  sync := h.sync
  awake := h.healthy.2
  slow := h.slow
  half := EnvPoint.sleepyIn_iff_committee.2 (hθ ▸ h.committeeSleepyOn_from_ready hθ.le hW)
  within := hT

end Consensus.Layers.Slots

end
