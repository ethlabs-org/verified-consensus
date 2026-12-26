module
public import ConsensusLeanTest.Layers.Slots.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # A sleepy run has only good slots

The proofs of `Joined`, `SleepyGood` and `SleepyReaches`, the first three statements of the map.
Synchrony gives the three parts of a good slot that are about messages, each by one use of today's
delivery condition, and its clause for transactions gives `SleepyReaches`. The committee condition
gives the fourth part. -/

namespace Consensus.Layers.Slots.World

open Consensus

variable {V M B : Type} (w : World V M B)

theorem time_nonneg (s d : Nat) : 0 ≤ w.time s d :=
  Int.mul_nonneg (Int.natCast_nonneg _) w.point.env.ΔAC_pos.le

theorem time_succ (s d : Nat) : w.time s (d + 1) = w.time s d + w.point.env.ΔAC := by
  unfold time
  push_cast
  ring

theorem time_next (s d : Nat) : w.time (s + 1) d = w.time s (d + 4) := by
  unfold time
  push_cast
  ring

theorem time_mono (s : Nat) {d d' : Nat} (h : d ≤ d') : w.time s d ≤ w.time s d' :=
  Int.mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left h _)
    w.point.env.ΔAC_pos.le

theorem time_le {s s' : Nat} (h : s ≤ s') (d : Nat) : w.time s d ≤ w.time s' d :=
  Int.mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 * s + d ≤ 4 * s' + d))
    w.point.env.ΔAC_pos.le

variable {w}

theorem honest_mono {v : V} {t t' : Time} (h : t ≤ t') (hv : w.point.HonestAt v t') :
    w.point.HonestAt v t := fun hn => hv (w.point.faultyAt_mono h hn)

/-- Under synchrony, what an honest node sends at `t` every honest node has one delay after `a`,
for `a` from `t` on, if it is awake in between. -/
theorem deliver (hs : w.log.PSync w.point 0) {v u : V} {m : M} {t a : Time}
    (hsent : w.log.sent v m t) (hv : w.point.HonestAt v t) (hm : ¬ w.log.slow m) (hta : t ≤ a)
    (ha : 0 ≤ a) (hd : a + w.point.env.ΔAC - 1 ≤ w.point.horizon)
    (hu : w.point.HonestAt u (a + w.point.env.ΔAC - 1))
    (haw : w.point.AwakeOnClosed u a (a + w.point.env.ΔAC - 1)) :
    w.log.Held w.point u m (a + w.point.env.ΔAC - 1) := by
  have h := hs.msgs v m t hsent hv hm u a hta
  simp only [max_eq_left ha] at h
  exact h hd hd hu haw

/-- A node that is awake in a slot is honest and awake for the delay after `d` delays into it. -/
theorem awake_window {s d : Nat} {v : V} (hv : v ∈ w.awake s) (hd : d + 1 ≤ 6) :
    w.time s d + w.point.env.ΔAC - 1 ≤ w.time s 6 ∧
      w.point.HonestAt v (w.time s d + w.point.env.ΔAC - 1) ∧
      w.point.AwakeOnClosed v (w.time s d) (w.time s d + w.point.env.ΔAC - 1) := by
  have h1 : w.time s d + w.point.env.ΔAC - 1 ≤ w.time s 6 := by
    have := w.time_mono s hd
    rw [w.time_succ] at this
    linarith
  exact ⟨h1, honest_mono h1 hv.1, fun u hu hu' =>
    hv.2 u ((w.time_mono s (Nat.zero_le d)).trans hu) (hu'.trans h1)⟩

/-- **In a sleepy run transactions reach everybody.** -/
theorem sleepyReaches : w.SleepyReaches := by
  intro hsync s hh s₀ hs v x ⟨τ, h1, h2, hv, ha, hx⟩ u hu
  obtain ⟨b1, b2, b3⟩ := awake_window hu (d := 0) (by omega)
  have hτ : τ ≤ w.time s 0 := h2.le.trans (w.time_le hs 0)
  have h := hsync.txs v x τ ((w.time_nonneg s₀ 0).trans h1) hv ha hx u (w.time s 0) hτ
  simp only [max_eq_left (w.time_nonneg s 0)] at h
  obtain ⟨τ', h0, hle, hin⟩ := h (b1.trans hh) (b1.trans hh) b2 b3
  refine ⟨τ', h0, hle.trans ?_, hin⟩
  have := w.time_mono s (show 1 ≤ 4 by omega)
  rw [w.time_succ] at this
  rw [w.time_next]
  linarith

variable [Fintype V] [DecidableEq V]

/-- A voter is honest when it casts its vote. -/
theorem voter_honest (ha : 0 ≤ w.ahead) {s : Nat} (hh : w.time s 6 ≤ w.point.horizon) {x : V}
    (hx : x ∈ w.voters s) : w.point.HonestAt x (w.time s 1) := by
  have hr : (w.view s).Ready w.catchUp x (w.time s 2) := by
    have := (Finset.mem_inter.1 hx).1
    simpa [EnvPoint.readyAt] using this
  refine honest_mono (t' := w.point.lookAhead w.ahead (w.time s 2)) (le_min ?_ ?_) hr.1
  · have := w.time_mono s (show 1 ≤ 2 by omega)
    linarith
  · exact (w.time_mono s (by omega)).trans hh

/-- **Who votes in a slot was awake in the one before.** -/
theorem joined : w.Joined := by
  intro ha hc s hh v hv
  have hr : (w.view (s + 1)).Ready w.catchUp v (w.time (s + 1) 2) := by
    have := (Finset.mem_inter.1 hv).1
    simpa [EnvPoint.readyAt] using this
  rw [w.time_next] at hr
  have e : w.time s 6 = w.time s 0 + 6 * w.point.env.ΔAC := by
    unfold time
    push_cast
    ring
  refine ⟨honest_mono (t' := w.point.lookAhead w.ahead (w.time (s + 1) 2)) (le_min ?_ ?_) hr.1,
    fun u hu hu' => hr.2 u (max_le ((w.time_nonneg s 0).trans hu) ?_) hu'⟩
  · rw [w.time_next]
    linarith
  · exact hh
  · linarith

/-- **A sleepy run has only good slots.** -/
theorem sleepyGood : w.SleepyGood := by
  intro θ hθ hb ha hS hsync hcomm s hh hK
  refine ⟨⟨fun x hx v hv => ?_, ?_⟩, fun v hv u hu d h2 h5 => ?_, fun x hx v hv => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := awake_window hv (d := 1) (by omega)
    change w.log.Held w.point v (w.ballot s x (w.vote s x)) (w.time s 2 - 1)
    rw [w.time_succ]
    exact deliver hsync (hS.casts s x hx) (voter_honest ha hh hx) (hS.fastVotes _ _ _) le_rfl
      (w.time_nonneg _ _) (h1.trans hh) h2 h3
  rotate_left
  · suffices h : ∀ x, (∃ t ≤ w.time s d, w.log.sent v (w.ballot s x.1 x.2) t) →
        x ∈ w.seen u s (d + 1) from fun x X hx => (hS.forwards s v hv d h2 h5 x X hx).imp (h _)
      fun ⟨Y, Z, hY, hZ, hn⟩ => ⟨Y, Z, h _ hY, h _ hZ, hn⟩
    rintro x ⟨t, ht, hsent⟩
    obtain ⟨h1, h2', h3⟩ := awake_window hu (d := d) (by omega)
    change w.log.Held w.point u (w.ballot s x.1 x.2) (w.time s (d + 1) - 1)
    rw [w.time_succ]
    exact deliver hsync hsent (honest_mono (ht.trans (w.time_mono s (by omega))) hv.1)
      (hS.fastVotes _ _ _) ht (w.time_nonneg _ _) (h1.trans hh) h2' h3
  · obtain ⟨hq, hsent⟩ := hS.proposes (s + 1) x hx
    obtain ⟨h1, h2, h3⟩ := awake_window hv (d := 4) (by omega)
    rw [w.time_next] at hq hsent
    rw [w.time_next, w.time_succ]
    exact deliver hsync hsent hq (hS.fastProposals _ x hx) le_rfl (w.time_nonneg _ _)
      (h1.trans hh) h2 h3
  · have h := hcomm (w.time s 2) (w.time_nonneg _ _) ((w.time_mono s (by omega)).trans hh) hK
    simp only [le_refl, ite_true] at h
    unfold others
    simp only [hb, ite_true]
    change ((w.view s).faultyAt (w.time s 2) ∩ w.committee s).card <
      ((w.view s).readyAt w.catchUp (w.time s 2) ∩ w.committee s).card
    have h' : θ * ((((w.view s).readyAt w.catchUp (w.time s 2) ∩ w.committee s).card : ℚ) +
        ((w.view s).faultyAt (w.time s 2) ∩ w.committee s).card) <
        ((w.view s).readyAt w.catchUp (w.time s 2) ∩ w.committee s).card := by
      exact_mod_cast h
    by_contra hn
    have hle : (((w.view s).readyAt w.catchUp (w.time s 2) ∩ w.committee s).card : ℚ) ≤
        ((w.view s).faultyAt (w.time s 2) ∩ w.committee s).card := by
      exact_mod_cast Nat.le_of_not_lt hn
    have h2 := mul_le_mul_of_nonneg_right hθ (add_nonneg
      (Nat.cast_nonneg (((w.view s).readyAt w.catchUp (w.time s 2) ∩ w.committee s).card))
      (Nat.cast_nonneg (α := ℚ) (((w.view s).faultyAt (w.time s 2) ∩ w.committee s).card)))
    linarith

end Consensus.Layers.Slots.World
end
