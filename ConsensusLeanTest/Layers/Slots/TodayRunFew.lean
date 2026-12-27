module
public import ConsensusLeanTest.Layers.Check.NodesTrim
public import ConsensusLeanTest.Layers.Slots.TodayRunSwitch
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLeanTest.Layers.Slots.TodayRunEngine
import ConsensusLeanTest.Layers.Slots.TodayRunMessages
import ConsensusLeanTest.Layers.Slots.TodayVoting
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Few others vote in the slots of today's engine

Nodes that confirm early need that the others are fewer than half of each committee, also in the
slot after the last one that is over. Today's condition on committees is about every moment of the
run. In a slot that is not over when the run ends, it is used at that last moment (`few_reached`).
There it is about the others whose vote reaches somebody. The rest do not matter
(`Check/NodesTrim`). In a healthy run this holds from its start on (`few_healthy`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} [Ordered S rho hn]
  {c W η : Time}

/-- The committee that is watched stays the same for the first 2 delays of a slot. -/
private theorem watched_same {s : Nat} {t : Time} (h1 : (today S rho c W η).time s 0 ≤ t)
    (h2 : t ≤ (today S rho c W η).time s 2) :
    Today.watched S rho t = (today S rho c W η).committee s := by
  have hΔ := E.ΔAC_pos
  have e : ∀ u, (today S rho c W η).time s 0 ≤ u → u ≤ (today S rho c W η).time s 2 →
      u / (4 * E.ΔAC) = s := fun u h1 h2 => by
    have e0 : (today S rho c W η).time s 0 = (s : Time) * (4 * E.ΔAC) := by
      change ((4 * s + 0 : Nat) : Time) * E.ΔAC = _
      push_cast
      ring
    have e2 : (today S rho c W η).time s 2 = (s : Time) * (4 * E.ΔAC) + 2 * E.ΔAC := by
      change ((4 * s + 2 : Nat) : Time) * E.ΔAC = _
      push_cast
      ring
    have h4 : (0 : Time) < 4 * E.ΔAC := by linarith
    exact le_antisymm (Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul h4 (by linarith)))
      (Int.le_ediv_of_mul_le h4 (by linarith))
  change _ = Today.watched S rho ((today S rho c W η).time s 2)
  unfold Today.watched
  rw [e t h1 h2, e _ ((today S rho c W η).time_mono s (Nat.zero_le 2)) le_rfl]

/-- **Fewer than half of a committee vote without being voters**, as far as this reaches anybody. -/
theorem few_reached (hc : Clean S rho true) (hW : 4 * E.ΔAC ≤ W)
    (hη : η ≤ 0 ∨ 2 * E.ΔAC ≤ η)
    (hcomm : rho.point.CommitteeSleepyOn (Today.watched S rho) (1 / 2) η c W 0 rho.horizon)
    (hK : ∀ s, 0 < ((today S rho c W η).committee s).card) (s : Nat) :
    2 * (Optimistic.Link.reached (run S rho hn c W η true) s).ncard <
      (↑((today S rho c W η).committee s) : Set V).ncard := by
  classical
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have h26 : time E (4 * s + 6) = (today S rho c W η).time s 2 + 4 * E.ΔAC := by
    change ((4 * s + 6 : Nat) : Time) * E.ΔAC = ((4 * s + 2 : Nat) : Time) * E.ΔAC + _
    push_cast
    ring
  rw [Set.ncard_coe_finset]
  -- a vote that reaches somebody does so within the run
  have cast : ∀ x ∈ Optimistic.Link.reached (run S rho hn c W η true) s,
      x ∈ (today S rho c W η).committee s ∧ x ∈ (today S rho c W η).others s ∧
        ∃ τ, (today S rho c W η).time s 0 ≤ τ ∧ τ ≤ rho.horizon ∧
          τ ≤ (today S rho c W η).time s 2 + 4 * E.ΔAC ∧ (rho.point.HonestAt x τ →
            ∃ u, (today S rho c W η).time s 0 ≤ u ∧ u ≤ (today S rho c W η).time s 1 ∧ u ≤ τ ∧
              (today S rho c W η).Votes s x u ∧ E.awake x u = true) := by
    rintro x ⟨hx, v, t, X, h1, h2, h3⟩
    obtain ⟨q, -, hin, hq⟩ := (mem_calls S rho hn).1 h3
    obtain ⟨hKx, hu, hcast⟩ := call_vote S rho hn c W η hc hin.1 hq
    refine ⟨hKx, hx, _, ?_, hu, ((inStep_le S rho hn hin).trans (time_mono h2)).trans_eq h26,
      fun hh => ?_⟩
    · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have h4 := hin.2
      rw [time_step] at h4
      refine (time_mono (by omega : 4 * s + 0 ≤ t)).trans ?_
      split_ifs at h4
      exacts [h4.1.le, h4.1]
    · obtain ⟨j, e, he, hem, hj⟩ := hcast hh
      obtain ⟨hvote, hrel, h0, h1, -, hwin⟩ := cast_facts S rho c W η hn hv hc.digests he hem
      exact ⟨_, h0, h1, simTraceAt_time_mono S rho hn hc.valid hj,
        ⟨Today.ballot S rho s x (Today.vote S rho s x), .inl rfl, hvote ▸ hrel⟩,
          hwin s (Nat.le_succ s) _ h0 le_rfl⟩
  exact World.few_of_cast (w := today S rho c W η) hW hη hcomm (fun _ h h' => watched_same h h')
    (hK s) cast

/-- **The same in a healthy run**, from the slots on that begin after its start. The others are
members that are faulty in the end. -/
theorem few_healthy (hc : Clean S rho true) {gst : Time}
    (hcomm : rho.point.CommitteeHealthyOn (Today.watched S rho) (1 / 2) (max gst 0) rho.horizon)
    (hK : ∀ s, 0 < ((today S rho c W 0).committee s).card) {s : Nat}
    (hs : max gst 0 ≤ time E (4 * s)) :
    2 * (Optimistic.Link.reached (run S rho hn c W 0 true) s).ncard <
      (↑((today S rho c W 0).committee s) : Set V).ncard := by
  classical
  rw [Set.ncard_coe_finset]
  refine World.few_of_healthy (w := today S rho c W 0) le_rfl hcomm hs
    (fun _ h h' => watched_same h h') (hK s) (fun _ hx => hx.1) ?_
  -- the slot begins before the run ends
  rintro ⟨_, _, v, t, X, h1, h2, h3⟩
  obtain ⟨q, -, hin, hq⟩ := (mem_calls S rho hn).1 h3
  refine le_trans ?_ (call_vote S rho hn c W 0 hc hin.1 hq).2.1
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have h4 := hin.2
  rw [time_step] at h4
  refine (time_mono (by omega : 4 * s ≤ t)).trans ?_
  split_ifs at h4
  exacts [h4.1.le, h4.1]

end Consensus.Layers.Slots.TodayRun
end
