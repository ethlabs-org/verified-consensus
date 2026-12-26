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
  have hΔ := E.ΔAC_pos
  have h02 : (today S rho c W η).time s 2 = (today S rho c W η).time s 0 + 2 * E.ΔAC := by
    change ((4 * s + 2 : Nat) : Time) * E.ΔAC = ((4 * s + 0 : Nat) : Time) * E.ΔAC + _
    push_cast
    ring
  have h26 : time E (4 * s + 6) = (today S rho c W η).time s 2 + 4 * E.ΔAC := by
    change ((4 * s + 6 : Nat) : Time) * E.ΔAC = ((4 * s + 2 : Nat) : Time) * E.ΔAC + _
    push_cast
    ring
  have h01 : (today S rho c W η).time s 1 = (today S rho c W η).time s 0 + E.ΔAC :=
    (today S rho c W η).time_succ s 0
  have h00 := (today S rho c W η).time_nonneg s 0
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
  rcases (Optimistic.Link.reached (run S rho hn c W η true) s).eq_empty_or_nonempty with
    he | ⟨y, hy⟩
  · rw [he, Set.ncard_empty]
    exact hK s
  -- the moment at which the condition is used
  have hz : (today S rho c W η).time s 0 ≤ rho.horizon :=
    let ⟨_, _, _, h1, h2, _⟩ := cast y hy; h1.trans h2
  let h := min ((today S rho c W η).time s 2) rho.horizon
  have hh0 : (today S rho c W η).time s 0 ≤ h := le_min (by linarith) hz
  have hh2 : h ≤ (today S rho c W η).time s 2 := min_le_left _ _
  have hview : rho.point.lookAhead W ((today S rho c W η).time s 2) = rho.point.lookAhead W h := by
    change min (_ + W) rho.horizon = min (min _ rho.horizon + W) rho.horizon
    rcases le_total ((today S rho c W η).time s 2) rho.horizon with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h', min_eq_right (by linarith), min_eq_right (by linarith)]
  have hcond := hcomm h (h00.trans hh0) (min_le_right _ _)
  rw [watched_same hh0 hh2] at hcond
  have hcond := hcond (Finset.card_pos.1 (hK s))
  dsimp only at hcond
  generalize hq : rho.point.retain (rho.point.lookAhead W h) = q at hcond
  have hvw : (today S rho c W η).view s = q := by
    rw [← hq, ← hview]
    rfl
  -- who is ready then is a voter, and voters are none of the others
  have ready_voter : ∀ x ∈ Optimistic.Link.reached (run S rho hn c W η true) s,
      x ∉ q.readyAt c h ∧ (x ∈ q.faultyAt h ∨ 0 < η ∧ x ∈ q.awakeIn (max 0 (h - η)) h) := by
    intro x hx
    obtain ⟨hKx, ho, τ, t1, t2, t3, hcast⟩ := cast x hx
    have hnv : x ∉ (today S rho c W η).voters s ∧ (η ≤ 0 → x ∈ q.faultyAt h) := by
      unfold World.others at ho
      split_ifs at ho with hb
      · rw [hvw] at ho
        have ho : x ∈ q.faultyAt h := by
          have := (Finset.mem_inter.1 ho).1
          rw [← hq] at this ⊢
          exact this
        refine ⟨fun hvo => ?_, fun _ => ho⟩
        have := (World.voter_spec hvo).2.1
        rw [hvw] at this
        rw [← hq] at this ho
        exact this ho
      · exact ⟨(Finset.mem_sdiff.1 ho).2, fun h => absurd h hb⟩
    by_cases hf : x ∈ q.faultyAt h
    · refine ⟨fun hr => ?_, .inl hf⟩
      have hr : q.Ready c x h := by simpa [EnvPoint.readyAt] using hr
      exact hr.1 hf
    have hb : 0 < η := not_le.1 fun hb => hf (hnv.2 hb)
    have hhon : rho.point.HonestAt x τ := fun hf' => hf (by
      rw [← hq]
      refine rho.point.faultyAt_mono (le_min ?_ t2) hf'
      rcases le_total ((today S rho c W η).time s 2) rho.horizon with h' | h'
      · rw [show h = _ from min_eq_left h']
        linarith
      · rw [show h = _ from min_eq_right h']
        linarith)
    obtain ⟨u, u1, u2, u3, u4, u5⟩ := hcast hhon
    have uh : u ≤ h := le_min (by linarith) (u3.trans t2)
    refine ⟨fun hr => hnv.1 ?_, .inr ⟨hb, ?_⟩⟩
    · have hr : q.Ready c x h := by simpa [EnvPoint.readyAt] using hr
      refine (today S rho c W η).mem_voters.2 ⟨hKx, ?_, ⟨u, u2, u4⟩, .inr fun a a1 a2 => ?_⟩
      · rw [hvw]
        intro h'
        refine hf ?_
        rw [← hq] at h' ⊢
        exact h'
      · have := hr.2 a ((max_le_max le_rfl ?_).trans a1) (a2.trans hh0)
        · rw [← hq] at this
          exact this
        · change h - c - 1 ≤ (today S rho c W η).time s 2 - c - 1
          linarith
    · simp only [EnvPoint.awakeIn, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨u, max_le (h00.trans u1) ?_, uh, fun h' => hf ?_, ?_⟩
      · have := hη.resolve_left (not_le.2 hb)
        linarith
      · rw [← hq] at h' ⊢
        exact h'
      · rw [← hq]
        exact u5
  -- so they are part of the rest of the committee
  let U : Finset V := (if η ≤ 0 then q.readyAt c h ∪ q.faultyAt h else
    q.readyAt c h ∪ q.awakeIn (max 0 (h - η)) h ∪ q.faultyAt h) ∩ (today S rho c W η).committee s
  have hU : (1 / 2 : ℚ) * (U.card : ℚ) <
      ((q.readyAt c h ∩ (today S rho c W η).committee s).card : ℚ) := by
    dsimp only [U]
    split_ifs at hcond ⊢ with hb
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hcond
      rw [Finset.union_inter_distrib_right]
      exact_mod_cast Finset.card_union_le _ _
    · exact hcond
  have hRU : q.readyAt c h ∩ (today S rho c W η).committee s ⊆ U := by
    refine Finset.inter_subset_inter_right ?_
    split_ifs
    · exact Finset.subset_union_left
    · exact Finset.subset_union_left.trans Finset.subset_union_left
  have key := (World.outnumber le_rfl hRU Finset.inter_subset_right hU).2
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) key
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _)
  obtain ⟨h1, h2⟩ := ready_voter x hx
  refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨?_, (cast x hx).1⟩,
    fun h => h1 (Finset.mem_inter.1 h).1⟩)
  split_ifs with hb
  · exact Finset.mem_union_right _ (h2.resolve_right fun h => absurd h.1 (not_lt.2 hb))
  · rcases h2 with h2 | h2
    · exact Finset.mem_union_right _ h2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2.2)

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
  rcases (Optimistic.Link.reached (run S rho hn c W 0 true) s).eq_empty_or_nonempty with he | hne
  · rw [he, Set.ncard_empty]
    exact hK s
  -- the slot begins before the run ends
  obtain ⟨_, _, v, t, X, h1, h2, h3⟩ := hne
  obtain ⟨q, -, hin, hq⟩ := (mem_calls S rho hn).1 h3
  have hz : time E (4 * s) ≤ rho.horizon := by
    refine le_trans ?_ (call_vote S rho hn c W 0 hc hin.1 hq).2.1
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h4 := hin.2
    rw [time_step] at h4
    refine (time_mono (by omega : 4 * s ≤ t)).trans ?_
    split_ifs at h4
    exacts [h4.1.le, h4.1]
  have h := hcomm (time E (4 * s)) hs hz
  have hw : Today.watched S rho (time E (4 * s)) = (today S rho c W 0).committee s :=
    watched_same le_rfl ((today S rho c W 0).time_mono s (Nat.zero_le 2))
  rw [hw] at h
  have h := h (Finset.card_pos.1 (hK s))
  have h5 : 2 * (rho.point.faultyAt rho.horizon ∩ (today S rho c W 0).committee s).card <
      ((today S rho c W 0).committee s).card := by
    have : (2 : ℚ) * (rho.point.faultyAt rho.horizon ∩ (today S rho c W 0).committee s).card <
        ((today S rho c W 0).committee s).card := by linarith
    exact_mod_cast this
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) h5
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _)
  have hx : x ∈ (today S rho c W 0).others s := hx.1
  unfold World.others at hx
  rw [ite_eq_left (show (today S rho c W 0).back ≤ 0 from le_rfl)] at hx
  obtain ⟨h6, h7⟩ := Finset.mem_inter.1 hx
  exact Finset.mem_coe.2 (Finset.mem_inter.2 ⟨rho.point.faultyAt_mono (min_le_right _ _) h6, h7⟩)

end Consensus.Layers.Slots.TodayRun
end
