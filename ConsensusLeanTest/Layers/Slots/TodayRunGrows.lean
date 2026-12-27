module
public import ConsensusLeanTest.Layers.Slots.TodayRunTurns
import ConsensusLeanTest.Layers.Check.TodayCallsNewest
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLeanTest.Layers.Slots.TodayRunEngine
import ConsensusLeanTest.Layers.Slots.TodayRunHeads
import ConsensusLeanTest.Layers.Slots.TodayProof
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryProof
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A healthy run of today's engine meets the conditions of `Today.Growing`

`growing` puts together what is proved of its messages, its state transition and its signatures. New
here is only that voters are more than half of a committee: in a healthy run each member is ready,
and then it votes, or it is faulty and counts among the others (`World.healthyFull`). -/

namespace Consensus.Layers.Slots.World

variable {V M B : Type} {w : World V M B} [Fintype V] [DecidableEq V]

/-- **In a healthy run each committee member votes, or counts among the others.** -/
theorem healthyFull {β : ℚ} {g : Time} (hb : w.back ≤ 0) (ha : 0 ≤ w.ahead) (hS : w.Sends)
    (hH : w.point.HealthyOn β g w.point.horizon) {s : Nat}
    (hs : max g 0 + w.catchUp + 1 ≤ w.time s 0) (hz : w.time s 2 ≤ w.point.horizon) :
    w.committee s ⊆ w.voters s ∪ w.others s := by
  intro x hx
  have h02 := w.time_mono s (show 0 ≤ 2 by omega)
  by_cases hF : (w.view s).HonestAt x (w.time s 2)
  · refine Finset.mem_union_left _ (ready_subset hS hz (Finset.mem_inter.2 ⟨?_, hx⟩))
    have hr : (w.view s).Ready w.catchUp x (w.time s 2) := by
      refine ⟨hF, fun u hu hu' => hH.2 x u ?_ (hu'.trans hz)
        (view_honest hF (hu'.trans (by linarith)) (hu'.trans hz))⟩
      have := le_max_right 0 (w.time s 2 - w.catchUp - 1)
      linarith
    simpa [EnvPoint.readyAt] using hr
  · refine Finset.mem_union_right _ ?_
    unfold others
    rw [ite_eq_left hb]
    exact Finset.mem_inter.2 ⟨not_not.1 hF, hx⟩

end Consensus.Layers.Slots.World

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Finality Layers.Today

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {A : ContractAssumptions S}
  {gst W : Time} {s₀ : Nat} {on : Bool} [Ordered S rho hn]

/-- **The votes for finality of a healthy run**: a turn to sign comes within today's gap, and a vote
arrives within today's slow delay and the wait to release it. -/
noncomputable abbrev votes (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (A : ContractAssumptions S) (W : Time)
    (on : Bool := false) : FinalityRun V (Name S rho hn) :=
  gadget S rho hn (delays rho (goldilocksAdvert A).params.catchUp) W 0 A.signGap
    (A.fgDelay + A.releaseGap) on

/-- **A healthy run of today's engine meets the conditions under which finality grows**, from the
slot when readers are ready until the time of any step `z` that the run reaches. -/
theorem growing (hc : Clean S rho on) (hW : 4 * E.ΔAC ≤ W)
    {X : (goldilocksAdvert A).Idx} (L : LedRun S rho A X gst s₀) {z : Nat}
    (hz : time E z ≤ rho.horizon) :
    let c := delays rho (goldilocksAdvert A).params.catchUp
    let r := healthyRun S rho hn A W on
    Growing (fun s => ↑((today S rho c W 0).committee s)) (locksOf on r) r.paper
      (text S rho hn).record (text S rho hn).justified r.knows r.honest (votes S rho hn A W on)
      s₀ z := by
  intro c r
  have h := L.healthy
  have hr := L.ready
  have hΔ := E.ΔAC_pos
  obtain ⟨_, hV, hf, -⟩ := engineRuns (S := S) (rho := rho) (hn := hn)
    (delays rho (goldilocksAdvert A).params.catchUp) W 0 hc hW (.inl le_rfl)
  obtain ⟨few, -⟩ := fewOffend A gst W hc h
  have le_z : ∀ {t}, t ≤ z → time E t ≤ rho.horizon := fun h => (time_le h).trans hz
  constructor
  · exact members_in (on := on)
  · intro s hs hsz
    have full := World.healthyFull
      (w := today S rho (delays rho (goldilocksAdvert A).params.catchUp) W 0) le_rfl
      (by change 0 ≤ W; linarith)
      (todaySends V E S rho _ W 0 hc.valid hc.signed hc.digests (by linarith) (by
          change 6 * E.ΔAC ≤ ((19 : Nat) : Time) * E.ΔAC
          push_cast
          linarith)) h.2.1 (hr.trans (time_le (E := E) (by omega : 4 * s₀ ≤ 4 * s + 0)))
      (le_z hsz)
    have h1 : ((today S rho c W 0).committee s).card ≤ ((today S rho c W 0).voters s).card +
        ((today S rho c W 0).others s).card :=
      (Finset.card_le_card full).trans (Finset.card_union_le _ _)
    have h2 : (r.others s).ncard < (r.voters s).ncard := by
      have := healthyGood A X gst W s₀ hc hW L s hs (le_z hsz)
      cases on with
      | false => exact this.majority
      | true => exact this.1.majority
    change ((today S rho c W 0).others s : Set V).ncard <
      ((today S rho c W 0).voters s : Set V).ncard at h2
    change ((today S rho c W 0).committee s : Set V).ncard <
      2 * ((today S rho c W 0).voters s : Set V).ncard
    simp only [Set.ncard_coe_finset] at h2 ⊢
    exact lt_of_le_of_lt h1 (by omega)
  · exact few
  · have h1 : ((rho.faultyAt rho.horizon).card : ℚ) < 1 / 3 * (Fintype.card V : ℚ) := h.2.1.1
    have h2 : 3 * ((rho.faultyAt rho.horizon).card : ℚ) < Fintype.card V := by linarith
    have h3 : 3 * (rho.faultyAt rho.horizon).card < Fintype.card V := by exact_mod_cast h2
    have e : r.honestᶜ = ↑(rho.faultyAt rho.horizon) := Set.ext fun v => not_not
    rw [e, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
    exact h3.le
  · intro s p Q hQ
    obtain ⟨B, -, hB, -, hb, hBs, -⟩ := own_block hc hf hQ
    change slotOf S rho hn Q.block = _
    rw [hb, slotOf_eq hc hB, hBs]
    intro e
    have h1 := (proposal_eq hc hB).1
    rw [show (⟨B.root⟩ : Name S rho hn) = ⊥ from Name.ext e, hV.genesis.2, hBs] at h1
    exact absurd h1 (Nat.succ_ne_zero s).symm
  · exact moves hc rfl rfl rfl
  · refine ⟨signedByRules hc hV hW hf _ _, ?_, ?_, ?_, ?_⟩
    · intro s d hs _ hd u hu
      exact .inl (all_up hc h (since_ready hr (by omega)) (le_z hd) hu)
    · intro u hu t ht htz
      exact turns hc h hu (since_ready hr (by omega)) (le_z htz)
    · intro u hu t ht htz htu j h1 h2 C hw hcr hcr' ho
      exact highest hc hV hf h hr hz hu ht htz htu h1 h2 hw hcr hcr' (by cases on <;> exact ho)
    · intro s hs p Q hQ u hu t ht x hx hh he
      exact carried hc hV hf h hr (le_z hs) hQ hu ht hx hh he
  · exact fun v t => (TodayCalls.newest hV few (final_justified hc) rfl r v t).1

end Consensus.Layers.Slots.TodayRun
end
