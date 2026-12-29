module
public import ConsensusLeanLayers.Slots.TodayRunTurns
import ConsensusLeanLayers.Slots.TodayRunCatchUp
import ConsensusLeanLayers.Check.TodayCallsNewest
import ConsensusLeanLayers.Check.TodayCallsStep
import ConsensusLeanLayers.Slots.MapFull
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunHeads
import ConsensusLeanLayers.Slots.TodayProof
import ConsensusLeanLayers.Slots.TodayRunHealthySlots
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A healthy run of today's engine meets the conditions of `Today.Growing`

`growing` puts together what is proved of its messages, its state transition and its signatures. New
here is only that voters are more than half of a committee: in a healthy run each member is ready,
and then it votes, or it is faulty and counts among the others (`World.healthyFull`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Finality Layers.Today

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {A : HealthyAssumptions S}
  {gst W till : Time} {s₀ : Nat} {on : Bool} [Ordered S rho hn]

/-- **The votes for finality of a healthy run**: a turn to sign comes within today's gap, and a vote
arrives within today's slow delay and the wait to release it. -/
noncomputable abbrev votes (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (A : HealthyAssumptions S) (W : Time)
    (on : Bool := false) : FinalityRun V (Name S rho hn) :=
  gadget S rho hn (delays rho (healthyAdvert A).params.catchUp) W 0 A.signGap
    (A.fgDelay + A.releaseGap) on

/-- **What enough votes decided was signed before**, by somebody who was honest then. -/
private theorem signed_first (hc : Faithful S rho on) (hF : NoneAlone S rho hn) {c η : Time} {v : V}
    {t : Nat} {b : Name S rho hn} (hb : b ∈ (run S rho hn c W η on).paper.has v t)
    {p : Nat × Name S rho hn}
    (hp : (text S rho hn).record.Decided (text S rho hn).justified (counts S rho hn) b p) :
    ∃ t' < t, ∃ u ∈ honestBy rho t', ∃ x ∈ sendsAt S rho hn u t', x.height = p.1 ∧
      x.block = p.2 := by
  rcases TodayCalls.from_blocks (TodayCalls.at_fine v t) hb with rfl | ⟨τ, h1, h2⟩
  · exact absurd hp (Reading.undecided_genesis (sound hc))
  · obtain ⟨t', h3, u, hu, j, a, hs, ht, rfl⟩ := decided_signed hc hF hp h2
    exact ⟨t', by omega, u, hu, _, ⟨j, a, hs, ht, rfl⟩, rfl, rfl⟩

/-- **When a leader proposes, those then honest are enough** for the next block. -/
private theorem honest_enough (hc : Faithful S rho on) (hQ : Counted S rho hn till) {c η : Time}
    (hf : (run S rho hn c W η on).Follows) {s : Nat} (hz : time E (4 * (s + 1)) ≤ till)
    (hzh : till ≤ rho.horizon)
    {p : V} {Q : Chain.Proposal V (Name S rho hn)}
    (hl : (p, Q) ∈ (run S rho hn c W η on).leaders (s + 1)) {T : Set V}
    (hT : honestBy rho (4 * (s + 1)) ⊆ T) : Reading.tested Q.parent T := by
  classical
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  obtain ⟨B, k, hBh, rfl, -, -, hB, hpos, hk⟩ := own_block hc hf hl
  obtain ⟨hX, P, hpar, hP⟩ := own_parent hc hB hpos
  have hy := simTraceAt_call_honest S rho hn hc.valid hB
  have h0 := hrun.time_nonneg k
  have hle := fun q (hq : q < k) => hrun.time_mono hq.le
  have h := hQ.pass _ k B P hy (hk.trans_le hz) hX hP hpar
  rw [(proposal_eq hc hBh).2.2, hpar, Option.getD_some]
  refine ⟨_, (chain_eq hc h0 hle hy hP).symm ▸ h, fun (v : Fin (Fintype.card V)) hv => hT ?_⟩
  have h1 : v ∈ honestKeysAt S rho ((simTraceAt S rho hn).time k) :=
    ((@Finset.mem_filter _ _ (_) _ _).1 hv).2
  rw [mem_honestKeysAt_iff, min_eq_left ((hk.trans_le hz).trans hzh), hk] at h1
  exact h1

/-- **A healthy run of today's engine meets the conditions under which finality grows**, from the
slot when readers are ready until the time of any step `z` that the run reaches. -/
theorem growing (hc : Faithful S rho on) (hQ : Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W)
    {X : (healthyAdvert A).Idx} (L : ServiceRun S rho A X gst s₀ W till) {z : Nat}
    (hz : time E z ≤ till) :
    let c := delays rho (healthyAdvert A).params.catchUp
    let r := healthyRun S rho hn A W on
    BackedGrowing (fun s => ↑((today S rho c W 0).committee s)) (locksOf on r) r.paper
      (text S rho hn).record (text S rho hn).justified r.knows (honestBy rho)
      (votes S rho hn A W on) (counts S rho hn) Reading.tested s₀ z := by
  intro c r
  have h := L.service
  have hr := L.ready
  have hΔ := E.ΔAC_pos
  have hV := textValid (hn := hn) hc
  have hf := engineFollows (hn := hn) hc (c := c) hW (.inl le_rfl)
  have le_z : ∀ {t}, t ≤ z → time E t ≤ till := fun h => (time_le h).trans hz
  have le_h : ∀ {t}, t ≤ z → time E t ≤ rho.horizon := fun h => (le_z h).trans L.service.within
  constructor
  · exact members_in (on := on)
  · intro s hs hsz
    have full := World.healthyFull
      (w := today S rho (delays rho (healthyAdvert A).params.catchUp) W 0) le_rfl
      (by change 0 ≤ W; linarith)
      (World.ready_subset (todaySends V E S rho _ W 0 hc.valid hc.signed hc.digests
        (by linarith) (by
          change 6 * E.ΔAC ≤ catchUp rho
          linarith [catchUp_ge (rho := rho)])) (le_h hsz))
      (fun v t h1 h2 => h.awake v t h1 (h2.trans (le_z hsz)))
      (hr.trans (time_le (E := E) (by omega : 4 * s₀ ≤ 4 * s + 0)))
      (le_h hsz)
    have h1 : ((today S rho c W 0).committee s).card ≤ ((today S rho c W 0).voters s).card +
        ((today S rho c W 0).others s).card :=
      (Finset.card_le_card full).trans (Finset.card_union_le _ _)
    have h2 : (r.others s).ncard < (r.voters s).ncard := by
      have := serviceGood hc hW L hs (le_h hsz)
      cases on with
      | false => exact this.majority
      | true => exact this.1.majority
    change ((today S rho c W 0).others s : Set V).ncard <
      ((today S rho c W 0).voters s : Set V).ncard at h2
    change ((today S rho c W 0).committee s : Set V).ncard <
      2 * ((today S rho c W 0).voters s : Set V).ncard
    simp only [Set.ncard_coe_finset] at h2 ⊢
    exact lt_of_le_of_lt h1 (by omega)
  · -- a voter counts, since it stays honest until then
    intro s hs hsz
    have h2 : (r.others s).ncard < (r.voters s).ncard := by
      have := serviceGood hc hW L hs (le_h (by omega))
      cases on with
      | false => exact this.majority
      | true => exact this.1.majority
    obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).1 ((Nat.zero_le _).trans_lt h2)
    refine ⟨u, .inl (all_up hc h (since_ready hr (by omega)) (le_z hsz)
      (World.view_honest (World.voter_spec hu).2.1 (?_ : _ ≤ _ + W) (le_h hsz)))⟩
    have h4 : time E (4 * s + 6) = time E (4 * s + 2) + 4 * E.ΔAC := by
      unfold time
      push_cast
      ring
    have h5 : (today S rho c W 0).time s 2 = time E (4 * s + 2) := rfl
    rw [h4, h5]
    linarith
  · exact binds hc hQ
  · exact fun _ _ => honestBy_mono
  · -- what decided was signed before
    exact fun v t b hb p hp => signed_first hc hQ.faulty hb hp
  · exact fun s hs p Q hl T hT => honest_enough hc hQ hf (le_z hs)
      L.service.within hl hT
  · intro s p Q hQ
    obtain ⟨B, -, hB, -, hb, hBs, -⟩ := own_block hc hf hQ
    change slotOf S rho hn Q.block = _
    rw [hb, slotOf_eq hc hB, hBs]
    intro e
    have h1 := (proposal_eq hc hB).1
    rw [show (⟨B.root⟩ : Name S rho hn) = ⊥ from Name.ext e, hV.genesis.2, hBs] at h1
    exact absurd h1 (Nat.succ_ne_zero s).symm
  · exact moves hc rfl rfl rfl
  · refine ⟨signedByRules hc (honest := honestBy rho)
      (fun _ _ hu _ _ hτ hf => hu (rho.faultyAt_mono hτ hf)) hV hW hf _ _, ?_, ?_, ?_, ?_⟩
    · intro s d hs _ hd u hu
      exact .inl (all_up hc h (since_ready hr (by omega)) (le_z hd) hu)
    · intro t ht htz u hu
      exact turns hc h hu (since_ready hr (by omega)) (le_z htz)
    · intro t ht htz u hu htu j h1 h2 C hw hcr hcr' ho
      exact highest hc hV hf h hr hz hu ht htz htu h1 h2 hw hcr hcr' (by cases on <;> exact ho)
    · intro s hs p Q hQ u hu t ht x hx hh he
      exact carried hc hV hf h hr (le_z hs) hQ hu ht hx hh he
  · exact fun v t => (TodayCalls.newest hV (sole hc hQ) (final_justified hc) rfl r v t).1

/-- **`Today.Growing` for a fixed set**, where who is honest at the end counts. -/
theorem stockGrowing (hc : Clean S rho on) (hW : 4 * E.ΔAC ≤ W) {X : (healthyAdvert A).Idx}
    (L : LedRun S rho A X gst s₀) {z : Nat} (hz : time E z ≤ rho.horizon) :
    let c := delays rho (healthyAdvert A).params.catchUp
    let r := healthyRun S rho hn A W on
    Growing (fun s => ↑((today S rho c W 0).committee s)) (locksOf on r) r.paper
      (text S rho hn).record (text S rho hn).justified r.knows r.honest (votes S rho hn A W on)
      s₀ z := by
  intro c r
  have G := growing (hn := hn) hc.toFaithful (quorate hc L.healthy) hW (L.service hW) hz
  obtain ⟨few, most⟩ := fewOffend (hn := hn) A gst W hc L.healthy
  have still : ∀ {t}, t ≤ z → r.honest ⊆ honestBy rho t := fun ht _ hu hf =>
    hu (rho.faultyAt_mono ((time_le ht).trans hz) hf)
  exact
    { members := G.members, half := G.half, few := few, slots := G.slots, newest := G.newest
      moves := stockMoves hc rfl rfl rfl
      most := by
        have h1 : ((rho.faultyAt rho.horizon).card : ℚ) < 1 / 3 * (Fintype.card V : ℚ) :=
          L.healthy.2.1.1
        have h2 : 3 * ((rho.faultyAt rho.horizon).card : ℚ) < Fintype.card V := by linarith
        have h3 : 3 * (rho.faultyAt rho.horizon).card < Fintype.card V := by exact_mod_cast h2
        have e : r.honestᶜ = ↑(rho.faultyAt rho.horizon) := Set.ext fun v => not_not
        rw [e, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
        exact h3.le
      signing :=
        { signedByRules hc.toFaithful (honest := fun _ => r.honest)
            (fun _ _ hu _ hτ _ hf => hu (rho.faultyAt_mono hτ hf))
            (textValid (hn := hn) hc.toFaithful) hW
            (engineFollows (hn := hn) hc.toFaithful hW (.inl le_rfl)) _ _ with
          awake := fun s d h1 h2 h3 => (still h3).trans (G.signing.awake s d h1 h2 h3)
          turns := fun t h1 h2 u hu => G.signing.turns t h1 h2 u (still h2 hu)
          highest := fun t h1 h2 u hu => G.signing.highest t h1 h2 u (still h2 hu)
          carried := fun s h1 p Q hl u hu => G.signing.carried s h1 p Q hl u (still h1 hu) } }

end Consensus.Layers.Slots.TodayRun
end
