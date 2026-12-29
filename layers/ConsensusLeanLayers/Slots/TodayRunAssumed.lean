module
public import ConsensusLeanLayers.Slots.TodayRunSwitch
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunCalls
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunMessages
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What nodes that confirm early need holds in today's engine

`assumed`, the proof of `Optimistic.Assumed` for a run of today's engine, and with it
`engineRunsWith`, for either setting of the switch.

* `ordered_votes`: the place of a voter is the cut at which it cast its vote. What a node gets
  before it votes, or with the call that makes it vote, was cast at an earlier cut (`Until`).
* `casts_once`: for the same reason no honest validator has its own vote before it votes.
* `finals_justified`: what a node finalizes, some chain that it has has justified
  (`IsStore.signs_justified`), and this chain lies below the block for which the node signs
  (`source_held`).
* `att_signed` says of votes to finalize too that they are not forged, and `parent_next` that a
  block is directly on its parent. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-! ## The order of votes -/

/-- Node `x` casts a vote of slot `s` at cut `j`. -/
private def CastsAt (S : Setup) (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (s : Nat) (x : V) (j : Nat) : Prop :=
  ∃ ℓ, (simTraceAt S rho hn).CallAt (rho.ownKey x) j (.ac ℓ) ∧ ∃ e ∈ ℓ.emits, e.msg.slot = s

/-- **What a node has when it votes was cast before**: a vote of an honest validator among its calls
until then, its own too. -/
private theorem cast_before [Ordered S rho hn] {c W η : Time} (hc : Faithful S rho on) {s k : Nat}
    {v u : V} (hk : CastsAt S rho hn (s + 1) v k)
    (hu : u ∉ rho.faultyAt ((simTraceAt S rho hn).time k)) {X : Name S rho hn}
    (hX : .vote (s + 1) u X ∈ ((run S rho hn c W η on).step v (4 * (s + 1))).take
      (Optimistic.untilVote (run S rho hn c W η on) v (s + 1))) :
    ∃ j < k, CastsAt S rho hn (s + 1) u j := by
  obtain ⟨ℓ, hℓ, e, he, hes⟩ := hk
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  rcases (voting (c := c) (W := W) (η := η) hc (startAgrees S rho hn) (callsAgree S rho hn) hℓ he
    hes).2 u X hX with hm | ⟨q, hq, hnode, hx⟩
  · obtain ⟨j, hj, ℓ', hℓ', e', he', hem⟩ := hrun.msg_unforgeable _ k _ hy hm
      (mem_honest S rho hu)
    exact ⟨j, hj, ℓ', hℓ', e', he', congrArg AC.Vote.slot hem⟩
  · obtain ⟨-, -, hcast⟩ := call_vote S rho hn c W η hc hnode hx
    obtain ⟨j, e', hvote, hem, hj⟩ := hcast fun hf => hu (rho.point.faultyAt_mono
      (simTraceAt_time_mono S rho hn hc.valid hq.le) hf)
    obtain ⟨-, ℓ', hℓ', he'⟩ := Compose.Growing.hVoteAt_iff.1 hvote
    exact ⟨j, hj.trans_lt hq, ℓ', Compose.projAC_callAt.1 hℓ', e', he',
      congrArg AC.Vote.slot hem⟩

/-- **Votes have an order**, by the cut at which each voter cast its first vote of the slot. -/
private theorem ordered_votes [Ordered S rho hn] {c W η : Time} (hc : Faithful S rho on)
    (hW : 4 * E.ΔAC ≤ W) (s : Nat) :
    ∃ place : V → Nat, ∀ v ∈ (run S rho hn c W η on).voters s,
      ∀ u ∈ (run S rho hn c W η on).voters s, ∀ X, .vote s u X ∈ ((run S rho hn c W η on).step v
        (4 * s)).take (Optimistic.untilVote (run S rho hn c W η on) v s) →
          place u < place v := by
  classical
  have hv' : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hΔ := E.ΔAC_pos
  have hW' : 0 ≤ W := by linarith
  refine ⟨fun x => if h : ∃ j, CastsAt S rho hn s x j then Nat.find h else 0,
    fun v hv u hu X hX => ?_⟩
  cases s with
  | zero =>
    -- in slot 0 no call comes before the vote
    have : Optimistic.untilVote (run S rho hn c W η on) v 0 = 0 := by
      unfold Optimistic.untilVote
      have h0 : ((run S rho hn c W η on).within v (4 * 0) 0).voted = 0 := rfl
      rw [dite_eq_left ⟨0, h0⟩]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' _ h0)
    rw [this] at hX
    exact absurd hX List.not_mem_nil
  | succ s =>
  have hex : ∃ j, CastsAt S rho hn (s + 1) v j := by
    obtain ⟨k, ℓ, e, hℓ, he, hem⟩ := cast_of_voter (hn := hn) hc hW' hv
    exact ⟨k, ℓ, hℓ, e, he, congrArg AC.Vote.slot hem⟩
  dsimp only
  rw [dite_eq_left hex]
  generalize hk : Nat.find hex = k
  have hcast : CastsAt S rho hn (s + 1) v k := hk ▸ Nat.find_spec hex
  obtain ⟨ℓ, hℓ, e, he, hes⟩ := id hcast
  -- the other voter is honest up to now
  have hhon : u ∉ rho.faultyAt ((simTraceAt S rho hn).time k) := by
    obtain ⟨hslot, T, hT, hw⟩ := vote_time hc hℓ he hes
    obtain ⟨-, -, hhor⟩ := call_up S rho hn hv' ⟨_, hℓ⟩
    refine World.view_honest (World.voter_spec hu).2.1 (?_ : _ ≤ _ + W) hhor
    have h1 : (simTraceAt S rho hn).time k ≤ time E (4 * (s + 1) + 2) :=
      hw.2.le.trans (time_le (by omega))
    have h2 : (today S rho c W η).time (s + 1) 2 = time E (4 * (s + 1) + 2) := rfl
    rw [h2]
    linarith
  obtain ⟨j, hj, h⟩ := cast_before hc hcast hhon hX
  rw [dite_eq_left ⟨j, h⟩]
  exact (Nat.find_min' _ h).trans_lt hj

/-- **An honest validator has the block that it votes for, and its vote reaches nobody before it
votes**, not even itself. This holds also if it is no voter of the slot. It has to be honest when a
node gets this vote. -/
theorem casts_once [Ordered S rho hn] {c W η : Time} (hc : Faithful S rho on) {s t : Nat}
    {u v : V} (hu : ∀ k, (simTraceAt S rho hn).IsCall (rho.ownKey v) k →
      (simTraceAt S rho hn).time k ≤ time E t → rho.point.HonestAt u ((simTraceAt S rho hn).time k))
    {X : Name S rho hn}
    (hX : .vote (s + 1) u X ∈ (run S rho hn c W η on).calls v t) :
    X ∈ ((run S rho hn c W η on).voting u s).known.chains ∧
      ∀ Y, .vote (s + 1) u Y ∉ ((run S rho hn c W η on).step u (4 * (s + 1))).take
        (Optimistic.untilVote (run S rho hn c W η on) u (s + 1)) := by
  classical
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have hnc := noCollRun_simTraceAt S rho hn hc.valid hc.digests
  obtain ⟨k, -, hin, hk⟩ := (mem_calls S rho hn).1 hX
  obtain ⟨-, -, hcast⟩ := call_vote S rho hn c W η hc hin.1 hk
  have honest : ∀ {j}, j ≤ k → u ∉ rho.faultyAt ((simTraceAt S rho hn).time j) := fun hj hf =>
    let ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 (label_of_callsOf S rho hn (List.ne_nil_of_mem hk))
    hu k ⟨ℓ, hin.1, hℓ⟩ (inStep_le S rho hn hin)
      (rho.faultyAt_mono (simTraceAt_time_mono S rho hn hc.valid hj) hf)
  obtain ⟨j, e, hvote, hem, hjk⟩ := hcast (honest le_rfl)
  obtain ⟨hy, ℓ, hℓ, he⟩ := Compose.Growing.hVoteAt_iff.1 hvote
  have hℓ' := Compose.projAC_callAt.1 hℓ
  have hes : e.msg.slot = s + 1 := congrArg AC.Vote.slot hem
  constructor
  · obtain ⟨⟨B, hB, hr, -⟩, -⟩ := Compose.Growing.cast_head_fcRoot_at hrun hnc hy ⟨hℓ, he⟩
    rw [(ac_cut hc hℓ').1] at hB
    have hB : B ∈ ((simTraceAt S rho hn).state (rho.ownKey u) j).fg.tree := hB.1
    refine ((voting (c := c) (W := W) (η := η) hc (startAgrees S rho hn) (callsAgree S rho hn) hℓ'
      he hes).1.agree.known.chains X).2 ⟨B, hB, hr.trans ?_⟩
    rw [hem]
  · intro Y hY
    have hex : ∃ j, CastsAt S rho hn (s + 1) u j := ⟨j, ℓ, hℓ', e, he, hes⟩
    obtain ⟨i, hi, h⟩ := cast_before hc (Nat.find_spec hex)
      (honest ((Nat.find_min' hex ⟨ℓ, hℓ', e, he, hes⟩).trans hjk)) hY
    exact Nat.find_min hex hi h

/-! ## Votes to finalize -/

/-- **An honest validator votes to finalize only what a chain that it has justified.** -/
theorem finals_justified [Ordered S rho hn] {c W η : Time} (hc : Faithful S rho on) {u : V}
    {T : Nat} {p : Nat × Name S rho hn} (hp : p ∈ finals S rho hn u T) :
    ∃ i, (run S rho hn c W η on).OwnFirst u T i ∧
      let m := (run S rho hn c W η on).within u T i
      ∃ b ∈ m.known.chains, ((∃ L ∈ (protocol S rho hn c W η on).keeper.holds m.locks (T / 4),
          b ≤ L.block) ∨ b ≤ m.known.root) ∧ (text S rho hn).justified b = some p := by
  obtain ⟨k, a, ⟨C, hk⟩, ht, q, hfin, rfl⟩ := hp
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have hy := simTraceAt_call_honest S rho hn hc.valid hk
  obtain ⟨hatt, -⟩ := simTraceAt_cutLaw S rho hn hc.valid _ _ _ hk
  obtain ⟨j, rfl, ℓ, hℓ, hto, htj, hsrc, hfg⟩ := Compose.Growing.attest_source hrun hy hk
  obtain ⟨i, hi, hK, hL⟩ := (readsAgree (startAgrees S rho hn) (callsAgree S rho hn)).signing
    c W η hc u T j ℓ hℓ hto (htj.trans ht)
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid j
  have hle := fun i (hi : i < j) => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hi)
  have hyj := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hs := sees_at hc ⟨_, hℓ⟩ hK
  have held := source_held hc hℓ (htj.trans ht) hK hL hsrc
  rw [(ac_cut hc hℓ).1] at hsrc
  rw [hfg] at hatt
  obtain ⟨hCv, -⟩ := AC.toFG_source_below_lock_or_finalized hs.ok hsrc
  obtain ⟨B, hB, hBC, hj⟩ := (isStore hc h0 hle hyj).signs_justified (sound hc) hCv.1.1 hatt hfin
  have hle' : (⟨B.root⟩ : Name S rho hn) ≤ ⟨C.root⟩ :=
    (below_iff hc h0 hle hyj hCv.1.1).2 ⟨B, hB, rfl, hBC⟩
  exact ⟨i, hi, ⟨B.root⟩, (hK.chains _).2 ⟨B, hB, rfl⟩, held.imp (fun ⟨L, h1, h2⟩ =>
    ⟨L, h1, hle'.trans h2⟩) hle'.trans_eq, hj⟩

/-! ## All together -/

/-- **A block is directly on its parent.** -/
theorem direct_parent [Ordered S rho hn] (hc : Faithful S rho on) {b : Name S rho hn} (hb : b ≠ ⊥) :
    ((text S rho hn).proposal b).parent ⋖ b := by
  refine ⟨((textValid (hn := hn) hc).proposes b hb).2, fun a h1 h2 => ?_⟩
  rcases parent_next hc h1.le h2.le with h | h
  · exact h1.ne h.symm
  · exact h2.ne h

/-- **What nodes that confirm early need holds in today's engine**, for its quorum rule. -/
theorem assumed [Ordered S rho hn] {c W η : Time} (hc : Faithful S rho true) (hW : 4 * E.ΔAC ≤ W) :
    Optimistic.Assumed (run S rho hn c W η true)
      (fun s => ↑((today S rho c W η).committee s)) (finals S rho hn) (counts S rho hn) where
  members s := by
    classical
    rintro x (hx | hx)
    · exact (World.voter_spec hx).1
    · have hx : x ∈ (today S rho c W η).others s := hx
      unfold World.others at hx
      split_ifs at hx
      · exact (Finset.mem_inter.1 hx).2
      · exact (Finset.mem_inter.1 (Finset.mem_sdiff.1 hx).1).2
  peopled s := by
    rw [Set.ncard_coe_finset, ← committee_size (hn := hn) c W η hc s]
    exact S.committeeSize_pos (pubOf E) hn
  direct _ hb := direct_parent hc hb
  order s := ordered_votes hc hW s
  casts _ _ hu _ _ _ hX := casts_once hc (fun _ hk _ hf => hu (rho.faultyAt_mono
    (call_up S rho hn ⟨hc.valid, hc.signed⟩ hk).2.2 hf)) hX
  justified _ _ _ _ hp :=
    let ⟨i, h1, b, h2, h3, h4⟩ := finals_justified hc hp
    ⟨i, h1, b, h2, h3, (Reading.justifies (sound hc) h4).2.2⟩
  unforged v t b hb u hu p hp := by
    obtain ⟨a, ha, q, hq, hpa⟩ := hp
    obtain ⟨hu', rfl⟩ := Prod.mk.inj hpa
    obtain ⟨t', ht, j, hj, hjt⟩ := att_signed S rho hn c W η hc v t b hb u
      (fun _ hτ _ hf => hu (rho.faultyAt_mono hτ hf)) ha hu'
    exact ⟨t', ht, j, a, hj, hjt, q, hq, rfl⟩
  genesis := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨a, ha, -⟩
    exact absurd (onChain_genesis hc ▸ ha) (Set.notMem_empty a)

/-- `assumed` for a fixed set, where two thirds are enough. -/
theorem stockAssumed [Ordered S rho hn] {c W η : Time} (hc : Clean S rho true)
    (hW : 4 * E.ΔAC ≤ W) : Optimistic.Assumed (run S rho hn c W η true)
      (fun s => ↑((today S rho c W η).committee s)) (finals S rho hn) :=
  { assumed hc hW with
    justified := fun u hu t p hp =>
      let ⟨i, h1, b, h2, h3, h4⟩ := (assumed hc hW).justified u hu t p hp
      ⟨i, h1, b, h2, h3, (stock hc).enough (sound hc.toFaithful) _ _ h4⟩ }

/-- **A run of today's engine is a run of nodes**, with either setting of the switch. -/
theorem engineRunsWith : EngineRunsWith S rho hn on := by
  intro c W η hc hW hη
  obtain ⟨o, h1, h2, h3⟩ := engineRuns c W η hc hW hη
  refine ⟨o, h1, h2, h3, fun h => ?_⟩
  subst h
  exact stockAssumed hc hW

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineRunsWith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineRunsWith
end
