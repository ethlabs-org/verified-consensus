module
public import ConsensusLeanTest.Layers.Slots.TodayRunSwitch
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLeanTest.Layers.Slots.TodayRunCalls
import ConsensusLeanTest.Layers.Slots.TodayRunEngine
import ConsensusLeanTest.Layers.Slots.TodayRunMessages
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client

public section

/-! # What nodes that confirm early need holds in today's engine

`assumed`, the proof of `Optimistic.Assumed` for a run of today's engine, and with it
`engineRunsWith`, for either setting of the switch.

* `ordered_votes`: the place of a voter is the cut at which it cast its vote. What a node gets
  before it votes, or with the call that makes it vote, was cast at an earlier cut (`Until`).
* `finals_justified`: today's node names the pair that the state at the entry of its chain has
  justified last, or one that is pending there. The library says that some block of the store has
  justified this pair last (`pending_justified`).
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

/-- **Votes have an order**, by the cut at which each voter cast its first vote of the slot. -/
private theorem ordered_votes [Ordered S rho hn] {c W η : Time} (hc : Clean S rho on)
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
  obtain ⟨ℓ, hℓ, e, he, hes⟩ : CastsAt S rho hn (s + 1) v k := hk ▸ Nat.find_spec hex
  have hrun := simTraceAt_goldilocksRun S rho hn hv'
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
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
  suffices key : ∃ j < k, CastsAt S rho hn (s + 1) u j by
    obtain ⟨j, hj, h⟩ := key
    rw [dite_eq_left ⟨j, h⟩]
    exact (Nat.find_min' _ h).trans_lt hj
  rcases (voting (c := c) (W := W) (η := η) hc (startAgrees S rho hn) (callsAgree S rho hn) hℓ he
    hes).2 u X hX with hm | ⟨q, hq, hnode, hx⟩
  · obtain ⟨j, hj, ℓ', hℓ', e', he', hem⟩ := hrun.msg_unforgeable _ k _ hy hm
      (mem_honest S rho hhon)
    exact ⟨j, hj, ℓ', hℓ', e', he', congrArg AC.Vote.slot hem⟩
  · obtain ⟨-, -, hcast⟩ := call_vote S rho hn c W η hc hnode hx
    obtain ⟨j, e', hvote, hem, hj⟩ := hcast fun hf => hhon (rho.point.faultyAt_mono
      (simTraceAt_time_mono S rho hn hc.valid hq.le) hf)
    obtain ⟨-, ℓ', hℓ', he'⟩ := Compose.Growing.hVoteAt_iff.1 hvote
    exact ⟨j, hj.trans_lt hq, ℓ', Compose.projAC_callAt.1 hℓ', e', he',
      congrArg AC.Vote.slot hem⟩

/-! ## Votes to finalize -/

/-- **An honest validator votes to finalize only what a chain that it has justified.** -/
private theorem finals_justified [Ordered S rho hn] {c W η : Time} (hc : Clean S rho on) {u : V}
    {T : Nat} {p : Nat × Name S rho hn} (hp : p ∈ finals S rho hn u T) :
    ∃ i, (run S rho hn c W η on).OwnFirst u T i ∧
      ∃ b ∈ ((run S rho hn c W η on).within u T i).known.chains, Finality.Record.Passed
        (Finality.twoThirds V (Name S rho hn)) ((text S rho hn).record.leaving b) p := by
  obtain ⟨k, a, ⟨C, hk⟩, ht, q, hfin, rfl⟩ := hp
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have hy := simTraceAt_call_honest S rho hn hc.valid hk
  obtain ⟨hatt, -⟩ := simTraceAt_cutLaw S rho hn hc.valid _ _ _ hk
  obtain ⟨j, rfl, ℓ, hℓ, hto, htj, hsrc, hfg⟩ := Compose.Growing.attest_source hrun hy hk
  obtain ⟨i, hi, hK, -⟩ := (readsAgree (startAgrees S rho hn) (callsAgree S rho hn)).signing
    c W η hc u T j ℓ hℓ hto (htj.trans ht)
  have h0 := simTraceAt_time_nonneg S rho hn hc.valid j
  have hle := fun i (hi : i < j) => simTraceAt_time_mono S rho hn hc.valid (Nat.le_of_lt hi)
  have hyj := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hs := sees_at hc ⟨_, hℓ⟩ hK
  have hre := reachable hc h0 hle hyj
  rw [(ac_cut hc hℓ).1] at hsrc
  rw [hfg] at hatt
  obtain ⟨hCv, -⟩ := AC.toFG_source_below_lock_or_finalized hs.ok hsrc
  obtain ⟨E₀, hE, hEr, -, hTh, -⟩ :=
    Consensus.ProtocolBlocks.entry_of_createAtt hre hCv.1.1 hatt
  have hpair := (FG.Record.createAtt_some hatt).2.2.2.2.1
  rw [hfin, hTh] at hpair
  -- a block whose chain has justified the pair last
  obtain ⟨B, hB, h1, h2, h3⟩ : ∃ B ∈ ((simTraceAt S rho hn).state (rho.ownKey u) j).fg.tree,
      0 < q.1 ∧ (((simTraceAt S rho hn).state (rho.ownKey u) j).fg.σ B.root).hj = q.1 ∧
        (((simTraceAt S rho hn).state (rho.ownKey u) j).fg.σ B.root).J = q.2 := by
    have hpair := hpair.symm
    unfold FG.Record.finalityPair at hpair
    split_ifs at hpair with hprev
    · cases hpair
      exact ⟨E₀, hE, hprev.1, rfl, rfl⟩
    · rcases FG.Record.foldl_newest_mem_or_initial hpair with h' | h'
      · cases h'
      have hmem := (List.mem_filter.1 h').1
      obtain ⟨B, hB, -, h2, h3⟩ := Consensus.ProtocolBlocks.pending_justified hre hE q hmem
      have := (FG.chain_invariants _ _ _
        (ProtocolBlocks.held_certified hre hE).1).2.2.2.2.2.2.2.1 q hmem
      exact ⟨B, hB, by omega, h2, h3⟩
  refine ⟨i, hi, ⟨B.root⟩, (hK.chains _).2 ⟨B, hB, rfl⟩, ?_⟩
  obtain ⟨_, hval⟩ := blocksValid (hn := hn) hc
  refine (hval.justifies ⟨B.root⟩ q.1 ⟨q.2⟩ ?_).2.2
  change (if _ then some _ else none) = _
  rw [chain_eq hc h0 hle hyj hB, h2, h3, ite_eq_left h1]

/-! ## All together -/

/-- **What nodes that confirm early need holds in today's engine.** -/
theorem assumed [Ordered S rho hn] {c W η : Time} (hc : Clean S rho true) (hW : 4 * E.ΔAC ≤ W) :
    Optimistic.Assumed (run S rho hn c W η true)
      (fun s => ↑((today S rho c W η).committee s)) (finals S rho hn) where
  members s := by
    classical
    rintro x (hx | hx)
    · exact (World.voter_spec hx).1
    · have hx : x ∈ (today S rho c W η).others s := hx
      unfold World.others at hx
      split_ifs at hx
      · exact (Finset.mem_inter.1 hx).2
      · exact (Finset.mem_inter.1 (Finset.mem_sdiff.1 hx).1).2
  many s := by
    rw [Set.ncard_coe_finset, ← committee_size (hn := hn) c W η hc s]
    exact hc.many rfl
  direct b hb := by
    obtain ⟨_, hval⟩ := blocksValid (hn := hn) hc
    refine ⟨(hval.proposes b hb).2, fun a h1 h2 => ?_⟩
    rcases parent_next hc h1.le h2.le with h | h
    · exact h1.ne h.symm
    · exact h2.ne h
  order s := ordered_votes hc hW s
  justified _ _ _ _ hp := finals_justified hc hp
  unforged v t b hb u hu p hp := by
    obtain ⟨a, ha, q, hq, hpa⟩ := hp
    obtain ⟨hu', rfl⟩ := Prod.mk.inj hpa
    obtain ⟨t', ht, j, hj, hjt⟩ := att_signed S rho hn c W η hc v t b hb u hu ha hu'
    exact ⟨t', ht, j, a, hj, hjt, q, hq, rfl⟩
  genesis := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨a, ha, -⟩
    exact absurd (onChain_genesis hc ▸ ha) (Set.notMem_empty a)

/-- **A run of today's engine is a run of nodes**, with either setting of the switch. -/
theorem engineRunsWith : EngineRunsWith S rho hn on := by
  intro c W η hc hW hη
  obtain ⟨o, h1, h2, h3⟩ := engineRuns c W η hc hW hη
  refine ⟨o, h1, h2, h3, fun h => ?_⟩
  subst h
  exact assumed hc hW

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineRunsWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineRunsWith
end
