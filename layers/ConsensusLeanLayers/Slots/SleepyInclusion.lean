module
public import ConsensusLeanLayers.Slots.TodayRunCorrect
public import ConsensusLeanLayers.Slots.TodayRunLeaders
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Growing
public import ConsensusLeanLayers.Slots.TodayRunQuorum
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayBlocks
import ConsensusLeanLayers.Slots.TodayProof
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunHealthyProof
import ConsensusLeanLayers.Slots.TodayRunHealthySlots
import ConsensusLeanLayers.Slots.TodayRunShownProof
import ConsensusLeanLayers.Slots.TodayRunReadSafe
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks: a leader's block is read 6 delays after its slot started

`sleepy_inclusion`: in a sleepy run, let an honest leader be ready when its slot starts, and still
honest one delay later. Then every user who is ready 6 delays after the start of the slot, or at any
later time, reads its block. Nothing is asked of who votes in the slot, beyond what the sleepy
situation asks of every slot. This holds with optimistic confirmation and without it.

* **Which leaders**: `ReadyProposalAt` speaks of any block that such a node proposes when the slot
  starts. `leader_proposes` says that a ready honest leader proposes one, with the transactions.
* **Which users**: awake for the last 11 delays is enough (`InBy`). The certified guarantees ask
  for their catch-up, which is longer.
* **Which voters count**: the sleepy situation counts members that have been awake for the certified
  catch-up. The older `IncludeSleepy` also counts members that woke up a slot ago. So a run in which
  many voters have just woken up can meet its condition and not this one.
* **Which quorum rule**: any by which the faulty decide nothing alone (`NoneAlone`). For the stock
  rule this follows from the situation (`sleepy_inclusion_stock`).

**After healing the same holds** for a leader whose slot starts at the heal point or later
(`service_inclusion`, `healed_inclusion_stock`). Together with `healthy_blocksAgree`, the blocks of
honest leaders after healing are then on one chain, that of every ready user.

With optimistic confirmation and three quarters of the committee voting, 2 delays are enough
(`EarlyInclusion`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

variable (S rho hn) in
/-- **The block `P` of an honest leader**, proposed at time `τ`: the leader is ready then, by the
catch-up of the certified guarantees, and still honest one delay later. -/
@[expose] def LeaderBlock (τ : Time) (P : Blk (params (E := E) S hn)) : Prop :=
  Goldilocks.Regimes.Growing.ReadyProposalAt (simTraceAt S rho hn) (honestKeysAt S rho)
    (delays rho (goldilocksSleepyAdvert S).params.catchUp) τ E.ΔAC P

/-- **Whoever is honest when it proposes is the leader of the slot**, and this is not slot 0. -/
private theorem designated (hv : rho.ExecutionValid) {p : Fin (Fintype.card V)} {k : Nat}
    {P : Blk (params (E := E) S hn)} (hp : p ∈ honestKeysAt S rho ((simTraceAt S rho hn).time k))
    (hP : (simTraceAt S rho hn).ProposesAt p k P) :
    p = runProposer S rho hn P.slot ∧ 0 < P.slot := by
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  obtain ⟨⟨⟨acc, hc⟩, hpos⟩, hpp, -⟩ := hP
  rcases Compose.blockCall_cases (hrun.upTo (hrun.time_nonneg k)).toLocalRun hp
    ((Trace.upTo_callAt_of_le _ le_rfl).mpr hc) with
    hg | ⟨j, x, fgDue, rfl, -, hPr, d', pay', -, hB, -⟩
  · have h := (hg.2.1 0 (List.length_pos_iff.2 hg.1)).2.2.2.1
    simp only [Nat.add_zero] at h
    exact absurd h hpos
  · rw [← hpp, hB]
    exact ⟨hPr.2.2.symm, hPr.1⟩

/-- So it leads the slot that starts at this time. -/
private theorem LeaderBlock.leads (hv : rho.ExecutionValid) {τ : Time}
    {P : Blk (params (E := E) S hn)} (h : LeaderBlock S rho hn τ P) (hz : τ ≤ rho.horizon) :
    ∃ n k, τ = time E (4 * (n + 1)) ∧ Leads S rho hn (n + 1) k P := by
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  obtain ⟨p, k, ⟨hp, ha⟩, hh, hP, rfl⟩ := h
  obtain ⟨rfl, h0⟩ := designated hv hp hP
  obtain ⟨n, hs⟩ : ∃ n, P.slot = n + 1 := ⟨P.slot - 1, by omega⟩
  have ht : (simTraceAt S rho hn).time k = time E (4 * (n + 1)) := by
    have := ts_time (E := E) S hn (n + 1) 0
    rw [Nat.cast_zero, zero_mul, add_zero, add_zero] at this
    rw [hP.2.2, hs, AC.ACParams.slotTime_eq]
    exact this
  have hd : time E (4 * (n + 1)) + E.ΔAC = time E (4 * (n + 1) + 1) := by
    unfold time
    push_cast
    ring
  rw [hs] at hP hp hh ha
  refine ⟨n, k, ht, ?_, hP, ht, hs, n.succ_pos, ?_, fun u h1 h2 => ?_⟩
  · rwa [ht, hd] at hh
  · have := (mem_honestKeysAt_iff S rho _ _).1 hp
    rwa [min_eq_left hz, ht] at this
  · rw [← ht] at h1 h2
    exact ((simTraceAt_awake_bounds S rho hn _ _).1 (ha u h1 h2)).1

/-- **A ready honest leader proposes a block** when its slot starts, with every transaction that
users gave to an honest node one delay before or earlier. -/
theorem leader_proposes (hv : rho.ExecutionValid) (hd : ¬ rho.HashCollision)
    (h : Sleepy (goldilocksSleepyAdvert S) rho) {n : Nat}
    (hz : time E (4 * (n + 1)) ≤ rho.horizon)
    (led : Led S rho (delays rho (goldilocksSleepyAdvert S).params.catchUp) n) :
    ∃ P, LeaderBlock S rho hn (time E (4 * (n + 1))) P ∧ P.slot = n + 1 ∧
      ∀ x t, t + E.ΔAC ≤ time E (4 * (n + 1)) → rho.point.SubmittedToSome x t →
        x ∈ decodeTxs P.input := by
  have hΔ := E.ΔAC_pos
  have hc : Faithful S rho S.optimistic := ⟨hv.toStructuralValid, hv.unforged, hd, rfl⟩
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  obtain ⟨k, P, L⟩ := leads_block (hn := hn) hc hz led
  have hd : time E (4 * (n + 1)) + E.ΔAC = time E (4 * (n + 1) + 1) := by
    unfold time
    push_cast
    ring
  refine ⟨P, ⟨_, k, ⟨hrun.antitone (time_le (Nat.le_succ _)) L.honest, fun u h1 h2 =>
    (simTraceAt_awake_bounds S rho hn _ _).2 ⟨L.ready.2 u h1 h2, (le_max_left 0 _).trans h1,
      h2.trans hz⟩⟩, hd ▸ L.honest, L.proposes, L.clock⟩, L.slot, fun x t ht hx =>
        brings_txs hc L h.1 ht ?_ hz hx⟩
  have := time_le (E := E) (show 1 ≤ 4 * (n + 1) by omega)
  unfold time at this ⊢
  push_cast at this ⊢
  linarith

/-- **From its start a sleepy run shows the blocks of leaders**, with either setting of optimistic
confirmation. -/
private theorem serves (hc : Faithful S rho on) (hF : NoneAlone S rho hn)
    (h : Sleepy (goldilocksSleepyAdvert S) rho) :
    ∃ _ : Ordered S rho hn, (text S rho hn).Valid (counts S rho hn) ∧
      Served S rho hn (delays rho (goldilocksSleepyAdvert S).params.catchUp) (5 * E.ΔAC) 0 0
        on := by
  cases on with
  | false =>
    obtain ⟨o, H, -⟩ := sleepy_sure (hn := hn) hc hF h
    exact ⟨o, H.valid, H.served⟩
  | true =>
    obtain ⟨o, H⟩ := sleepy_early (hn := hn) hc hF h
    exact ⟨o, H.valid, H.served⟩

/-- **The block of a leader is read** by whoever asks 6 delays after its slot started or later, once
outputs are safe and follow the leaders. -/
private theorem Served.block_in (hc : Faithful S rho on) (o : Ordered S rho hn)
    (valid : (text S rho hn).Valid (counts S rho hn)) {W z : Time} {a n k : Nat}
    {P : Blk (params (E := E) S hn)}
    (H : Served S rho hn (delays rho (goldilocksSleepyAdvert S).params.catchUp) W 0 a on)
    (L : Leads S rho hn (n + 1) k P) (ha : a ≤ n) (h6 : time E (4 * (n + 1)) + 6 * E.ΔAC ≤ z)
    (hz : z ≤ rho.horizon) : InBy rho (11 * E.ΔAC) .confirmed (headerOf _ P) z := by
  intro v hrd
  have hΔ := E.ΔAC_pos
  have hs : time E (4 * (n + 1)) ≤ rho.horizon := by linarith
  obtain ⟨only, hPh⟩ := L.only (W := W) (η := 0) hc valid hs
  have t6 : time E (4 * (n + 1) + 6) = time E (4 * (n + 1)) + 6 * E.ΔAC := by
    unfold time
    push_cast
    ring
  rw [← t6] at h6
  have h0 := (time_nonneg (E := E) _).trans h6
  obtain ⟨T, hT⟩ := exists_within (E := E) h0
  have h7 := time_lt (h6.trans_lt hT.2)
  obtain ⟨T, rfl⟩ : ∃ q, T = q + 1 := ⟨T - 1, by omega⟩
  obtain ⟨i, R⟩ := asks_end (hn := hn) hc
    (delays rho (goldilocksSleepyAdvert S).params.catchUp) W 0 (by omega)
      (time_step (E := E) T ▸ hT.1) hT.2 hrd le_rfl hz
  have hle := H.led R n ha (by omega) _ _ only
  rw [(proposal_eq hc hPh).2.1, ← outputAt_end hc h0 (by linarith) hz hrd] at hle
  -- the block is on the chain that the user reads
  refine header_read hc (Nat.findGreatest_le _)
    (fun hf => hrd.1 (rho.point.faultyAt_mono (cutTime_endCut_le S rho h0) hf)) hPh
      (fun hg => ?_) hle
  obtain ⟨y, i', τ, z', b', hy, hB⟩ := hPh
  obtain ⟨-, ht, hgen, -⟩ := Store.accepted_tree _ _ _ _ (reachable hc z' b' hy)
  have h1 := L.slot
  rw [ht.1 hB hgen hg] at h1
  exact absurd h1.symm (Nat.succ_ne_zero n)

/-- **In a sleepy run the block of an honest leader is read from 6 delays after its slot started
on**, by every user who has been awake for 11 delays, for any quorum rule. -/
theorem sleepy_inclusion (hv : rho.ExecutionValid) (hd : ¬ rho.HashCollision)
    (hF : NoneAlone S rho hn) (h : Sleepy (goldilocksSleepyAdvert S) rho) {τ z : Time}
    {P : Blk (params (E := E) S hn)} (hP : LeaderBlock S rho hn τ P) (h6 : τ + 6 * E.ΔAC ≤ z)
    (hz : z ≤ rho.horizon) : InBy rho (11 * E.ΔAC) .confirmed (headerOf _ P) z := by
  have hc : Faithful S rho S.optimistic := ⟨hv.toStructuralValid, hv.unforged, hd, rfl⟩
  obtain ⟨n, k, rfl, L⟩ := hP.leads hv (by linarith [E.ΔAC_pos])
  obtain ⟨o, valid, H⟩ := serves hc hF h
  exact Served.block_in hc o valid H L (Nat.zero_le n) h6 hz

/-- **The same with the stock quorum rule**, for every run without a forged signature or a hash
collision. -/
theorem sleepy_inclusion_stock [S.Stock] (hv : rho.ExecutionValid) (hd : ¬ rho.HashCollision)
    (h : Sleepy (goldilocksSleepyAdvert S) rho) {τ z : Time} {P : Blk (params (E := E) S hn)}
    (hP : LeaderBlock S rho hn τ P) (h6 : τ + 6 * E.ΔAC ≤ z) (hz : z ≤ rho.horizon) :
    InBy rho (11 * E.ΔAC) .confirmed (headerOf _ P) z :=
  have clean : Clean S rho S.optimistic :=
    { valid := hv.toStructuralValid
      signed := hv.unforged
      digests := hd
      quorum := inferInstance
      optimistic := rfl }
  sleepy_inclusion hv hd (noneAlone_of_sleepy clean h) h hP h6 hz

/-- **After healing too the block of an honest leader is read from 6 delays after its slot started
on**, if the slot starts at the heal point or later. The run is healthy until `till`, so who is up
may go to sleep after that. For any quorum rule with what `Counted` asks of it. -/
theorem service_inclusion {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx}
    {gst W till : Time} (hv : rho.ExecutionValid) (hd : ¬ rho.HashCollision)
    (hQ : Counted S rho hn till) (hW : 4 * E.ΔAC ≤ W) (h : Service (healthyAdvert A) rho W gst till)
    (hr : healFrom (healthyAdvert A) rho .available X gst ≤ till)
    (hled : LedOn (shapeLeaders S) (healthyAdvert A) rho .available X
      (readyFrom (healthyAdvert A) rho gst) (healFrom (healthyAdvert A) rho .available X gst))
    {τ z : Time} {P : Blk (params (E := E) S hn)} (hP : LeaderBlock S rho hn τ P)
    (hτ : healFrom (healthyAdvert A) rho .available X gst ≤ τ) (h6 : τ + 6 * E.ΔAC ≤ z)
    (hz : z ≤ rho.horizon) : InBy rho (11 * E.ΔAC) .confirmed (headerOf _ P) z := by
  have hc : Faithful S rho S.optimistic := ⟨hv.toStructuralValid, hv.unforged, hd, rfl⟩
  obtain ⟨n, k, rfl, L⟩ := hP.leads hv (by linarith [E.ΔAC_pos])
  obtain ⟨s₀, R⟩ := ledRun h hled hr
  obtain ⟨o, a, ha, H⟩ := mended (hn := hn) hc hQ hW R
  have := time_lt ((ha.2.trans hτ).trans_lt (time_lt_succ _))
  exact Served.block_in hc o H.valid H.toServed L (by omega) h6 hz

/-- **The same for a healthy run with the stock quorum rule**, for every run without a forged
signature or a hash collision. -/
theorem healed_inclusion_stock [S.Stock] {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx}
    {gst : Time} (hv : rho.ExecutionValid) (hd : ¬ rho.HashCollision)
    (h : Healthy (healthyAdvert A) rho gst)
    (hled : LedOn (shapeLeaders S) (healthyAdvert A) rho .available X
      (readyFrom (healthyAdvert A) rho gst) (healFrom (healthyAdvert A) rho .available X gst))
    {τ z : Time} {P : Blk (params (E := E) S hn)} (hP : LeaderBlock S rho hn τ P)
    (hτ : healFrom (healthyAdvert A) rho .available X gst ≤ τ) (h6 : τ + 6 * E.ΔAC ≤ z)
    (hz : z ≤ rho.horizon) : InBy rho (11 * E.ΔAC) .confirmed (headerOf _ P) z :=
  have clean : Clean S rho S.optimistic :=
    { valid := hv.toStructuralValid
      signed := hv.unforged
      digests := hd
      quorum := inferInstance
      optimistic := rfl }
  service_inclusion hv hd (quorate clean h) le_rfl (whole (healthy_service h))
    (by linarith [E.ΔAC_pos]) hled hP hτ h6 hz

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.leader_proposes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.leader_proposes

/-- info: 'Consensus.Layers.Slots.TodayRun.sleepy_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.sleepy_inclusion

/-- info: 'Consensus.Layers.Slots.TodayRun.sleepy_inclusion_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.sleepy_inclusion_stock

/-- info: 'Consensus.Layers.Slots.TodayRun.service_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.service_inclusion

/-- info: 'Consensus.Layers.Slots.TodayRun.healed_inclusion_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.healed_inclusion_stock
end
