module
public import ConsensusLeanTest.Outage.Attack.Pool
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Groups
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import all ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Votes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.UpTo
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The votes of a node that is awake throughout

It votes in every slot (`casts`) and holds its own votes (`own_vote_held`) and those delivered to it
(`delivered_vote_held`), and nothing else (`held_vote_source`). -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape Shape Blocks Compose.Growing
open Consensus.Model (pubOf)
open AC (Vote)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Model.Run (compiled (goldilocks S)) E} (hn : 1 ≤ Fintype.card V)
  (hv : rho.ExecutionValid) {w : V} (hw : ∀ t, rho.point.HonestAt w t ∧ E.awake w t = true)
include hv hw

theorem no_restart (k : Nat) : ¬ (simTraceAt S rho hn).RestartAt (rho.ownKey w) k := by
  intro h
  have hy : ∀ t, rho.ownKey w ∈ honestKeysAt S rho t := fun t => by
    rw [mem_honestKeysAt_iff]
    have h : w ∉ rho.faultyAt (min t rho.horizon) := (hw _).1
    simpa only [Model.Run.ownKey, Equiv.apply_symm_apply] using h
  obtain ⟨u, h0, hu, hs, -⟩ :=
    simTraceAt_sleep_of_restart S rho hn hv.toStructuralValid _ k (hy _) h
  refine hs ((simTraceAt_awake_bounds S rho hn _ _).2 ⟨?_, h0, ?_⟩)
  · simpa only [Model.Run.ownKey, Equiv.apply_symm_apply] using (hw u).2
  · obtain ⟨ℓ, hc, -⟩ := h
    exact hu.le.trans (simTraceAt_labelled_time_le S rho hn hv (by rw [hc.2]; simp))

/-- **It votes in every slot.** -/
theorem casts (hc : ¬ rho.HashCollision)
    (hsel : ∀ s, rho.ownKey w ∈ rho.sel (S.vote.voteRole s)) {s : Nat}
    (hs : (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ ≤ rho.horizon) :
    ∃ k e, HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho) (rho.ownKey w) k e ∧
      e.msg.slot = s ∧ (S.params (pubOf E) hn).ts s ≤ (simTraceAt S rho hn).time k ∧
      (simTraceAt S rho hn).time k ≤ (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ := by
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hv hc
  have hy : rho.ownKey w ∈ honestKeysAt S rho
      ((S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ) :=
    honest_ownKey_at S rho (hw _).1 hs
  have hΔ := (S.params (pubOf E) hn).toParams.hΔ
  have h0 : (0 : Time) ≤ (S.params (pubOf E) hn).ts s := by
    simp only [AC.ACParams.ts]; positivity
  obtain ⟨k, e, he, hes, hk⟩ := vote_of_awake_joined_at hrun hnc hy
    (fun i _ => by
      rw [simTraceAt_mayVote S rho hn hv.toStructuralValid]; exact decide_eq_true (hsel s))
    ((simTraceAt_awake_bounds S rho hn _ _).2 ⟨by
      simpa only [Model.Run.ownKey, Equiv.apply_symm_apply] using (hw _).2, by linarith, hs⟩)
    fun k h => absurd h (no_restart hn hv hw k)
  refine ⟨k, e, he, hes, ?_, hk⟩
  obtain ⟨hxi, ℓ, hc'⟩ := hVoteAt_iff.mp he
  have := (SleepyKernel.castAt_spec_at hrun (goldilocks_ac_projection_from hrun hnc) hxi hc').2.1
  refine (AC.ts_le_iff_le_slot _ (hrun.time_nonneg k) (s : Int)).2 ?_
  rw [← hes, this]

omit hw in
theorem own_vote_val (hc : ¬ rho.HashCollision) {k : Nat} {e}
    (he : HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho) (rho.ownKey w) k e) :
    e.msg.val = rho.ownKey w := by
  obtain ⟨hxi, ℓ, hc'⟩ := hVoteAt_iff.mp he
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  exact (SleepyKernel.castAt_spec_at hrun
    (goldilocks_ac_projection_from hrun (noCollRun_simTraceAt S rho hn hv hc)) hxi hc').1

/-- **It holds its own votes.** -/
theorem own_vote_held {i k : Nat} (hi : i ≤ rho.events.length) (hk : k < cutMap S rho hn i)
    {e} (he : HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho) (rho.ownKey w) k e) :
    e.msg ∈
      ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn i)).ac.pool e.msg.slot := by
  obtain ⟨hrun, hy, hst⟩ := prefix_reader_at S rho hn hv hi (hw _).1
  have hkt := cutMap_time_le S rho hn hv hi
  obtain ⟨-, ℓ, hc, he⟩ := hVoteAt_iff.mp he
  have hem : (((simTraceAt S rho hn).upTo (rho.cutTime i)).EmitAt (rho.ownKey w) k e.msg) :=
    (RunTrace.upTo_emitAt _).2 ⟨hkt k hk, ℓ, Compose.projAC_callAt.mp hc, e, he, rfl⟩
  have h1 := Compose.emitted_vote_mem_post hrun hy hem
  have h2 := Compose.pool_mono hrun hy (Nat.succ_le_of_lt hk) (fun r _ _ hr =>
    no_restart hn hv hw r ((RunTrace.upTo_restartAt _).1 hr).2) e.msg.slot
  rw [Compose.projAC_state hrun.toLocalRun hy, Compose.projAC_state hrun.toLocalRun hy] at h2
  rw [← hst]
  obtain ⟨ℓ', hc', -⟩ := hem
  rw [Trace.state_succ_of_call _ hc'] at h2
  exact h2 h1

/-- **It holds the votes delivered to it**, or two votes of their signer. -/
theorem delivered_vote_held (hc : ¬ rho.HashCollision) {i j : Nat} (hij : i < j)
    (hj : j ≤ rho.events.length) {t : Time} {m : Vote (Fintype.card V)}
    (he : rho.events[i]? = some (.deliver w (voteObj m) t))
    (ht : (S.params (pubOf E) hn).slot t = m.slot) :
    m ∈ ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn j)).ac.pool m.slot ∨
      m.val ∈ AC.equivocators {x | x ∈
        ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn j)).ac.pool m.slot} := by
  obtain ⟨hrun, hy, hst⟩ := prefix_reader_at S rho hn hv hj (hw _).1
  have hr := (Compose.goldilocks_ac_projection_from hrun
    ((noCollRun_simTraceAt S rho hn hv hc).upTo _)).localRun
  obtain ⟨k, -, h2, hkt, ℓ, hcall, hm⟩ := delivered_vote_called S rho hn hv he
  have hk : k < cutMap S rho hn j := h2.trans_le (cutMap_mono S rho hn hij)
  have hcall' := (Trace.upTo_callAt (d := rho.cutTime j) _).2
    ⟨cutMap_time_le S rho hn hv hj k hk, hcall⟩
  have hs : (S.params (pubOf E) hn).slot
      (((simTraceAt S rho hn).upTo (rho.cutTime j)).projAC.time k) = m.slot := by
    rw [← ht, ← hkt]; rfl
  have hp := AC.held_of_processAt hr hy (k := k) (v := m)
    ⟨ℓ, Compose.projAC_callAt.mpr hcall', Or.inl hm⟩
    (by rw [hs]; omega) hs.ge
  have h2 := AC.pool_mono hr hy (Nat.succ_le_of_lt hk) (fun r _ _ hr =>
    no_restart hn hv hw r ((RunTrace.upTo_restartAt _).1 (Compose.projAC_restartAt.1 hr)).2) m.slot
  rw [Compose.projAC_state hrun.toLocalRun hy (cutMap S rho hn j)] at h2
  rw [← hst]
  exact hp.imp (fun h => h2 h) fun h => AC.equivocators_mono (fun _ h => h2 h) h

/-- **It holds nothing else**: a vote in its pool is its own or in its view. -/
theorem held_vote_source (hc : ¬ rho.HashCollision) {i : Nat} (hi : i ≤ rho.events.length)
    {m : Vote (Fintype.card V)}
    {s : Nat}
    (hm : m ∈ ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn i)).ac.pool s) :
    m.slot = s ∧ (m.val = rho.ownKey w ∨
      (voteObj m : (Model.protoOf (compiled (goldilocks S)) E).Object) ∈ rho.ViewIdx w i) := by
  obtain ⟨hrun, hy, hst⟩ := prefix_reader_at S rho hn hv hi (hw _).1
  rw [← hst, ← Compose.projAC_state hrun.toLocalRun hy] at hm
  have hr := (Compose.state_pool_cap hrun hy (cutMap S rho hn i) s).1 m hm
  subst hr
  refine ⟨rfl, ?_⟩
  have hnc := noCollRun_simTraceAt S rho hn hv hc
  have hkt := cutMap_time_le S rho hn hv hi
  obtain ⟨k, hk, hsend, -⟩ := AC.pool_origin_sent
    (Compose.goldilocks_ac_projection_from hrun (hnc.upTo _)).localRun hrun.vstart hy _ m hm
  rcases Compose.sendOrAdmit_forward_source hrun hy hsend with h | ⟨h, -⟩
  · obtain ⟨-, ℓ, hcall, e, he, rfl⟩ := (RunTrace.upTo_emitAt _).1 h
    exact Or.inl (SleepyKernel.castAt_spec_at (simTraceAt_goldilocksRun S rho hn hv)
      (goldilocks_ac_projection_from (simTraceAt_goldilocksRun S rho hn hv) hnc)
      (honest_ownKey_at S rho (hw _).1 ((hkt k hk).trans (cutTime_bounds S rho hv hi).2))
      ⟨Compose.projAC_callAt.2 hcall, he⟩).1
  · exact Or.inr (msg_in_view S rho hn ((RunTrace.upTo_msgCallAt _).1 h).2 hk)

omit hw in
/-- A node releases a vote only after its slot has begun. -/
theorem released_vote_late (hc : ¬ rho.HashCollision) {u : V} {t : Time}
    {m : Vote (Fintype.card V)}
    (h : rho.releases u (voteObj m : (Model.protoOf (compiled (goldilocks S)) E).Object) t) :
    (S.params (pubOf E) hn).ts m.slot ≤ t := by
  obtain ⟨i, hs, hm⟩ := h
  obtain ⟨e, he, hnode, htime⟩ := hs.exists_event
  have hi : i + 1 ≤ rho.events.length := (List.getElem?_eq_some_iff.1 he).1
  have hcut : rho.cutTime (i + 1) = t := by unfold Model.Run.cutTime; simp only [he, htime]
  have hu : u ∉ rho.faultyAt t := by
    have := hv.honest_only e (List.mem_of_getElem? he)
    rwa [hnode, htime] at this
  obtain ⟨k, hk, hem⟩ := released_vote_cut_at S rho hn hv hs hm
  have hkt := cutMap_time_le S rho hn hv hi k hk
  rw [hcut] at hkt
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hv hc
  obtain ⟨ℓ, hcall, e', he', rfl⟩ := hem
  have hy : rho.ownKey u ∈ honestKeysAt S rho ((simTraceAt S rho hn).time k) := by
    rw [mem_honestKeysAt_iff]
    simp only [Model.Run.ownKey, Equiv.apply_symm_apply]
    exact fun h => hu (rho.faultyAt_mono ((min_le_left _ _).trans hkt) h)
  have := (SleepyKernel.castAt_spec_at hrun (goldilocks_ac_projection_from hrun hnc) hy
    ⟨Compose.projAC_callAt.2 hcall, he'⟩).2.1
  refine ((AC.ts_le_iff_le_slot _ (hrun.time_nonneg k) (e'.msg.slot : Int)).2 ?_).trans hkt
  rw [this]

/-- The head of its vote is in its tree, above every block that the vote extends. -/
theorem own_vote_head (hc : ¬ rho.HashCollision) {i k : Nat} (hi : i ≤ rho.events.length)
    (hk : k < cutMap S rho hn i) {e}
    (he : HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho) (rho.ownKey w) k e)
    {X} (hX : AC.VoteExtends ((simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho)) e.msg X) :
    ∃ H ∈ ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn i)).fg.tree,
      H.root = e.msg.head ∧
        Anc ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn i)).fg.tree X H := by
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hv hc
  have hkt := cutMap_time_le S rho hn hv hi
  obtain ⟨h0, hh⟩ := cutTime_bounds S rho hv hi
  have hy := honest_ownKey_at S rho (hw (rho.cutTime i)).1 hh
  obtain ⟨H, hH, hr, hXH⟩ := hX
  obtain ⟨hxi, ℓ, hcast⟩ := hVoteAt_iff.mp he
  obtain ⟨⟨H', hH', hr', -⟩, -⟩ :=
    SleepyKernel.cast_head_fcRoot_at hrun (goldilocks_ac_projection_from hrun hnc) hxi hcast
  rw [SleepyKernel.frame_of_projAC_at hrun hxi hcast.1] at hH'
  rw [Node.frame, Consensus.Goldilocks.Store.toFrame_tree] at hH'
  replace hH' := tree_mono_at hrun h0 hy hkt hk.le hH'.1
  obtain rfl := (honest_blocks_coherent hrun hnc).1 (tree_held_at h0 hy hkt hH') hH
    (hr'.trans hr.symm)
  exact ⟨H', hH', hr, held_anc_at hrun hnc h0 hy hkt hXH hH'⟩

end Consensus.Goldilocks.Simulation
end
