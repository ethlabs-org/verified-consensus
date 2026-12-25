module
public import ConsensusLeanTest.Outage.Attack.Votes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ETimeOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Record
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.UpTo

public section

/-! # The votes that count

`held_vote_counted`: a vote and its head that a node held at a call before `T` count for that node
in every view with the cutoff `T`, while nothing but genesis is finalized. -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape Shape Blocks Compose.Growing
open Consensus.Model (pubOf)
open AC (Vote)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Model.Run (compiled (goldilocks S)) E} (hn : 1 ≤ Fintype.card V)
  (hv : rho.ExecutionValid) {w : V} (hw : ∀ t, rho.point.HonestAt w t ∧ E.awake w t = true)
include hv hw

theorem held_vote_counted (hc : ¬ rho.HashCollision) {j p q : Nat} (hj : j ≤ rho.events.length)
    {T : Time} (hpj : p < cutMap S rho hn j) (hpT : ∀ r < p, (simTraceAt S rho hn).time r < T)
    (hqj : q ≤ cutMap S rho hn j) (hqT : ∀ r < q, (simTraceAt S rho hn).time r < T)
    {v : Vote (Fintype.card V)}
    (hvT : (S.params (pubOf E) hn).ts v.slot + (S.params (pubOf E) hn).Δ < T)
    (hvq : v ∈ ((simTraceAt S rho hn).state (rho.ownKey w) q).ac.pool v.slot)
    {B : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ ((simTraceAt S rho hn).state (rho.ownKey w) p).fg.tree) (hr : B.root = v.head)
    (hs : B.slot ≤ v.slot) (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hF : ∀ i ≤ cutMap S rho hn j, ((simTraceAt S rho hn).state (rho.ownKey w) i).fg.F =
      (S.params (pubOf E) hn).toParams.genesisBlock ([], [])) :
    let st := (simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn j)
    v ∈ (AC.voteViewList st.ac (Node.frame st) v.slot (AC.ETime.of T)).2 := by
  obtain ⟨hrun, hy, hst⟩ := prefix_reader_at S rho hn hv hj (hw _).1
  have hkt := cutMap_time_le S rho hn hv hj
  have hr' := (Compose.goldilocks_ac_projection_from hrun
    ((noCollRun_simTraceAt S rho hn hv hc).upTo _)).localRun
  have state : ∀ i ≤ cutMap S rho hn j,
      ((simTraceAt S rho hn).upTo (rho.cutTime j)).state (rho.ownKey w) i =
        (simTraceAt S rho hn).state (rho.ownKey w) i := fun i hi =>
    Trace.upTo_state _ _ fun q hq => hkt q (hq.trans_le hi)
  have hnr : ∀ r, ¬ ((simTraceAt S rho hn).upTo (rho.cutTime j)).projAC.RestartAt
      (rho.ownKey w) r := fun r h =>
    no_restart hn hv hw r ((RunTrace.upTo_restartAt _).1 (Compose.projAC_restartAt.1 h)).2
  -- the acceptance of the block
  obtain ⟨k, hk, ha⟩ := (Compose.tree_cases hrun.toLocalRun hy
    (by rw [state p hpj.le]; exact hB)).resolve_left (by rintro rfl; exact hg rfl)
  obtain ⟨hac, hkt', -⟩ := Healing.ac_block_after hrun.toLocalRun hy ha
  obtain ⟨ℓk, hck, -⟩ := id hac
  have hB1 := (AC.accept_new _ hr' hy hac).1 ℓk hck
  rw [Compose.frame_of_projAC hrun hy hck, Node.frame,
    Consensus.Goldilocks.Store.toFrame_tree] at hB1
  -- so the block is in the frame of every later call
  have frame : ∀ i, k + 1 ≤ i → i ≤ cutMap S rho hn j →
      B ∈ (Node.frame ((simTraceAt S rho hn).state (rho.ownKey w) i)).tree := by
    intro i hki hi
    have hreach := Compose.fg_reachable hrun.toLocalRun hy i
    have hBi := Compose.tree_mono hrun.toLocalRun hy hki hB1.1
    rw [state i hi] at hreach hBi
    rw [Node.frame, Consensus.Goldilocks.Store.toFrame_tree]
    refine ⟨hBi, ?_⟩
    rw [hF i hi]
    exact (Store.accepted_tree _ _ _ _ hreach).2.2.2 B hBi
  -- its stamp is the time of that acceptance
  have hacj := Compose.projAC_state hrun.toLocalRun hy (cutMap S rho hn j)
  rw [state _ le_rfl] at hacj
  have hstamp : ((simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn j)).ac.blockStamp
      B.root < AC.ETime.of T := by
    rw [← hacj]
    obtain ⟨i, hi, ℓi, hci, hnb⟩ := (((simTraceAt S rho hn).upTo
      (rho.cutTime j)).projAC.noCall_or_lastCall (rho.ownKey w) (cutMap S rho hn j)).resolve_left
        fun h => h (k + 1) (Nat.zero_le _) (by omega) ℓk hck
    have hki : k + 1 ≤ i := by
      by_contra h
      exact hnb (k + 1) (by omega) (by omega) ℓk hck
    rw [ACTrace.state_of_lastCall _ hci hi hnb]
    rcases AC.stamp_cases _ hr' hrun.vstart hy i ℓi hci B (by
        rw [Compose.frame_of_projAC hrun hy hci, state _ hi.le]; exact frame _ hki hi.le) with
      h | ⟨k', -, ha', h⟩ | ⟨r, -, hrs, -⟩
    · rw [h]; exact WithBot.bot_lt_coe _
    · rw [h, AC.accept_unique _ hr' hy ha' hac, AC.etime_of_lt_of]
      exact (hkt'.trans_lt (hpT k hk) :)
    · exact absurd hrs (hnr r)
  have hheld := AC.stamp_lt_of_held_of_run hr' hrun.vstart hy hqj (w := v)
    (by rw [Compose.projAC_state hrun.toLocalRun hy, state _ hqj]; exact hvq)
    (T := T) hqT hvT fun q _ _ => hnr q
  rw [hacj] at hheld
  have hfr : FrameOK (Node.frame ((simTraceAt S rho hn).state (rho.ownKey w)
      (cutMap S rho hn j))) := by
    have := Compose.frameOK_state hrun.toLocalRun hy (cutMap S rho hn j)
    rwa [state _ le_rfl] at this
  exact AC.mem_voteViewList_snd.2 ⟨hheld, (AC.resolutionTime_lt_iff hfr).2
    ⟨⟨B, frame _ (by omega) le_rfl, hr, hs⟩, hheld.2, hr ▸ hstamp⟩⟩

/-- **Its own vote counts** with every cutoff after the vote deadline. -/
theorem own_vote_counted (hc : ¬ rho.HashCollision) {j k : Nat} (hj : j ≤ rho.events.length)
    (hkj : k < cutMap S rho hn j) {e}
    (he : HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho) (rho.ownKey w) k e) {T : Time}
    (hkT : (simTraceAt S rho hn).time k < T)
    (hvT : (S.params (pubOf E) hn).ts e.msg.slot + (S.params (pubOf E) hn).Δ < T)
    (hg : e.msg.head ≠ (S.params (pubOf E) hn).genesisRoot)
    (hF : ∀ i ≤ cutMap S rho hn j, ((simTraceAt S rho hn).state (rho.ownKey w) i).fg.F =
      (S.params (pubOf E) hn).toParams.genesisBlock ([], [])) :
    let st := (simTraceAt S rho hn).state (rho.ownKey w) (cutMap S rho hn j)
    e.msg ∈ (AC.voteViewList st.ac (Node.frame st) e.msg.slot (AC.ETime.of T)).2 := by
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hv hc
  have hproj := goldilocks_ac_projection_from hrun hnc
  obtain ⟨hxi, ℓ, hcast⟩ := hVoteAt_iff.mp he
  obtain ⟨⟨B, hB, hr, -⟩, -⟩ := SleepyKernel.cast_head_fcRoot_at hrun hproj hxi hcast
  have hs := (SleepyKernel.frame_slot_le_at hrun hproj hxi hcast.1 B hB).trans
    (SleepyKernel.castAt_spec_at hrun hproj hxi hcast).2.1.ge
  rw [SleepyKernel.frame_of_projAC_at hrun hxi hcast.1, Node.frame,
    Consensus.Goldilocks.Store.toFrame_tree] at hB
  obtain ⟨hrunj, hy, -⟩ := prefix_reader_at S rho hn hv hj (hw _).1
  have hkt := cutMap_time_le S rho hn hv hj
  have hem : (((simTraceAt S rho hn).upTo (rho.cutTime j)).EmitAt (rho.ownKey w) k e.msg) :=
    (RunTrace.upTo_emitAt _).2 ⟨hkt k hkj, ℓ, Compose.projAC_callAt.mp hcast.1, e, hcast.2, rfl⟩
  have hp := Compose.emitted_vote_mem_post hrunj hy hem
  obtain ⟨ℓ', hc', -⟩ := hem
  rw [← Trace.state_succ_of_call _ hc', Trace.upTo_state _ _ fun q hq => hkt q (by omega)] at hp
  exact held_vote_counted hn hv hw hc hj hkj (fun r h => (hrun.time_mono h.le).trans_lt hkT)
    (Nat.succ_le_of_lt hkj) (fun r h => (hrun.time_mono (Nat.lt_succ_iff.1 h)).trans_lt hkT)
    hvT hp hB.1 hr hs (hr ▸ hg) hF

end Consensus.Goldilocks.Simulation
end
