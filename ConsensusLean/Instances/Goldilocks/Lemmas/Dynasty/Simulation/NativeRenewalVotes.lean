module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportCandidate
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.OpponentsHonest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Update
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

/-- A pooled vote of a validator honest at the reader's clock was actually
cast before that pool cut. Honesty is retained at the reader, not globally. -/
theorem projectedTrace_pool_vote_before (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {i k s : Nat}
    (hik : i ≤ k + 1)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {v : AC.Vote (Fintype.card V)}
    (hp : v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool s)
    (hh : rho.key v.val ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ j < i, ∃ e, AC.VoteAt (projectedTrace S epochOf rho hn).projAC v.val j e ∧
      (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time k ∧
      e.msg = v := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg k)
  have hs := Trace.upTo_state (i := i) (projectedTrace S epochOf rho hn).projAC y
    (fun j hj => hac.localRun.time_mono (show j ≤ k by omega))
  have hp' := hp
  rw [← hs] at hp'
  obtain ⟨j, hji, e, he, hm⟩ := hr.honest.pool_vote y hy i s v hp' hh
  obtain ⟨hjk, he⟩ := AC.upTo_voteAt.mp he
  exact ⟨j, hji, e, he, hjk, hm⟩

/-- Honest pooled votes agree across native stores and pool cuts when they
name the same validator and slot. Only honesty at the common horizon is used. -/
theorem projectedTrace_pool_votes_unique (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y z : Fin (Fintype.card V)} {i j k s t : Nat}
    (hik : i ≤ k + 1) (hjk : j ≤ k + 1)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {v w : AC.Vote (Fintype.card V)}
    (hvpool : v ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).pool s)
    (hwpool : w ∈ ((projectedTrace S epochOf rho hn).projAC.state z j).pool t)
    (hh : rho.key v.val ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hval : w.val = v.val) (hslot : v.slot = w.slot) : v = w := by
  obtain ⟨a, -, e, he, hat, rfl⟩ :=
    projectedTrace_pool_vote_before S epochOf rho hn hv hcol hik hy hvpool hh
  obtain ⟨b, -, f, hf, hbt, rfl⟩ :=
    projectedTrace_pool_vote_before S epochOf rho hn hv hcol hjk hz hwpool (hval ▸ hh)
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg k)
  have he' := AC.upTo_voteAt.mpr ⟨hat, he⟩
  have hf' := AC.upTo_voteAt.mpr ⟨hbt, hf⟩
  rw [hval] at hf'
  exact congrArg (fun e => e.msg)
    (AC.one_vote_per_slotU _ _ _ _ _ hr.toU _ hh a b e f he' hf' hslot).2

/-- Every honest vote counted across a native call has an actual cast in its
retained history. A declaration requiring equivocation cannot supply one. -/
theorem projectedTrace_held_vote_before (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {k : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {Phi : AC.Frm (Fintype.card V) (List (FG.Att (Fintype.card V)))}
    {v : AC.Vote (Fintype.card V)}
    (hp : v ∈ AC.heldVotes ((projectedTrace S epochOf rho hn).projAC.state y k)
      ((projectedTrace S epochOf rho hn).projAC.state y (k + 1)) Phi)
    (hh : rho.key v.val ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ j < k + 1, ∃ e, AC.VoteAt (projectedTrace S epochOf rho hn).projAC v.val j e ∧
      (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time k ∧
      e.msg = v := by
  rcases AC.mem_heldVotes.mp hp with ⟨s, hp⟩ | ⟨s, hp⟩ | ⟨-, hp⟩
  · obtain ⟨j, hj, e, he, ht, hm⟩ :=
      projectedTrace_pool_vote_before S epochOf rho hn hv hcol (Nat.le_succ k) hy hp hh
    exact ⟨j, hj.trans (Nat.lt_succ_self k), e, he, ht, hm⟩
  · exact projectedTrace_pool_vote_before S epochOf rho hn hv hcol le_rfl hy hp hh
  · obtain ⟨w, hw, w', hw', hne, hval, hval'⟩ := hp
    have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
    have hr := hac.localRun.upTo (hac.localRun.time_nonneg k)
    have hs := Trace.upTo_state (i := k + 1) (projectedTrace S epochOf rho hn).projAC y
      (fun j hj => hac.localRun.time_mono (Nat.lt_succ_iff.mp hj))
    have hpool := AC.state_pool_slotU _ hr.toU hac.vstart hy (k + 1) v.slot
    rw [hs] at hpool
    exact (hne (projectedTrace_pool_votes_unique S epochOf rho hn hv hcol le_rfl le_rfl
      hy hy hw hw' (hval ▸ hh) (hval'.trans hval.symm)
      ((hpool w hw).trans (hpool w' hw').symm))).elim

/-- Honest held votes cannot equivocate in a slot, including votes retained
in the post-call pool. This supplies the uniqueness premise of shared unlock. -/
theorem projectedTrace_held_votes_unique (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {k : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {Phi : AC.Frm (Fintype.card V) (List (FG.Att (Fintype.card V)))}
    {v w : AC.Vote (Fintype.card V)}
    (hvheld : v ∈ AC.heldVotes ((projectedTrace S epochOf rho hn).projAC.state y k)
      ((projectedTrace S epochOf rho hn).projAC.state y (k + 1)) Phi)
    (hwheld : w ∈ AC.heldVotes ((projectedTrace S epochOf rho hn).projAC.state y k)
      ((projectedTrace S epochOf rho hn).projAC.state y (k + 1)) Phi)
    (hh : rho.key v.val ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hval : w.val = v.val) (hslot : v.slot = w.slot) : v = w := by
  obtain ⟨a, -, e, he, hat, rfl⟩ :=
    projectedTrace_held_vote_before S epochOf rho hn hv hcol hy hvheld hh
  obtain ⟨b, -, f, hf, hbt, rfl⟩ :=
    projectedTrace_held_vote_before S epochOf rho hn hv hcol hy hwheld (hval ▸ hh)
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg k)
  have he' := AC.upTo_voteAt.mpr ⟨hat, he⟩
  have hf' := AC.upTo_voteAt.mpr ⟨hbt, hf⟩
  rw [hval] at hf'
  exact congrArg (fun e => e.msg)
    (AC.one_vote_per_slotU _ _ _ _ _ hr.toU _ hh a b e f he' hf' hslot).2

end Consensus.Goldilocks.Dynasty.Simulation

end
