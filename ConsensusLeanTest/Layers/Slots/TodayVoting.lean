module
public import ConsensusLeanTest.Layers.Slots.TodayBlocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Members
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.VoteBranch
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.VoteForwardQueue
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What a vote tells of its voter, today

`todayVoting`, the proof of `TodayVoting`.

A node casts a vote only at a call that is no restart, in a state that has joined: it has not
restarted since the slot before began. A node restarts whenever it wakes up, so it has been awake
since then (`cast_awake`, from `AC.joined_awake`). The cast is within 1 delay of the slot's start,
the vote object leaves in the same event, it is the validator's vote, and the node has the block
(`cast_facts`).

A vote of an honest validator in an honest pool was cast by the validator (`today_own`). A vote
object or an envelope of its own that an honest validator sends goes back to its cast
(`today_cast`). And a pool holds only votes of validators that the slot's vote role selects, which
are the members of the committee that is watched (`today_member`). -/

namespace Consensus.Layers.Slots

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (c W η : Time) (hn : 1 ≤ Fintype.card V)

omit hn in
/-- The last cut of the time before `t` is at `t` or earlier. -/
theorem cutTime_pred_le (hs : rho.StructuralValid) {t : Time} (ht : 0 ≤ t) :
    rho.cutTime ((reads rho).endCut (t - 1)) ≤ t := by
  rcases lt_or_ge (t - 1) 0 with h | h
  · rw [endCut_neg S rho hs h]
    exact ht
  · exact (cutTime_endCut_le S rho h).trans (Int.sub_le_self _ (by norm_num))

/-- **A node that casts a vote has been awake since the slot before began.** -/
theorem cast_awake (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) {x : V} {k : Nat}
    {ℓ : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att _))}
    (hy : rho.ownKey x ∈ honestKeysAt S rho ((simTraceAt S rho hn).time k))
    (hcall : (simTraceAt S rho hn).projAC.CallAt (rho.ownKey x) k ℓ) (hemit : e ∈ ℓ.emits)
    (u : Time)
    (hu : max 0 ((S.params (pubOf E) hn).ts
      (((S.params (pubOf E) hn).slot ((simTraceAt S rho hn).time k) : Int) - 1)) ≤ u)
    (hu' : u ≤ (simTraceAt S rho hn).time k) : E.awake x u = true := by
  have hs := hv.toStructuralValid
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hs hcoll
  have hr := (Compose.Growing.acRun_upTo hrun hnc (hrun.time_nonneg k)).localRun
  have hc' : AC.CastAt ((simTraceAt S rho hn).projAC.upTo ((simTraceAt S rho hn).time k))
      (rho.ownKey x) k ℓ e := ⟨(Trace.upTo_callAt _).2 ⟨le_rfl, hcall⟩, hemit⟩
  obtain ⟨-, hkind, hj, -⟩ := AC.voteBranchAt_iff.1 (AC.voteBranchAt_of_castAt hr hy hc')
  have hne : ℓ.call ≠ .restart := by
    rcases hkind with ⟨h, -⟩ | ⟨m, h⟩ | ⟨B, h⟩ <;> rw [h] <;> exact nofun
  have hexec := hr.exec k ℓ hc'.1.2 (hc'.1.1 ▸ hy)
  rw [hc'.1.1] at hexec
  have hpost : AC.joined (S.params (pubOf E) hn)
      (((simTraceAt S rho hn).projAC.upTo ((simTraceAt S rho hn).time k)).post k)
      (((simTraceAt S rho hn).projAC.upTo ((simTraceAt S rho hn).time k)).time k) := by
    unfold AC.joined at hj ⊢
    have h := AC.step_restartTime (sp := S.params (pubOf E) hn) (rho.ownKey x)
      (((simTraceAt S rho hn).projAC.upTo ((simTraceAt S rho hn).time k)).state (rho.ownKey x) k)
      ℓ.frame (((simTraceAt S rho hn).projAC.upTo ((simTraceAt S rho hn).time k)).time k) ℓ.call
      hne
    rw [hexec] at h
    rw [h]
    exact hj
  have h := (AC.joined_awake _ _ _ _ _ hr _ hy k ℓ hc'.1 hpost).1 u hu hu'
  have h1 : (simTraceAt S rho hn).projAC.awake (rho.ownKey x) u :=
    ((Trace.upTo_awake _ _ _).1 h).1
  have h2 : (simTrace S rho hn).awake (rho.ownKey x) u := by
    rw [← simTraceAt_eq]
    exact h1
  have h3 := ((awakeAt_iff S rho hn _ _).1 ((simTrace_awake_iff S rho hn _ _).1 h2)).1
  rwa [show rho.key (rho.ownKey x) = x from rho.key.apply_symm_apply x] at h3

/-- **What a cast tells.** The vote is the validator's vote, the vote object leaves at the time of
the cast, which is in the first delay of the slot, the node has the block that it votes for, and it
has been awake since the slot before began. -/
theorem cast_facts (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) {x : V} {s X k : Nat}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att _))}
    (hk : Compose.Growing.HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho) (rho.ownKey x) k e)
    (he : e.msg = ⟨rho.ownKey x, s, X⟩) :
    X = Today.vote S rho s x ∧
      rho.releases x (Today.ballot S rho s x X) ((simTraceAt S rho hn).time k) ∧
      (today S rho c W η).time s 0 ≤ (simTraceAt S rho hn).time k ∧
      (simTraceAt S rho hn).time k ≤ (today S rho c W η).time s 1 ∧
      X ∈ (today S rho c W η).taken x ((simTraceAt S rho hn).time k) ∧
      ∀ i, s ≤ i + 1 → ∀ u, (today S rho c W η).time i 0 ≤ u →
        u ≤ (simTraceAt S rho hn).time k → E.awake x u = true := by
  have hs := hv.toStructuralValid
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hs hcoll
  obtain ⟨hvote, hrel⟩ := cast_is_vote S rho hn hv hcoll hk he
  obtain ⟨hhon, ℓ, hcall, hemit⟩ := Compose.Growing.hVoteAt_iff.1 hk
  have hsl := (Compose.Growing.castAt_spec_at hrun hnc hhon ⟨hcall, hemit⟩).2.1
  obtain ⟨⟨Hd, hHd, hroot, -⟩, hle⟩ := Compose.Growing.cast_head_fcRoot_at hrun hnc hhon
    ⟨hcall, hemit⟩
  rw [he] at hsl hle hroot
  have hsl' : s = (S.params (pubOf E) hn).slot ((simTraceAt S rho hn).time k) := hsl
  have hle' : (simTraceAt S rho hn).time k ≤
      (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ := hle
  have hroot' : Hd.root = X := hroot
  have hk0 := hrun.time_nonneg k
  have ht0 := ts_eq_time S rho c W η hn s
  have h0 : (today S rho c W η).time s 0 ≤ (simTraceAt S rho hn).time k := by
    rw [← ht0]
    exact (ProtocolBlocks.ts_le_iff_le_slot _ hk0 (s : Int)).2 (by exact_mod_cast hsl'.le)
  have h1 : (simTraceAt S rho hn).time k ≤ (today S rho c W η).time s 1 := by
    rw [(today S rho c W η).time_succ s 0, ← ht0]
    exact hle'
  -- the event of the cast: the validator is honest then
  have hl : (simTrace S rho hn).label k ≠ none := by
    have := (Compose.projAC_callAt.1 hcall).2
    rw [simTraceAt_eq] at this
    rw [this]
    exact Option.some_ne_none _
  obtain ⟨-, a, ev, -, hev, -, -, -, hnode, htime, -, -⟩ := simTrace_cut_origin S rho hn hl
  have hxe : ev.node = x := by
    have hc1 := (Compose.projAC_callAt.1 hcall).1
    rw [simTraceAt_eq] at hc1
    exact rho.key.symm.injective (hnode.symm.trans hc1)
  have hxk : x ∉ rho.faultyAt ((simTraceAt S rho hn).time k) := by
    rw [simTraceAt_eq, htime, ← hxe]
    exact hv.honest_only ev (List.mem_of_getElem? hev)
  have hwin : ∀ i, s ≤ i + 1 → ∀ u, (today S rho c W η).time i 0 ≤ u →
      u ≤ (simTraceAt S rho hn).time k → E.awake x u = true := by
    intro i hi u hu hu'
    refine cast_awake S rho hn hv hcoll hhon hcall hemit u (max_le
      (((today S rho c W η).time_nonneg i 0).trans hu) (le_trans ?_ hu)) hu'
    rw [← hsl', ← ts_eq_time S rho c W η hn i]
    simp only [AC.ACParams.ts]
    have hΔ := (S.params (pubOf E) hn).toParams.hΔ
    have hi' : (s : Int) - 1 ≤ i := by omega
    nlinarith
  refine ⟨hvote, hrel, h0, h1, ⟨hn, Hd, ?_, hroot'⟩, hwin⟩
  rw [Compose.Growing.frame_of_projAC_at hrun hhon hcall] at hHd
  exact tree_today S rho hn hv hk0 hxk (lt_cutMap_endCut S rho hn hl le_rfl).le hHd.1

omit hn in
/-- A validator that the vote role of a slot selects is a member of the committee that is watched
2 delays into the slot. -/
theorem selected_watched (hn : 1 ≤ Fintype.card V) {s : Nat} {x : V}
    (hx : rho.ownKey x ∈ rho.sel (S.vote.voteRole s)) : x ∈ (today S rho c W η).committee s := by
  change x ∈ Today.watched S rho ((today S rho c W η).time s 2)
  unfold Today.watched
  unfold VoteBinding.voteRole at hx
  cases hp : S.vote.participationKind with
  | none => exact Finset.mem_univ x
  | some k =>
    simp only [hp] at hx ⊢
    have hΔ := E.ΔAC_pos
    have h2 := (today S rho c W η).time_succ s 0
    have h3 := (today S rho c W η).time_succ s 1
    have h4 := (today S rho c W η).time_next s 0
    have hΔe : (today S rho c W η).point.env.ΔAC = E.ΔAC := rfl
    rw [hΔe] at h2 h3
    have h0 := (today S rho c W η).time_nonneg s 0
    have hslot : (S.params (pubOf E) hn).slot ((today S rho c W η).time s 2) = s :=
      ProtocolBlocks.slot_of_mem _ s (by rw [ts_eq_time S rho c W η hn]; linarith) (by
        rw [ts_eq_time S rho c W η hn, h4]
        have := (today S rho c W η).time_mono s (show 2 + 1 ≤ 0 + 4 by omega)
        have h5 := (today S rho c W η).time_succ s 2
        rw [hΔe] at h5
        linarith)
    have hdiv := ProtocolBlocks.slot_eq (S.params (pubOf E) hn)
      (show (0 : Time) ≤ (today S rho c W η).time s 2 by linarith)
    rw [hslot] at hdiv
    have hidx : ((today S rho c W η).time s 2 / (4 * E.ΔAC)).toNat = s := by
      have : (today S rho c W η).time s 2 / (4 * E.ΔAC) = (s : Int) := hdiv.symm
      rw [this]
      rfl
    rw [hidx]
    exact Finset.mem_map.2 ⟨rho.ownKey x, hx, rho.key.apply_symm_apply x⟩

omit hn in
/-- **`Voting.own` today**: a vote of a validator in the pool of a node is the validator's vote,
and the validator has sent it, if both are honest. -/
theorem today_own (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) (s d : Nat) (v : V)
    (hva : v ∈ (today S rho c W η).up s d) (x : V) (X : Nat)
    (hX : (x, X) ∈ (today S rho c W η).seen v s d)
    (hx : (today S rho c W η).point.HonestAt x ((today S rho c W η).time s d)) :
    X = (today S rho c W η).vote s x ∧
      ∃ t ≤ (today S rho c W η).time s d, (today S rho c W η).Votes s x t := by
  obtain ⟨hn, hm⟩ := hX
  rw [today_stateAt] at hm
  have hcut := cutTime_pred_le S rho hv.toStructuralValid ((today S rho c W η).time_nonneg s d)
  obtain ⟨k, e, hk, he, hkI⟩ := pool_vote_cast S rho hn hv (Nat.findGreatest_le _)
    (fun h => hva.1 (rho.faultyAt_mono hcut h)) (fun h => hx (rho.faultyAt_mono hcut h)) hm
  obtain ⟨hvote, hrel, -⟩ := cast_facts S rho c W η hn hv hcoll hk he
  exact ⟨hvote, _, hkI.trans hcut, Today.ballot S rho s x (Today.vote S rho s x), Or.inl rfl,
    hvote ▸ hrel⟩

omit hn in
/-- **`Voting.cast` today**: an honest validator that has sent its vote of a slot first sent it
within 1 delay of the slot's start, awake, with the block that it votes for, and awake since the
slot before began. -/
theorem today_cast (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) (s : Nat) (x : V)
    (t : Time) (hvt : (today S rho c W η).Votes s x t)
    (hx : (today S rho c W η).point.HonestAt x t) :
    ∃ t' ≤ t, (today S rho c W η).Votes s x t' ∧ t' ≤ (today S rho c W η).time s 1 ∧
      (today S rho c W η).point.env.awake x t' = true ∧
      (today S rho c W η).vote s x ∈ (today S rho c W η).taken x t' ∧
      ∀ i, s ≤ i + 1 → (today S rho c W η).point.AwakeOnClosed x ((today S rho c W η).time i 0)
        t' := by
  obtain ⟨m, hc, hsent⟩ := hvt
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have hs := hv.toStructuralValid
  have key : ∃ k e, Compose.Growing.HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho)
      (rho.ownKey x) k e ∧ e.msg = ⟨rho.ownKey x, s, Today.vote S rho s x⟩ ∧
      (simTraceAt S rho hn).time k ≤ t := by
    rcases hc with rfl | ⟨k', τ, rfl⟩
    · obtain ⟨k, e, hk, he, hkt, -⟩ := released_vote_cast S rho hn hv hsent
      exact ⟨k, e, hk, he, hkt⟩
    · obtain ⟨i, hsi, hrel⟩ := hsent
      obtain ⟨u, hs'⟩ := rho.signed_release_sender hrel rfl
      obtain ⟨hkv, -⟩ := sendsAt_node hsi hs'
      have hk : k' = rho.ownKey x := by
        rw [hkv]
        exact (rho.key.symm_apply_apply k').symm
      subst hk
      have hpool := released_voteForward_pool S rho hn hs hsi
        ⟨rho.ownKey x, s, Today.vote S rho s x⟩ hrel
      obtain ⟨ei, hei, rfl⟩ := sendsAt_event hsi
      have hct : rho.cutTime (i + 1) = ei.time := by simp only [Run.cutTime, hei]
      have hxi : x ∉ rho.faultyAt (rho.cutTime (i + 1)) := by rwa [hct]
      obtain ⟨k, e, hk, he, hkI⟩ := pool_vote_cast S rho hn hv
        (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp hei).1) hxi hxi hpool
      exact ⟨k, e, hk, he, hkI.trans_eq hct⟩
  obtain ⟨k, e, hk, he, hkt⟩ := key
  obtain ⟨-, hrel, h0, h1, hb, hwin⟩ := cast_facts S rho c W η hn hv hcoll hk he
  exact ⟨_, hkt, ⟨Today.ballot S rho s x (Today.vote S rho s x), Or.inl rfl, hrel⟩, h1,
    hwin s (Nat.le_succ s) _ h0 le_rfl, hb, fun i hi u hu hu' => hwin i hi u hu hu'⟩

omit hn in
/-- **`Voting.member` today**: the pool of an honest node holds only votes of members of the
slot's committee. -/
theorem today_member (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) (s d : Nat) (v : V)
    (hva : v ∈ (today S rho c W η).up s d) (x : V) (X : Nat)
    (hX : (x, X) ∈ (today S rho c W η).seen v s d) : x ∈ (today S rho c W η).committee s := by
  obtain ⟨hn, hm⟩ := hX
  rw [today_stateAt] at hm
  have hs := hv.toStructuralValid
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hs hcoll
  have hcut := cutTime_pred_le S rho hs ((today S rho c W η).time_nonneg s d)
  have hI : (reads rho).endCut ((today S rho c W η).time s d - 1) ≤ rho.events.length :=
    Nat.findGreatest_le _
  have hD := cutTime_nonneg S rho hs ((reads rho).endCut ((today S rho c W η).time s d - 1))
  have hy := mem_honest S rho fun h => hva.1 (rho.faultyAt_mono hcut h)
  have hb := fun k hk => time_le_of_lt_cutMap S rho hn hs hI (q := k) hk
  have h1 := Compose.projAC_state (hrun.upTo hD).toLocalRun hy
    (cutMap S rho hn ((reads rho).endCut ((today S rho c W η).time s d - 1)))
  rw [RunTrace.upTo_projAC, Trace.upTo_state (simTraceAt S rho hn).projAC _ hb,
    Trace.upTo_state (simTraceAt S rho hn) _ hb, ← simTraceAt_state_all S rho hn hs v _ hI] at h1
  have hm' : (⟨rho.ownKey x, s, X⟩ : AC.Vote (Fintype.card V)) ∈
      ((simTraceAt S rho hn).projAC.state (rho.ownKey v) (cutMap S rho hn
        ((reads rho).endCut ((today S rho c W η).time s d - 1)))).pool s := by
    rw [h1]
    exact hm
  have hK := (Obligations.Growing.voteK_committeeP S rho hn hv hnc hrun).1 _ _ hy _ hb s _ hm'
  exact selected_watched S rho c W η hn ((((Obligations.Growing.voteK S rho).bindsSel_iff rho _).1
    (Obligations.Growing.voteK_bindsSel S rho) s (rho.ownKey x)).1 hK)

/-- **Today's votes tell of their voters what the map asks** (`TodayVoting`). -/
theorem todayVoting : TodayVoting := by
  intro V _ _ E S rho c W η hs hf hc
  have hv : rho.ExecutionValid := ⟨hs, hf⟩
  exact
    { own := fun s d _ v hva x X hX hx => today_own S rho c W η hv hc s d v hva x X hX hx
      cast := today_cast S rho c W η hv hc
      member := fun s d _ v hva x X hX => today_member S rho c W η hv hc s d v hva x X hX }

end Consensus.Layers.Slots
end
