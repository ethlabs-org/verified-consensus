module
public import ConsensusLeanTest.Layers.Slots.TodayAdmits
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLean.Lemmas.Model.Invented
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Core
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Inclusion
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.VoteBranch
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Groups
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A voter casts its vote, today

`today_casts`, the clause `Sends.casts` for today's engine. A validator that is honest and awake
1 delay into a slot, has not restarted since the slot before began, and may vote in the slot, has
cast a vote of the slot by then (`voter_casts`): its node ticks then, and the tick votes unless
the node has voted in the slot already. The vote object leaves in the same event, its head is the
validator's vote, and the node has the block it votes for. -/

namespace Consensus.Layers.Slots

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (c W η : Time) (hn : 1 ≤ Fintype.card V)

/-- The cuts of today's trace before an engine cut are at that cut's time or earlier. -/
theorem time_le_of_lt_cutMap (hs : rho.StructuralValid) {I q : Nat}
    (hI : I ≤ rho.events.length) (hq : q < cutMap S rho hn I) :
    (simTraceAt S rho hn).time q ≤ rho.cutTime I := by
  rw [simTraceAt_eq]
  have hlen : q < (allCuts S rho hn).length := by
    rw [length_allCuts]
    exact hq.trans_le (cutMap_mono S rho hn hI)
  have hl : (simTrace S rho hn).label q ≠ none := by
    rw [simTrace_label, List.getElem?_eq_getElem hlen]
    simp
  obtain ⟨-, a, ev, -, hev, hlo, -, -, -, ht, -, -⟩ := simTrace_cut_origin S rho hn hl
  have haI : a < I := by
    by_contra h
    have := cutMap_mono S rho hn (show I ≤ a by omega)
    omega
  rw [ht]
  exact Run.time_le_cutTime hs hI haI hev

/-- **A cast of a validator in a slot is its vote**, and the vote object leaves at the time of the
cast. -/
theorem cast_is_vote (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) {x : V} {s X k : Nat}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att _))}
    (hk : Compose.Growing.HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho) (rho.ownKey x) k e)
    (he : e.msg = ⟨rho.ownKey x, s, X⟩) :
    X = Today.vote S rho s x ∧
      rho.releases x (Today.ballot S rho s x X) ((simTraceAt S rho hn).time k) := by
  obtain ⟨hhon, ℓ, hcall, hemit⟩ := Compose.Growing.hVoteAt_iff.1 hk
  have h := (releasedFrom_iff S rho _ _ _).1 (simTraceAt_vote_released S rho hn hv (rho.ownKey x)
    k _ hhon ⟨ℓ, Compose.projAC_callAt.1 hcall, e, hemit, he⟩)
  have e' : rho.key (rho.ownKey x) = x := rho.key.apply_symm_apply x
  rw [e'] at h
  refine ⟨?_, h⟩
  have hrel : ∃ X' t, rho.releases x (Today.ballot S rho s x X') t := ⟨X, _, h⟩
  obtain ⟨t', hr'⟩ := Classical.epsilon_spec hrel
  obtain ⟨k', e', hk', he', -⟩ := released_vote_cast S rho hn hv hr'
  have heq := (Compose.Growing.one_vote_per_slot_at (simTraceAt_goldilocksRun S rho hn hv)
    (noCollRun_simTraceAt S rho hn hv.toStructuralValid hcoll) hk hk' (by rw [he, he'])).2
  exact congrArg AC.Vote.head (he.symm.trans (heq ▸ he'))

/-- **A node that has been awake since the slot before began has joined**: it has not restarted
since then, because a node restarts only when it wakes up. -/
theorem joined_awake (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) {x : V} {d : Time}
    (hd0 : 0 ≤ d) (hx : x ∉ rho.faultyAt d)
    (haw : ∀ u, 0 ≤ u → (S.params (pubOf E) hn).ts
      (((S.params (pubOf E) hn).slot d : Int) - 1) ≤ u → u ≤ d → E.awake x u = true) (c : Nat) :
    AC.joined (S.params (pubOf E) hn)
      (((simTraceAt S rho hn).projAC.upTo d).state (rho.ownKey x) c) d := by
  have hs := hv.toStructuralValid
  have hacr := Compose.Growing.acRun_upTo (simTraceAt_goldilocksRun S rho hn hv)
    (noCollRun_simTraceAt S rho hn hs hcoll) hd0
  have hkey : rho.key (rho.ownKey x) = x := rho.key.apply_symm_apply x
  unfold AC.joined
  rcases AC.restartTime_state hacr.localRun hacr.vstart (mem_honest S rho hx) c with
    h | ⟨r, -, hrs, h⟩ <;> rw [h]
  · exact bot_le
  · refine WithBot.coe_le_coe.mpr ?_
    obtain ⟨hrd, hrs'⟩ := ACTrace.upTo_restartAt.1 hrs
    have hrr := Compose.projAC_restartAt.1 hrs'
    rw [simTraceAt_eq] at hrr
    obtain ⟨i, -, -, hei⟩ := simTrace_restart_event S rho hn hrr
    obtain ⟨hpos, -, hw⟩ := hs.restart_at_wake _ _ (List.mem_of_getElem? hei)
    rw [hkey] at hw
    have htr : ((simTraceAt S rho hn).projAC.upTo d).time r = (simTrace S rho hn).time r := by
      rw [← simTraceAt_eq]
      rfl
    have hrd' : (simTrace S rho hn).time r ≤ d := by
      rw [← simTraceAt_eq]
      exact hrd
    rw [htr]
    by_contra hgt
    have h1 := haw ((simTrace S rho hn).time r - 1) (Int.sub_nonneg_of_le hpos)
      (Int.le_sub_one_of_lt (lt_of_not_ge hgt)) ((Int.sub_le_self _ (by norm_num)).trans hrd')
    rw [hw] at h1
    cases h1

/-- **A validator that may vote in a slot casts a vote of the slot 1 delay into it at the
latest**, if it is honest and awake then and has not restarted since the slot before began. -/
theorem voter_casts (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) {x : V} {s : Nat}
    (hd : (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ ≤ rho.horizon)
    (hx : x ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ))
    (haw : ∀ u, 0 ≤ u → (S.params (pubOf E) hn).ts ((s : Int) - 1) ≤ u →
      u ≤ (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ → E.awake x u = true)
    (hsel : rho.ownKey x ∈ rho.sel (S.vote.voteRole s)) :
    ∃ j ℓ e, (simTraceAt S rho hn).projAC.CallAt (rho.ownKey x) j ℓ ∧ e ∈ ℓ.emits ∧
      e.msg.val = rho.ownKey x ∧ e.msg.slot = s ∧
      (simTraceAt S rho hn).time j ≤
        (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ := by
  have hs := hv.toStructuralValid
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hs hcoll
  have hΔ := (S.params (pubOf E) hn).toParams.hΔ
  have hts : (S.params (pubOf E) hn).ts ((s : Int) - 1) =
      (S.params (pubOf E) hn).ts s - 4 * (S.params (pubOf E) hn).Δ := by
    simp only [AC.ACParams.ts]
    ring
  have hts0 : 0 ≤ (S.params (pubOf E) hn).ts s := by
    simp only [AC.ACParams.ts]
    positivity
  have hpub : (S.params (pubOf E) hn).toParams.IsPublic
      ((S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ) :=
    ⟨4 * s + 1, by simp only [AC.ACParams.ts]; ring⟩
  have hslot : (S.params (pubOf E) hn).slot
      ((S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ) = s :=
    ProtocolBlocks.slot_of_mem _ s (by linarith) (by
      simp only [AC.ACParams.ts]
      push_cast
      linarith)
  obtain ⟨d, hdd⟩ : ∃ d, d = (S.params (pubOf E) hn).ts s + (S.params (pubOf E) hn).Δ := ⟨_, rfl⟩
  rw [← hdd] at hd hx haw hpub hslot ⊢
  have hd0 : 0 ≤ d := by linarith
  have hpref := hrun.upTo hd0
  have hacr := Compose.Growing.acRun_upTo hrun hnc hd0
  have hr := hacr.localRun
  have hy := mem_honest S rho hx
  have hkey : rho.key (rho.ownKey x) = x := rho.key.apply_symm_apply x
  have hdr := Healing.projection_driven_of_run hpref (hnc.upTo d) hpref.genesis_root_ok
  rw [RunTrace.upTo_projAC] at hdr
  have hawake : (simTrace S rho hn).awake (rho.ownKey x) d :=
    (simTrace_awake_iff S rho hn _ _).2 ((awakeAt_iff S rho hn _ _).2
      ⟨by rw [hkey]; exact haw _ hd0 (by linarith) le_rfl, hd0, hd⟩)
  obtain ⟨c, ℓ, hc, hcall, htc⟩ := hdr.tick _ hy _ hd0 hpub
    ((Trace.upTo_awake _ _ _).2 ⟨simTraceAt_eq S rho hn ▸ hawake, le_rfl⟩)
  have hj : AC.joined (S.params (pubOf E) hn)
      (((simTraceAt S rho hn).projAC.upTo d).state (rho.ownKey x) c)
      (((simTraceAt S rho hn).projAC.upTo d).time c) := by
    rw [htc]
    exact joined_awake S rho hn hv hcoll hd0 hx
      (fun u h0 h1 h2 => haw u h0 (by rwa [hslot] at h1) h2) c
  have hvote : ∃ j ℓ' R, AC.VoteBranchAt ((simTraceAt S rho hn).projAC.upTo d)
      (rho.ownKey x) j ℓ' R ∧ (S.params (pubOf E) hn).slot
        (((simTraceAt S rho hn).projAC.upTo d).time j) = s := by
    by_cases hvs : (((simTraceAt S rho hn).projAC.upTo d).state (rho.ownKey x) c).votedSlot =
        ((S.params (pubOf E) hn).slot (((simTraceAt S rho hn).projAC.upTo d).time c) : Int)
    · obtain ⟨j, -, ℓ', R, hb, hsl⟩ := AC.voteBranchAt_of_votedSlot hr hacr.vstart hy c _ hvs
      exact ⟨j, ℓ', R, hb, by rw [hsl, htc, hslot]⟩
    · obtain ⟨R, hb⟩ := AC.voteBranchAt_of_tick hr hy hc hcall
        (by rw [htc, hslot]; exact hdd) hj hvs
      exact ⟨c, ℓ, R, hb, by rw [htc, hslot]⟩
  obtain ⟨j, ℓ', R, hb, hsl⟩ := hvote
  have hmay : (((simTraceAt S rho hn).projAC.upTo d).state (rho.ownKey x) j).mayVote
      ((S.params (pubOf E) hn).slot (((simTraceAt S rho hn).projAC.upTo d).time j)) = true := by
    rw [hsl, AC.trace_mayVote hr hy j, ← AC.trace_mayVote hr hy 0]
    have h0 := simTraceAt_mayVote S rho hn hs (rho.ownKey x) 0
    change ((simTraceAt S rho hn).state (rho.ownKey x) 0).ac.mayVote s = true
    rw [h0]
    simpa using hsel
  obtain ⟨e, ⟨hcall', hemit⟩, -, hval, hslot'⟩ := AC.castAt_of_voteBranchAt hr hy hb hmay
  obtain ⟨hle, hcallfull⟩ := (Trace.upTo_callAt _).1 hcall'
  exact ⟨j, ℓ', e, hcallfull, hemit, hval, hslot'.trans hsl, hle⟩

omit hn in
/-- A member of the committee that is watched 2 delays into a slot may vote in the slot. -/
theorem watched_selected (hs : rho.StructuralValid) {s : Nat} {x : V}
    (hK : x ∈ (today S rho c W η).committee s) : rho.ownKey x ∈ rho.sel (S.vote.voteRole s) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  change x ∈ Today.watched S rho ((today S rho c W η).time s 2) at hK
  unfold Today.watched at hK
  unfold VoteBinding.voteRole
  cases hp : S.vote.participationKind with
  | none => exact poll_selected S rho hs x
  | some k =>
    simp only [hp] at hK ⊢
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hK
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
    rw [hidx] at hy
    have hkey : rho.ownKey (rho.key y) = y := rho.key.symm_apply_apply y
    change rho.ownKey (rho.key y) ∈ _
    rw [hkey]
    exact hy

omit hn in
/-- **`Sends.casts` today**: a member that is ready 2 delays into a slot that the run reaches has
sent its vote 1 delay into the slot, and has the block that it votes for. -/
theorem today_casts (hv : rho.ExecutionValid) (hcoll : ¬ rho.HashCollision) (hW : 0 ≤ W)
    (hc6 : 6 * E.ΔAC ≤ c) (s : Nat)
    (hh : (today S rho c W η).time s 2 ≤ (today S rho c W η).point.horizon) (x : V)
    (hx : x ∈ (today S rho c W η).ready s) :
    ∃ m t, (today S rho c W η).carries m s x ((today S rho c W η).vote s x) ∧
      t ≤ (today S rho c W η).time s 1 ∧ (today S rho c W η).log.sent x m t ∧
      (today S rho c W η).vote s x ∈ (today S rho c W η).taken x t := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have hs := hv.toStructuralValid
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hs hcoll
  obtain ⟨hready, hK⟩ := Finset.mem_inter.1 hx
  have hr : ((today S rho c W η).view s).Ready (today S rho c W η).catchUp x
      ((today S rho c W η).time s 2) := by
    simpa [EnvPoint.readyAt] using hready
  have hΔe : (today S rho c W η).point.env.ΔAC = E.ΔAC := rfl
  have hΔs : (S.params (pubOf E) hn).Δ = E.ΔAC := rfl
  have hΔ := E.ΔAC_pos
  have h1 : (today S rho c W η).time s 1 = (today S rho c W η).time s 0 + E.ΔAC :=
    (today S rho c W η).time_succ s 0
  have h2 : (today S rho c W η).time s 2 = (today S rho c W η).time s 1 + E.ΔAC :=
    (today S rho c W η).time_succ s 1
  have hcc : (today S rho c W η).catchUp = c := rfl
  have ht0 := ts_eq_time S rho c W η hn s
  have hts : (S.params (pubOf E) hn).ts ((s : Int) - 1) =
      (S.params (pubOf E) hn).ts s - 4 * E.ΔAC := by
    simp only [AC.ACParams.ts]
    ring
  have hx2 : x ∉ rho.faultyAt ((today S rho c W η).time s 2) :=
    fun h => hr.1 (rho.faultyAt_mono (le_min (le_add_of_nonneg_right hW) hh) h)
  obtain ⟨j, ℓ, e, hcall, hemit, hval, hsl, hle⟩ := voter_casts S rho hn hv hcoll (x := x)
    (s := s) (by rw [ht0, hΔs]; exact le_trans (by linarith) hh)
    (fun h => hx2 (rho.faultyAt_mono (by rw [ht0, hΔs]; linarith) h))
    (fun u hu0 hu1 hu2 => hr.2 u (max_le hu0 (by rw [hts, ht0] at hu1; rw [hcc]; linarith))
      (by rw [ht0, hΔs] at hu2; linarith))
    (watched_selected S rho c W η hs hK)
  rw [ht0, hΔs] at hle
  have he : e.msg = ⟨rho.ownKey x, s, e.msg.head⟩ := by
    rcases hmsg : e.msg with ⟨a, b, h⟩
    rw [hmsg] at hval hsl
    obtain rfl : a = rho.ownKey x := hval
    obtain rfl : b = s := hsl
    rfl
  have hxj : x ∉ rho.faultyAt ((simTraceAt S rho hn).time j) :=
    fun h => hx2 (rho.faultyAt_mono (by linarith) h)
  have hhon := mem_honest S rho hxj
  have hk := Compose.Growing.hVoteAt_iff.2 ⟨hhon, ℓ, hcall, hemit⟩
  obtain ⟨hvote, hrel⟩ := cast_is_vote S rho hn hv hcoll hk he
  refine ⟨Today.ballot S rho s x (Today.vote S rho s x), (simTraceAt S rho hn).time j, Or.inl rfl,
    by linarith, hvote ▸ hrel, hn, ?_⟩
  obtain ⟨⟨Hd, hHd, hroot, -⟩, -⟩ := Compose.Growing.cast_head_fcRoot_at hrun hnc hhon
    ⟨hcall, hemit⟩
  rw [Compose.Growing.frame_of_projAC_at hrun hhon hcall] at hHd
  have hj0 := hrun.time_nonneg j
  have hcut := cutTime_endCut_le S rho hj0
  have hI : (reads rho).endCut ((simTraceAt S rho hn).time j) ≤ rho.events.length :=
    Nat.findGreatest_le _
  have hjI : j ≤ cutMap S rho hn ((reads rho).endCut ((simTraceAt S rho hn).time j)) := by
    have hl : (simTrace S rho hn).label j ≠ none := by
      have := (Compose.projAC_callAt.1 hcall).2
      rw [simTraceAt_eq] at this
      rw [this]
      exact Option.some_ne_none _
    obtain ⟨-, a, ev, -, hev, -, hhi, -, -, htime, -, -⟩ := simTrace_cut_origin S rho hn hl
    have haI := lt_endCut S rho hev (D := (simTraceAt S rho hn).time j) (by
      rw [simTraceAt_eq, htime])
    exact hhi.le.trans (cutMap_mono S rho hn (Nat.succ_le_of_lt haI))
  have htree := Compose.Growing.tree_mono_at hrun (cutTime_nonneg S rho hs _)
    (mem_honest S rho fun h => hxj (rho.faultyAt_mono hcut h))
    (fun q hq => time_le_of_lt_cutMap S rho hn hs hI hq) hjI hHd.1
  rw [← simTraceAt_state_all S rho hn hs x _ hI] at htree
  have hvx : (today S rho c W η).vote s x = Hd.root := (hroot.trans hvote).symm
  exact ⟨Hd, by rw [today_stateAt]; exact htree, hvx.symm⟩

end Consensus.Layers.Slots
end
