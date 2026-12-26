module
public import ConsensusLeanTest.Layers.Slots.TodayRunOrder
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
import ConsensusLeanTest.Layers.Slots.TodayVoting
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Members
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.CommitteeVotes
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What the node model assumes of messages holds in a run of today's engine

`messages`, the proof of `Messages`. Its parts about sleep and finality votes are in
`TodayRunOrder`.

**Votes** (`genuine`). Every vote that reaches a node is of a member of the slot's committee
(`call_vote`). If the member is still honest then, it has cast the vote, so it is a voter, or with a
look-back one of those that slept too long. If not, the look-ahead counts it as faulty. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V) {on : Bool}

/-- **A vote that reaches a node** is of a member of the slot's committee, and if the member is
honest then, it has cast it. -/
theorem call_vote [Ordered S rho hn] (c W η : Time) (hc : Clean S rho on) {v x : V} {k s : Nat}
    {X : Name S rho hn} (hk : (simTraceAt S rho hn).node k = rho.ownKey v)
    (h : TodayCalls.Call.vote s x X ∈ callsOf S rho hn k) :
    x ∈ (today S rho c W η).committee s ∧ (simTraceAt S rho hn).time k ≤ rho.horizon ∧
      (rho.point.HonestAt x ((simTraceAt S rho hn).time k) →
        ∃ j e, Compose.Growing.HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho)
          (rho.ownKey x) j e ∧ e.msg = ⟨rho.ownKey x, s, X.root⟩ ∧
          (simTraceAt S rho hn).time j ≤ (simTraceAt S rho hn).time k) := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hc.valid hc.digests
  have hK := Obligations.Growing.voteK_bindsSel S rho
  -- the vote is a message or one that the node casts
  have hm : (simTraceAt S rho hn).MsgCallAt (rho.ownKey v) k ⟨rho.ownKey x, s, X.root⟩ ∨
      ∃ ℓ, (simTraceAt S rho hn).CallAt (rho.ownKey v) k (.ac ℓ) ∧ ∃ e ∈ ℓ.emits,
        e.msg = ⟨rho.ownKey x, s, X.root⟩ := by
    have hmk : ∀ m : AC.Vote (Fintype.card V), voteCall S rho hn m = .vote s x X →
        m = ⟨rho.ownKey x, s, X.root⟩ := by
      rintro ⟨val, slot, head⟩ hm
      injection hm with h1 h2 h3
      subst h1 h3
      rw [← h2]
      exact congrArg (fun z => (⟨z, slot, head⟩ : AC.Vote _)) (rho.key.symm_apply_apply val).symm
    unfold callsOf at h
    split at h
    · split_ifs at h
      · cases List.mem_singleton.1 h
      · cases h
    · rename_i ℓ hl
      rcases List.mem_append.1 h with h | h
      · left
        split at h
        · cases List.mem_singleton.1 h
        · rename_i m hcm
          exact ⟨ℓ, ⟨hk, hl⟩, by rw [hcm, hmk m (List.mem_singleton.1 h).symm]⟩
        · cases h
      · right
        obtain ⟨e, he, hem⟩ := List.mem_map.1 h
        exact ⟨ℓ, ⟨hk, hl⟩, e, he, hmk _ hem⟩
    · cases h
  have hcall : (simTraceAt S rho hn).IsCall (rho.ownKey v) k := by
    rcases hm with ⟨ℓ, h, -⟩ | ⟨ℓ, h, -⟩ <;> exact ⟨_, h⟩
  obtain ⟨hh, -, hu⟩ := call_up S rho hn hv hcall
  have hy := mem_honest S rho hh
  have cast : ∀ {y i}, rho.point.HonestAt x ((simTraceAt S rho hn).time i) →
      (∃ ℓ, (simTraceAt S rho hn).CallAt y i (.ac ℓ) ∧ ∃ e ∈ ℓ.emits,
        e.msg = ⟨rho.ownKey x, s, X.root⟩) → y = rho.ownKey x →
      ∃ e, Compose.Growing.HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho)
        (rho.ownKey x) i e ∧ e.msg = ⟨rho.ownKey x, s, X.root⟩ := by
    rintro y i hx ⟨ℓ, hcl, e, he, hem⟩ rfl
    exact ⟨e, Compose.Growing.hVoteAt_iff.2
      ⟨mem_honest S rho hx, ℓ, Compose.projAC_callAt.2 hcl, he⟩, hem⟩
  refine ⟨selected_watched S rho c W η hn (((Obligations.Growing.voteK S rho).bindsSel_iff rho _).1
    hK s (rho.ownKey x) |>.1 ?_), hu, fun hx => ?_⟩
  · rcases hm with hm | ⟨ℓ, hcl, e, he, hem⟩
    · exact simTraceAt_msgCall_member S rho hn hK hm
    · have h1 := (Compose.Growing.castAt_spec_at hrun hnc hy
        ⟨Compose.projAC_callAt.2 hcl, he⟩).1
      have h2 := simTraceAt_vote_member S rho hn hv hK _ k e ⟨ℓ, Compose.projAC_callAt.2 hcl, he⟩
      rw [← h1, hem] at h2
      exact h2
  · rcases hm with hm | hm
    · obtain ⟨j, hj, hem⟩ := hrun.msg_unforgeable _ k _ hy hm (mem_honest S rho hx)
      have hle := hrun.time_mono hj.le
      obtain ⟨e, he, hem⟩ := cast (fun hf => hx (rho.point.faultyAt_mono hle hf)) hem rfl
      exact ⟨j, e, he, hem, hle⟩
    · obtain ⟨ℓ, hcl, e, he, hem⟩ := id hm
      have h1 := (Compose.Growing.castAt_spec_at hrun hnc hy
        ⟨Compose.projAC_callAt.2 hcl, he⟩).1
      rw [hem] at h1
      obtain ⟨e, he, hem⟩ := cast hx hm h1.symm
      exact ⟨k, e, he, hem, le_rfl⟩

/-- **Only voters and others vote**, and a voter's vote is the one that it cast. -/
theorem genuine [Ordered S rho hn] (c W η : Time) (hc : Clean S rho on) (hW : 4 * E.ΔAC ≤ W)
    (hη : η ≤ 0 ∨ 2 * E.ΔAC ≤ η) (v : V) (t s : Nat) (x : V) (X : Name S rho hn)
    (ht : t ≤ 4 * s + 6) (h : .vote s x X ∈ (run S rho hn c W η on).calls v t) :
    (x ∈ (run S rho hn c W η on).voters s ∨ x ∈ (run S rho hn c W η on).others s) ∧
      (x ∈ (run S rho hn c W η on).voters s → X = (run S rho hn c W η on).vote s x) := by
  classical
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  obtain ⟨w, hw⟩ : ∃ w, w = today S rho c W η := ⟨_, rfl⟩
  change (x ∈ (↑((today S rho c W η).voters s) : Set V) ∨
      x ∈ (↑((today S rho c W η).others s) : Set V)) ∧
    (x ∈ (↑((today S rho c W η).voters s) : Set V) → X = ⟨Today.vote S rho s x⟩)
  simp only [Finset.mem_coe]
  obtain ⟨k, -, hin, hk⟩ := (mem_calls S rho hn).1 h
  obtain ⟨hK, hu, hcast⟩ := call_vote S rho hn c W η hc hin.1 hk
  have hΔ := E.ΔAC_pos
  have hkt : (simTraceAt S rho hn).time k ≤ (today S rho c W η).time s 6 :=
    (inStep_le S rho hn hin).trans (time_mono ht)
  have e6 : (today S rho c W η).time s 6 = (today S rho c W η).time s 2 + 4 * E.ΔAC := by
    unfold World.time
    push_cast
    change _ = _ * E.ΔAC + _
    change _ * E.ΔAC = _
    ring
  have e2 : (today S rho c W η).time s 2 = (today S rho c W η).time s 0 + 2 * E.ΔAC := by
    unfold World.time
    push_cast
    change _ = _ * E.ΔAC + _
    change _ * E.ΔAC = _
    ring
  have e1 : (today S rho c W η).time s 1 = (today S rho c W η).time s 0 + E.ΔAC :=
    (today S rho c W η).time_succ s 0
  have view : ((today S rho c W η).view s).HonestAt x ((today S rho c W η).time s 2) →
      rho.point.HonestAt x ((simTraceAt S rho hn).time k) := fun hf =>
    World.view_honest hf (show _ ≤ _ + W by linarith) hu
  refine ⟨?_, fun hx => ?_⟩
  · by_cases hf : ((today S rho c W η).view s).HonestAt x ((today S rho c W η).time s 2)
    · obtain ⟨j, e, he, hem, hj⟩ := hcast (view hf)
      obtain ⟨hvote, hrel, h0, h1, -, hwin⟩ := cast_facts S rho c W η hn hv hc.digests he hem
      have hvt : ∃ t ≤ (today S rho c W η).time s 1, (today S rho c W η).Votes s x t :=
        ⟨_, h1, Today.ballot S rho s x (Today.vote S rho s x), Or.inl rfl, hvote ▸ hrel⟩
      by_cases hlong : (today S rho c W η).back ≤ 0 ∨ (today S rho c W η).point.AwakeOnClosed x
          (max 0 ((today S rho c W η).time s 2 - (today S rho c W η).catchUp - 1))
          ((today S rho c W η).time s 0)
      · exact Or.inl ((today S rho c W η).mem_voters.2 ⟨hK, hf, hvt, hlong⟩)
      · right
        have hb0 : ¬ (today S rho c W η).back ≤ 0 := fun h => hlong (Or.inl h)
        have hb2 : 2 * E.ΔAC ≤ (today S rho c W η).back := hη.resolve_left hb0
        unfold World.others
        simp only [hb0, ite_false]
        refine Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨Finset.mem_union_left _
          (Finset.mem_union_right _ ?_), hK⟩, fun hvo => hlong (World.voter_spec hvo).2.2.2⟩
        simp only [EnvPoint.awakeIn, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨_, max_le (((today S rho c W η).time_nonneg s 0).trans h0) (by linarith),
          by linarith, hf, hwin s (Nat.le_succ s) _ h0 le_rfl⟩
    · right
      have hx' : x ∈ ((today S rho c W η).view s).faultyAt ((today S rho c W η).time s 2) :=
        not_not.1 hf
      unfold World.others
      split_ifs with hb0
      · exact Finset.mem_inter.2 ⟨hx', hK⟩
      · exact Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨Finset.mem_union_right _ hx', hK⟩,
          fun hvo => hf (World.voter_spec hvo).2.1⟩
  · obtain ⟨j, e, he, hem, -⟩ := hcast (view (World.voter_spec hx).2.1)
    exact Name.ext (cast_facts S rho c W η hn hv hc.digests he hem).1

/-- **What the node model assumes of messages and sleep holds** in every clean run of today's
engine. -/
theorem messages : Messages S rho hn on where
  sleeps c W η hc := sleeps S rho hn c W η hc
  genuine c W η hc hW hη := genuine S rho hn c W η hc hW hη
  unforged c W η hc := unforged S rho hn c W η hc

end Consensus.Layers.Slots.TodayRun
end
