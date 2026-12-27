module
public import ConsensusLeanTest.Layers.Slots.EpbsGoodObligations
public import ConsensusLeanTest.Layers.Slots.EpbsRelay
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Slots.EpbsLockVote
import ConsensusLeanTest.Layers.Slots.EpbsReady
import ConsensusLeanTest.Layers.Slots.EpbsRuns
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring

public section

/-! # A prompt network gives a good slot in today's ePBS

`onTime_of_prompt` and `good_of_prompt` say when a slot is on time and when it is good: the network
keeps its deadlines from 1 delay into the slot on, and the voters outnumber the others.
`passed_of_prompt` says that the votes of the payload committee go round. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run} [Ordered r] {c W η : Time}

/-! ## Who is up -/

omit [Ordered r] in
/-- Who is up for `d` delays, and did not vote early instead, is honest and awake until then. -/
theorem up_is {v : V} {s d : Nat} (h : v ∈ (run r c W η).up s d) (hd : d = 5 → v ∉ (run r c W η).early (s + 1)) :
    r.2.point.HonestAt v (time r (4 * s + d)) ∧ r.2.point.AwakeOnClosed v (time r (4 * s)) (time r (4 * s + d)) ∧ time r (4 * s + d) ≤ r.2.horizon := by
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨rfl, h⟩
  · exact ⟨h1, h2, h3⟩
  · exact (hd rfl h).elim

omit [Ordered r] in
/-- Such a node is read at its tick. -/
theorem at_late {v : V} {s d : Nat} (h2 : 2 ≤ d) (h6 : d ≤ 6) (hd : d = 5 → v ∉ (run r c W η).early (s + 1)) : EpbsRun.at r v (4 * s + d) = atTick r v (4 * s + d) := by
  rcases at_cases (r := r) v (4 * s + d) with ⟨h4, h⟩ | ⟨-, e⟩
  · obtain rfl : d = 5 := by omega
    rw [show (4 * s + 5) / 4 = s + 1 by omega] at h
    exact (hd rfl ⟨_, h⟩).elim
  · exact e

/-! ## What a voter has and sends -/

/-- **A voter has the place that it votes for.** -/
theorem voter_has (hc : Clean r) (ho : (honest r).Nonempty) (hW : 4 * r.1.ΔAC ≤ W) {x : V} {s : Nat} (hx : x ∈ (run r c W η).voters s) : (run r c W η).vote s x ∈ (EpbsRun.at r x (4 * s + 1)).has := by
  cases s with
  | zero =>
    rw [votes_start hc ho c W η hW hx]
    obtain ⟨t, h⟩ := good_any hc ho x (4 * 0 + 1)
    exact has_below hc h (b := (EpbsRun.at r x (4 * 0 + 1)).root) ⟨_, (Goldilocks.Store.cache_invariants _ _ _ _ h.fine.reach).1, rfl, nofun⟩ bot_le
  | succ s =>
    obtain ⟨t, A, z, y, k, C⟩ := cast_at hc c W η hW hx
    obtain ⟨X, hX, start⟩ := start_voter hc c W η (voter_up c W η hc hW s hx) C
    obtain ⟨-, -, -, -, h⟩ := voter_votes c W η hc ho hW hx C hX start
    exact h

omit [Ordered r] [Nonempty V] in
/-- What a node casts, it sends. -/
theorem cast_sends {x : V} {k : Nat} {m : Message (Fintype.card V)} (hm : Ballot m) (h : CastIn (sp := paramsOf r x) (eventLog r x k) m) : SendOrAdmitAt r x k m := by
  have hk := castIn_lt h
  obtain ⟨e, he, a, ha, h⟩ := h
  refine ⟨?_, hk, e, he, a, ha, .inl h⟩
  rcases hm with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> exact trivial

omit [Ordered r] in
/-- **A voter sent its vote** at most 1 delay into its slot. -/
theorem voter_sends (hc : Clean r) (hW : 4 * r.1.ΔAC ≤ W) {x : V} {s : Nat} (hx : x ∈ (run r c W η).voters s) :
    ∃ k y, SendOrAdmitAt r x k (.head y) ∧ y.slot = s ∧ evtTime r k ≤ time r (4 * s + 1) ∧ r.2.key y.signer = x ∧ target r s y.target = (run r c W η).vote s x := by
  have hv := hc.exec
  obtain ⟨k, y, hcast, hs⟩ := voter_cast hc c W η hW hx
  obtain ⟨m1, -, -, m4, -⟩ := (event_casts hv x k).own _ hcast
  refine ⟨k, y, cast_sends (.inl ⟨y, rfl⟩) hcast, hs, ?_, by rw [m1]; exact r.2.key.apply_symm_apply x, ?_⟩
  · rw [hs] at m4
    refine m4.trans (le_of_eq ?_)
    change 4 * r.1.ΔAC * (s : Int) + r.1.ΔAC = _
    unfold time; push_cast; ring
  · have h := released_head hv hcast
    rw [hs] at h
    exact congrArg (target r s) h.symm

/-! ## Slots -/

section Slot

variable {g cutoff : Time} {s : Nat}

/-- **A slot is on time** if the network keeps its deadlines while the votes travel. -/
theorem onTime_of_prompt (hc : Clean r) (ho : (honest r).Nonempty) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) (P : Prompt r g cutoff) (hg : g ≤ time r (4 * s + 1)) (hcut : time r (4 * s + 2) - 1 ≤ cutoff)
    (hm : ((epbsToday r c W η).others s).card < ((epbsToday r c W η).voters s).card) : (outcome r c W η).onTime s := by
  have hv := hc.exec
  change (heardRun r c W η).OnTime (parts r c W η).toCount s
  refine Chain.Run.OnTime.mk (fun x hx v hu => ?_) (fun x hx v hu hr => ?_) ?_
  · have hu : v ∈ (run r c W η).up s 2 := hu
    obtain ⟨u1, u2, u3⟩ := up_is hu fun h => absurd h (by decide)
    obtain ⟨k, y, hsend, hs, hk, e1, e2⟩ := voter_sends hc hW hx
    have h := head_arrives hc P hsend hs hk (by omega) (by omega) hg hcut u3 u1 u2
    rw [e1, e2] at h
    have hat : EpbsRun.at r v (4 * s + 2) = atTick r v (4 * s + 2) := at_late (c := c) (W := W) (η := η) le_rfl (by omega) fun h => absurd h (by decide)
    change _ ∈ (EpbsRun.at r v (4 * s + 2)).heads s
    rw [hat]
    refine h.resolve_right fun ⟨X, Y, hX, hY, hne⟩ => hne ?_
    have one : ∀ Z, (x, Z) ∈ (atTick r v (4 * s + 2)).heads s → Z = (run r c W η).vote s x := fun Z hZ => (seen_genuine c W η hc hW hη v s 2 x Z (by change _ ∈ (EpbsRun.at r v (4 * s + 2)).heads s; rw [hat]; exact hZ)).2 hx
    exact (one X hX).trans (one Y hY).symm
  · have hu : v ∈ (run r c W η).up s 2 := hu
    obtain ⟨u1, u2, u3⟩ := up_is hu fun h => absurd h (by decide)
    have hat : EpbsRun.at r v (4 * s + 2) = atTick r v (4 * s + 2) := at_late (c := c) (W := W) (η := η) le_rfl (by omega) fun h => absurd h (by decide)
    have hr : (EpbsRun.at r v (4 * s + 2)).root ≤ (run r c W η).vote s x := hr
    change _ ∈ (EpbsRun.at r v (4 * s + 2)).has
    rw [hat] at hr ⊢
    exact place_arrives hc ho P le_rfl (voter_has hc ho hW hx) hg hcut u3 u1 (fun u a b => u2 u ((time_mono (by omega)).trans a) b) hr
  · change ((heardRun r c W η).others s).ncard < ((run r c W η).voters s).ncard
    refine lt_of_le_of_lt (Set.ncard_le_ncard (t := (run r c W η).others s) (fun x hx => hx.1) (Set.toFinite _)) ?_
    change (↑((epbsToday r c W η).others s) : Set V).ncard < (↑((epbsToday r c W η).voters s) : Set V).ncard
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact hm

variable (hcut : ∀ d ≤ 6, time r (4 * s + d) ≤ r.2.horizon → time r (4 * s + d) - 1 ≤ cutoff)
include hcut

/-- A place that a node had reaches all who are up a delay later. -/
private theorem relayed (hc : Clean r) (ho : (honest r).Nonempty) (P : Prompt r g cutoff) {d : Nat} (h1 : 1 ≤ d) (h5 : d ≤ 5) (hg : g ≤ time r (4 * s + d)) {v : V} {T₀ : Nat} (hT : T₀ ≤ 4 * s + d) {X : Spot r} (hX : X ∈ (EpbsRun.at r v T₀).has)
    {u : V} (hu : u ∈ (run r c W η).up s (d + 1)) (hd : d + 1 = 5 → u ∉ (run r c W η).early (s + 1)) (hr : (EpbsRun.at r u (4 * s + (d + 1))).root ≤ X) : X ∈ (EpbsRun.at r u (4 * s + (d + 1))).has := by
  obtain ⟨u1, u2, u3⟩ := up_is hu hd
  rw [at_late (by omega) (by omega) hd] at hr ⊢
  exact place_arrives hc ho P hT hX hg (hcut _ (by omega) u3) u3 u1 (fun u a b => u2 u ((time_mono (by omega)).trans a) b) hr

omit [Ordered r] in
/-- So do votes, or two others of the same sender. -/
private theorem spread (hc : Clean r) (P : Prompt r g cutoff) {d : Nat} (h1 : 1 ≤ d) (h5 : d ≤ 5) (hg : g ≤ time r (4 * s + d)) {v : V} {i : Nat} (hi : ∀ j < i, evtTime r j ≤ time r (4 * s + d)) {y : HeadVote (Fintype.card V)} {t : Time}
    (hy : (y, t) ∈ (Reads.atCut r v i).node.ac.heads) (hs : y.slot = s) {u : V} (hu : u ∈ (run r c W η).up s (d + 1)) (hd : d + 1 = 5 → u ∉ (run r c W η).early (s + 1)) :
    (r.2.key y.signer, target r s y.target) ∈ (EpbsRun.at r u (4 * s + (d + 1))).heads s ∨ r.2.key y.signer ∈ votedTwice ((EpbsRun.at r u (4 * s + (d + 1))).heads s) := by
  obtain ⟨u1, u2, u3⟩ := up_is hu hd
  obtain ⟨j, hj, hsend, -⟩ := head_source hc.exec hy
  rw [at_late (by omega) (by omega) hd]
  exact head_arrives (T := 4 * s + d) hc P hsend hs (hi j hj) (by omega) (by omega) hg (hcut _ (by omega) u3) u3 u1 u2

/-- **A slot is good** if the network keeps its deadlines from its votes to its count, or until the run ends. -/
theorem good_of_prompt (hc : Clean r) (F : Follows r c W η) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) (P : Prompt r g cutoff) (hg : g ≤ time r (4 * s + 1)) (hh : time r (4 * s + 2) ≤ r.2.horizon)
    (hm : ((epbsToday r c W η).others s).card < ((epbsToday r c W η).voters s).card) : (outcome r c W η).good s := by
  have hv := hc.exec
  have ho := honest_nonempty (r := r) F.1.chain.enough
  have hg' : ∀ d, 1 ≤ d → g ≤ time r (4 * s + d) := fun d hd => hg.trans (time_mono (by omega))
  change (heardRun r c W η).Good (parts r c W η).toCount s ∧ (quick r).Arrive (heardRun r c W η) s
  refine ⟨⟨onTime_of_prompt hc ho hW hη P hg (hcut 2 (by omega) hh) hm, fun d h2 h5 v hvu u hu hd => ⟨?_, fun b hb hr => ?_⟩, fun i hi x hx v hu hr => ?_, fun x hx v hu he hr => ?_⟩, fun v w hw u hu => ⟨?_, fun x hx hr => ?_⟩⟩
  · -- votes go round
    rintro x X ⟨y, t, hy, -, hs, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨i, w⟩ := within_at hc v (4 * s + d)
    exact spread hcut hc P (by omega) h5 (hg' d (by omega)) w.time (w.heads hy) hs hu fun e => hd (by omega)
  · exact relayed hcut hc ho P (by omega) h5 (hg' d (by omega)) le_rfl hb hu (fun e => hd (by omega)) hr
  · exact relayed (d := 2) hcut hc ho P (by omega) (by omega) (hg' 2 (by omega)) (T₀ := 4 * i + 1) (by omega) (voter_has hc ho hW hx) hu (fun h => absurd h (by decide)) hr
  · -- the proposal of the next slot
    obtain ⟨p, Q⟩ := x
    obtain ⟨i, o, it, hev, -, -, hB, hBs, hA, -, rfl⟩ := leader_block hc c W η hx
    obtain ⟨u1, u2, u3⟩ := up_is (d := 5) hu fun _ => he
    have hat : EpbsRun.at r v (4 * s + 5) = atTick r v (4 * s + 5) := at_late (c := c) (W := W) (η := η) (by omega) (by omega) fun _ => he
    have hr : (EpbsRun.at r v (4 * s + 5)).root ≤ (proposal (⟨(it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p)).root⟩ : Name r)).block := hr
    rw [proposal_eq hc hB, hat] at hr
    have hr := TodayEpbs.block_le hr
    have hin := block_arrives hc P (T := 4 * s + 4) (w := v) hA (le_of_eq (by
      rw [evtTime_of_getElem hev]
      change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) = _
      unfold time; push_cast; ring)) (hg' 4 (by omega)) (hcut 5 (by omega) u3) u3 u1 (fun u a b => u2 u ((time_mono (by omega)).trans a) b) hr
    have hin := (good_atTick hv u1).in_frame hc hin hr
    have key : ∃ A ∈ (EpbsRun.at r v (4 * s + 5)).fg.toFrame.tree, A.slot = s + 1 ∧ proposal (⟨(it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p)).root⟩ : Name r) = proposal ⟨A.root⟩ :=
      ⟨_, by rw [hat]; exact hin, hBs, rfl⟩
    exact And.intro key (Nat.succ_pos s)
  · -- the votes behind early confirmations
    obtain ⟨d, k, m, z, -, hk, -, hin, -, ht, rfl⟩ := quick_facts hw
    rintro x X ⟨y, t, hy, -, hs, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact spread (d := 2) (i := k + 1) hcut hc P (by omega) (by omega) (hg' 2 (by omega)) (fun j hj => (evtTime_mono hv (Nat.le_of_lt_succ hj) hk).trans ht.le) ((check_in hv hin).2.2.1 hy) hs hu fun h => absurd h (by decide)
  · obtain ⟨d, hd, hw⟩ : ∃ d, (d = 1 ∨ d = 2) ∧ w ∈ quick r v s d := (List.mem_append.1 hw).elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨2, .inr rfl, h⟩
    obtain ⟨N, B, -, e⟩ := F.1.timed.moments v s d hd w hw
    rw [e] at hx
    exact relayed (d := 2) hcut hc ho P (by omega) (by omega) (hg' 2 (by omega)) (T₀ := 4 * s + d) (by omega) (B.blocks.2 hx.2.1) hu (fun h => absurd h (by decide)) hr

/-- **The votes of the payload committee go round** if the network keeps its deadlines from 3 delays into the slot on. -/
theorem passed_of_prompt (hc : Clean r) (P : Prompt r g cutoff) (hg : g ≤ time r (4 * s + 3)) : Passed (heardRun r c W η) (mail r) s := by
  rintro d h3 h4 v - u hu hd x X ⟨y, t, hy, -, hs, e⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have hd : d + 1 = 5 → u ∉ (run r c W η).early (s + 1) := fun e => hd (by omega)
  obtain ⟨u1, u2, u3⟩ := up_is hu hd
  obtain ⟨i, w⟩ := within_at hc v (4 * s + d)
  obtain ⟨j, hj, hsend, -⟩ := Family.pool_ptc_admitted hc.exec (w.ptc hy)
  change (r.2.key y.signer, reports r y.target) ∈ (EpbsRun.at r u (4 * s + (d + 1))).payloads s ∨ r.2.key y.signer ∈ votedTwice ((EpbsRun.at r u (4 * s + (d + 1))).payloads s)
  rw [at_late (by omega) (by omega) hd]
  exact ptc_arrives (T := 4 * s + d) hc P hsend hs (w.time j hj) (by omega) (by omega) (hg.trans (time_mono (by omega))) (hcut _ (by omega) u3) u3 u1 u2

end Slot

end Consensus.Layers.Slots.EpbsRun
end
