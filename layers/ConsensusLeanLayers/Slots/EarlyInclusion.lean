module
public import ConsensusLeanLayers.Slots.TodayRunCorrect
public import ConsensusLeanLayers.Slots.TodayRunLeaders
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayBlocks
import ConsensusLeanLayers.Slots.TodayCasts
import ConsensusLeanLayers.Slots.TodayProof
import ConsensusLeanLayers.Slots.TodayRunAssumed
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunHealthySlots
import ConsensusLeanLayers.Slots.TodayRunReadSafe
import ConsensusLeanLayers.Slots.TodayVoting
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Chains
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks: with optimistic confirmation a block is read 2 delays after its slot started

`early_inclusion`: in a sleepy run with optimistic confirmation, let the leader of a slot be ready
when the slot starts, at time `t`, and still honest one delay later. Let three quarters of the
committee vote. Then the leader's block is on the chain that every ready user reads from `t + 2Δ`
on. Without optimistic confirmation, or with fewer voters, the certified latency says `t + 6Δ`.

* **Who counts as voting**: the members that are awake from the start of the slot before until
  `t + Δ`, and honest until `t + 7Δ` or the end of the run. This is how the certified sleepy
  situation counts honest members too: whoever turns faulty within 5 delays counts as faulty.
* **Which users**: those that are ready when they read, and were awake from the start of the slot
  before until `t + 2Δ`. A user that wakes up later reads the block once the slot is counted, as the
  certified latency says.
* The block has every transaction that users gave to an honest node by `t - Δ`. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain Optimistic.Link

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-- **The members that vote in the slot that starts at time `t`**, as far as today's conditions
say. -/
def Voting (rho : Run (compiled (goldilocks S)) E) (t : Time) : Set V :=
  {x | x ∈ committee rho (t + 2 * E.ΔAC) ∧
    rho.point.HonestAt x (rho.point.lookAhead (5 * E.ΔAC) (t + 2 * E.ΔAC)) ∧
      rho.point.AwakeOnClosed x (t - 4 * E.ΔAC) (t + E.ΔAC)}

/-- They are voters of the slot. -/
private theorem voting_sub (hc : Faithful S rho on) {c η : Time} (hη : η ≤ 0) {n : Nat}
    (hz : time E (4 * (n + 1) + 2) ≤ rho.horizon) :
    Voting rho (time E (4 * (n + 1))) ⊆
      ↑((today S rho c (5 * E.ΔAC) η).voters (n + 1)) ∩
        (↑((today S rho c (5 * E.ΔAC) η).committee (n + 1)) : Set V) := by
  rintro x ⟨hK, hh, ha⟩
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hΔ := E.ΔAC_pos
  have t2 : time E (4 * (n + 1) + 2) = time E (4 * (n + 1)) + 2 * E.ΔAC := by
    unfold time
    push_cast
    ring
  have hK : x ∈ (today S rho c (5 * E.ΔAC) η).committee (n + 1) := by
    rw [watched_eq, ← t2] at hK
    exact hK
  have t0 := ts_time (E := E) S hn (n + 1) 0
  rw [Nat.cast_zero, zero_mul, add_zero, add_zero] at t0
  have hh' : ∀ τ ≤ time E (4 * (n + 1)) + 2 * E.ΔAC, rho.point.HonestAt x τ := fun τ hτ hf =>
    hh (rho.point.faultyAt_mono (le_min (hτ.trans (by linarith)) (hτ.trans (t2 ▸ hz))) hf)
  obtain ⟨j, ℓ, e, hcall, hemit, hval, hslot, hle⟩ := voter_casts S rho hn hv hc.digests (x := x)
    (s := n + 1) (by
      change (par E S hn).ts _ + E.ΔAC ≤ _
      rw [t0]
      linarith) (by
      change ¬ x ∈ rho.faultyAt ((par E S hn).ts _ + E.ΔAC)
      rw [t0]
      exact hh' _ (by linarith)) (fun u h0 h1 h2 => ha u (by
      have e : (par E S hn).ts (((n + 1 : Nat) : Int) - 1) =
          (par E S hn).ts ((n + 1 : Nat) : Int) - 4 * E.ΔAC := by
        change 4 * E.ΔAC * _ = 4 * E.ΔAC * _ - _
        ring
      change (par E S hn).ts _ ≤ u at h1
      rw [e, t0] at h1
      exact h1) (by
      change u ≤ (par E S hn).ts _ + E.ΔAC at h2
      rwa [t0] at h2)) (watched_selected S rho c (5 * E.ΔAC) η hc.valid hK)
  change _ ≤ (par E S hn).ts _ + E.ΔAC at hle
  rw [t0] at hle
  have hem : e.msg = ⟨rho.ownKey x, n + 1, e.msg.head⟩ := by
    rcases hm : e.msg with ⟨a, b, d⟩
    rw [hm] at hval hslot
    exact congrArg₂ (fun a b => (⟨a, b, d⟩ : AC.Vote _)) hval hslot
  obtain ⟨h1, h2⟩ := cast_is_vote S rho hn hv hc.digests (Compose.Growing.hVoteAt_iff.2
    ⟨mem_honest S rho (hh' _ (hle.trans (by linarith))), ℓ, hcall, hemit⟩) hem
  rw [h1] at h2
  refine ⟨(World.mem_voters _).2 ⟨hK, ?_, ⟨_, hle.trans (le_of_eq ?_), _, .inl rfl, h2⟩,
    .inl hη⟩, hK⟩
  · change rho.point.HonestAt x (rho.point.lookAhead (5 * E.ΔAC) (time E (4 * (n + 1) + 2)))
    rw [t2]
    exact hh
  · change _ = time E (4 * (n + 1) + 1)
    unfold time
    push_cast
    ring

/-- **With optimistic confirmation a leader's block is read 2 delays after its slot started**, for
any quorum rule. `P` is the block. -/
theorem early_inclusion (hc : Faithful S rho true) (hF : NoneAlone S rho hn)
    (h : Sleepy (goldilocksSleepyAdvert S) rho) {n : Nat}
    (hz : time E (4 * (n + 1)) ≤ rho.horizon)
    (led : Led S rho (delays rho (goldilocksSleepyAdvert S).params.catchUp) n)
    (hq : 3 * (committee rho (time E (4 * (n + 1)) + 2 * E.ΔAC)).card ≤
      4 * (Voting rho (time E (4 * (n + 1)))).ncard) :
    ∃ P ∈ held S rho hn, P.slot = n + 1 ∧
      (∀ x t, t + E.ΔAC ≤ time E (4 * (n + 1)) → rho.point.SubmittedToSome x t →
        x ∈ decodeTxs P.input) ∧
      ∀ v z, time E (4 * (n + 1)) + 2 * E.ΔAC ≤ z → z ≤ rho.horizon →
        rho.point.AwakeOnClosed v (time E (4 * n)) (time E (4 * (n + 1)) + 2 * E.ΔAC) →
          rho.point.Ready (delays rho (goldilocksSleepyAdvert S).params.catchUp) v z →
            headerOf _ P ∈ (chainTrace rho).readAt .confirmed v z := by
  have hΔ := E.ΔAC_pos
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  obtain ⟨o, H⟩ := sleepy_early (hn := hn) hc hF h
  obtain ⟨k, P, L⟩ := leads_block (hn := hn) hc hz led
  obtain ⟨only, hPh⟩ := L.only (W := 5 * E.ΔAC) (η := 0) hc H.valid hz
  obtain ⟨-, p2, -⟩ := proposal_eq hc hPh
  have hs : rho.log.PSync rho.point 0 := h.1
  refine ⟨P, hPh, L.slot, fun x t ht hx => brings_txs hc L hs ht (by
    have := time_mono (E := E) (show 1 ≤ 4 * (n + 1) by omega)
    unfold time at this ⊢
    push_cast at this ⊢
    linarith) hz hx, fun v z h2 hzh hup hrd => ?_⟩
  have t2 : time E (4 * (n + 1) + 2) = time E (4 * (n + 1)) + 2 * E.ΔAC := by
    unfold time
    push_cast
    ring
  rw [← t2] at h2 hup
  have h0 := (time_nonneg (E := E) _).trans h2
  have h2h := h2.trans hzh
  obtain ⟨T, hT⟩ := exists_within (E := E) h0
  have h5 := time_lt (h2.trans_lt hT.2)
  obtain ⟨T, rfl⟩ : ∃ q, T = q + 1 := ⟨T - 1, by omega⟩
  obtain ⟨i, R⟩ := asks_end (hn := hn) hc
    (delays rho (goldilocksSleepyAdvert S).params.catchUp) (5 * E.ΔAC) 0 (by omega)
      (time_step (E := E) T ▸ hT.1) hT.2 hrd catch_up hzh
  have hon : ∀ q, time E q ≤ z → rho.point.HonestAt v (time E q) := fun q hq hf =>
    hrd.1 (rho.point.faultyAt_mono hq hf)
  have up : ∀ s d, 4 * n ≤ 4 * s → 4 * s + d ≤ 4 * (n + 1) + 2 →
      v ∈ (run S rho hn (delays rho (goldilocksSleepyAdvert S).params.catchUp) (5 * E.ΔAC) 0
        true).upTo s d := fun s d h3 h4 =>
    (upTo_eq _ _ _ hc (s := s) (d := d) ((time_le h4).trans h2h)).ge
      ⟨hon _ ((time_le h4).trans h2), fun u h6 h7 => hup u
        ((time_le (E := E) (show 4 * n ≤ 4 * s + 0 by omega)).trans h6) (h7.trans (time_le h4))⟩
  have hl : (Oc (trimmed S rho hn (delays rho (goldilocksSleepyAdvert S).params.catchUp)
      (5 * E.ΔAC) 0)).onlyLeader n (rho.key (runProposer S rho hn (n + 1)))
        (proposal S rho hn ⟨P.root⟩) := by
    have e : (trimmed S rho hn (delays rho (goldilocksSleepyAdvert S).params.catchUp)
      (5 * E.ΔAC) 0).paper = _ := trim_paper
    change (trimmed S rho hn _ _ _).paper.OnlyLeader n _ _
    rw [e]
    exact only
  have hsub := voting_sub (c := delays rho (goldilocksSleepyAdvert S).params.catchUp) (η := 0) hc
    le_rfl h2h
  have hq' : 3 * (↑((today S rho (delays rho (goldilocksSleepyAdvert S).params.catchUp)
      (5 * E.ΔAC) 0).committee (n + 1)) : Set V).ncard ≤ 4 *
        (↑((today S rho (delays rho (goldilocksSleepyAdvert S).params.catchUp) (5 * E.ΔAC)
          0).voters (n + 1)) ∩ (↑((today S rho (delays rho
            (goldilocksSleepyAdvert S).params.catchUp) (5 * E.ΔAC) 0).committee (n + 1)) :
              Set V)).ncard := by
    rw [Set.ncard_coe_finset]
    refine le_trans ?_ (Nat.mul_le_mul_left 4 (Set.ncard_le_ncard hsub (Set.toFinite _)))
    rw [watched_eq, ← t2] at hq
    exact hq
  have hW : 4 * E.ΔAC ≤ 5 * E.ΔAC := by linarith
  have := Fintype.card_pos_iff.1 hn
  have runs := (Optimistic.quickNodesRun _ _ _ _ _ _ (trimmed S rho hn
    (delays rho (goldilocksSleepyAdvert S).params.catchUp) (5 * E.ΔAC) 0) _ _ _
    (params (E := E) S hn).two_le_k (params (E := E) S hn).two_le_c H.valid
      (trim_follows (engineFollows hc hW (.inl le_rfl))) (trim_assumed (assumed hc hW))
        (trim_backed (nodesBacked hc hF hW))).1
  obtain ⟨a1, a2⟩ := H.sure.shows_early runs.quick (H.settled R n (Nat.zero_le _) (by omega))
    (Nat.zero_le _) hl hq' (Or.inl (up n 6 le_rfl (by omega)))
      (Or.inl (up (n + 1) 2 (by omega) le_rfl)) (by omega) (H.settled R _ (Nat.zero_le _) le_rfl)
        R.reader_early (R.leads_early hc H.valid)
  have hle := (R.tip_early hc _).2 ⟨a1, a2⟩
  rw [p2, ← outputAt_end hc h0 (Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le) hzh hrd] at hle
  -- the block is on the chain that the user reads
  have hI : (Consensus.reads rho).endCut z ≤ rho.events.length := Nat.findGreatest_le _
  have hh : rho.point.HonestAt v (rho.cutTime ((Consensus.reads rho).endCut z)) :=
    fun hf => hrd.1 (rho.point.faultyAt_mono (cutTime_endCut_le S rho h0) hf)
  refine header_read hc hI hh hPh (fun hg => ?_) hle
  obtain ⟨y, i', τ, z', b', hy, hB⟩ := hPh
  obtain ⟨-, ht, hgen, -⟩ := Store.accepted_tree _ _ _ _ (reachable hc z' b' hy)
  have h1 := L.slot
  rw [ht.1 hB hgen hg] at h1
  exact absurd h1.symm (Nat.succ_ne_zero n)

/-- **The same with the stock quorum rule**, for every run without a forged signature or a hash
collision. -/
theorem early_inclusion_stock [S.Stock] (hv : rho.ExecutionValid) (hd : ¬ rho.HashCollision)
    (ho : S.optimistic = true) (h : Sleepy (goldilocksSleepyAdvert S) rho) {n : Nat}
    (hz : time E (4 * (n + 1)) ≤ rho.horizon)
    (led : Led S rho (delays rho (goldilocksSleepyAdvert S).params.catchUp) n)
    (hq : 3 * (committee rho (time E (4 * (n + 1)) + 2 * E.ΔAC)).card ≤
      4 * (Voting rho (time E (4 * (n + 1)))).ncard) :
    ∃ P ∈ held S rho hn, P.slot = n + 1 ∧
      (∀ x t, t + E.ΔAC ≤ time E (4 * (n + 1)) → rho.point.SubmittedToSome x t →
        x ∈ decodeTxs P.input) ∧
      ∀ v z, time E (4 * (n + 1)) + 2 * E.ΔAC ≤ z → z ≤ rho.horizon →
        rho.point.AwakeOnClosed v (time E (4 * n)) (time E (4 * (n + 1)) + 2 * E.ΔAC) →
          rho.point.Ready (delays rho (goldilocksSleepyAdvert S).params.catchUp) v z →
            headerOf _ P ∈ (chainTrace rho).readAt .confirmed v z :=
  have clean : Clean S rho true :=
    { valid := hv.toStructuralValid
      signed := hv.unforged
      digests := hd
      quorum := inferInstance
      optimistic := ho }
  early_inclusion clean.toFaithful (noneAlone_of_sleepy clean h) h hz led hq

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.early_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.early_inclusion

/-- info: 'Consensus.Layers.Slots.TodayRun.early_inclusion_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.early_inclusion_stock
end
