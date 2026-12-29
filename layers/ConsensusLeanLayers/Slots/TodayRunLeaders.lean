module
public import ConsensusLeanLayers.Slots.TodayRunCatchUp
public import ConsensusLeanLayers.Slots.TodayRunQuorum
public import ConsensusLeanLayers.Slots.TodayRunRecoveryLive
import ConsensusLeanLayers.Check.TodayCallsRun
import ConsensusLeanLayers.Slots.TodayProposes
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunVote
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.Reads
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Lemmas.Shape.Payload
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The leaders of a run of today's engine

* **No second block** (`sole`). Until one delay after a slot began, every block of the slot that an
  honest node accepts is the one that the slot's honest leader made.
* **So the leader is the only one** (`only_leader`), in the words of the chain: nobody else
  proposes, and no voter has received another proposal when it votes, early or not.
* **Its block has the transactions** (`brings_txs`): it holds all that the leader had, and what
  users gave to an honest node a delay before has reached the leader.

So a sole leader comes with all transactions every `X` slots (`brings`). Nothing here is about
recovery. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-- **An honest leader of slot `u`** and its block: it is still honest one delay later. -/
structure Leads (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (u k : Nat) (P : Blk (params (E := E) S hn)) : Prop where
  honest : runProposer S rho hn u ∈ honestKeysAt S rho (time E (4 * u + 1))
  proposes : (simTraceAt S rho hn).ProposesAt (runProposer S rho hn u) k P
  clock : (simTraceAt S rho hn).time k = time E (4 * u)
  slot : P.slot = u
  pos : 0 < u
  /-- It is up long enough to propose. -/
  ready : rho.point.Ready (catchUp rho) (rho.key (runProposer S rho hn u))
    (time E (4 * u))

variable {u k : Nat} {P : Blk (params (E := E) S hn)}

/-- **There is no other block of the slot** until one delay after the slot began. -/
private theorem sole (hc : Faithful S rho on) (h : Leads S rho hn u k P) {y : Fin (Fintype.card V)}
    {q : Nat} {B : Blk (params (E := E) S hn)} (hB : (simTraceAt S rho hn).AcceptAt y q B)
    (hq : (simTraceAt S rho hn).time q ≤ time E (4 * u + 1)) (hs : B.slot = u) : B = P := by
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  have hnc := noCollRun_simTraceAt S rho hn hc.valid hc.digests
  have ht : (par E S hn).ts u + (par E S hn).Δ = time E (4 * u + 1) := by
    have := ts_time (E := E) S hn u 1
    rwa [Nat.cast_one, one_mul] at this
  obtain ⟨ℓ, hℓ, hcall, hqt⟩ := accept_next hc hB
  have hy := simTraceAt_call_honest S rho hn hc.valid hℓ
  have hℓ' := Compose.projAC_callAt.2 hℓ
  have hca := (Trace.upTo_callAt (simTraceAt S rho hn).projAC).mpr ⟨le_rfl, hℓ'⟩
  refine Healing.Growing.proposal_frame_unique_at hrun hnc (ht ▸ h.honest) rfl h.proposes h.slot
    h.pos hy hℓ' (by rw [ht, hqt]; exact hq) ?_ hs
  exact (AC.accept_new _ ((Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo
    (hrun.time_nonneg (q + 1))).localRun hy ⟨ℓ, hca, hcall⟩).1 ℓ hca

/-- Who proposes in the slot is the leader, with its block. -/
private theorem proposed_eq (hc : Faithful S rho on) (h : Leads S rho hn u k P) (c W η : Time)
    {x : V × Today.Message S E} (hx : x ∈ (today S rho c W η).proposed u) :
    x.1 = rho.key (runProposer S rho hn u) ∧ P ∈ held S rho hn ∧
      ∀ b, (today S rho c W η).brings x.2 b ↔ b = P.root := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  obtain ⟨hsel, hh, hrel, _, τ, par, B, hslot, hd⟩ := hx
  have e : rho.ownKey x.1 = runProposer S rho hn u :=
    Finset.mem_singleton.1 (selValid_proposer S rho hn hv.selValid u ▸ hsel)
  obtain ⟨-, -, q, ha, hq⟩ := released_accepted S rho hn hv hrel hd
  obtain rfl := sole hc h ha (hq.trans_le (time_le (E := E) (Nat.le_succ (4 * u)))) hslot
  refine ⟨by rw [← e]; exact (rho.key.apply_symm_apply x.1).symm, ?_, fun b => ⟨?_, ?_⟩⟩
  · unfold held
    rw [← blocks_eq S rho hn hv]
    exact ⟨x.1, _, time_nonneg (E := E) _, hh, (accepted_tree S rho hn hv hh ha hq.le).2⟩
  · rintro ⟨_, k', τ', par', B', hb, hd'⟩
    obtain ⟨-, -, -, rfl⟩ : k' = _ ∧ τ' = _ ∧ par' = _ ∧ B' = B := by
      simpa using hd'.symm.trans hd
    exact hb.symm
  · rintro rfl
    exact ⟨hn, _, τ, par, B, rfl, hd⟩

/-- **It has exactly the transactions that a ready node had** when the slot began. -/
theorem Leads.txs (hc : Faithful S rho on) (h : Leads S rho hn u k P)
    (hz : time E (4 * u) ≤ rho.horizon) :
    ∃ p, rho.point.Ready (catchUp rho) (rho.key p) (time E (4 * u)) ∧
      decodeTxs P.input = Model.mempool rho.inbox (rho.key p) (time E (4 * u)) := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hp := hrun.antitone (time_le (E := E) (Nat.le_succ (4 * u))) h.honest
  obtain ⟨p, hready, hprop⟩ := Obligations.Growing.ready_proposal_at S rho hn hv
    (c := catchUp rho) (h := 0) hz (P := P) ⟨_, k, ⟨hp, fun τ h1 h2 =>
      (simTraceAt_awake_bounds S rho hn _ _).2 ⟨h.ready.2 τ h1 h2, (le_max_left 0 _).trans h1,
        h2.trans hz⟩⟩, by rwa [add_zero], h.proposes, h.clock⟩
  have hin : P.input = _ := honestProposal_payload hv hprop
  exact ⟨p, hready, by rw [hin, decode_encodeTxs]⟩

/-- **The leader is the only one**, for the chain. -/
private theorem only_leader [Ordered S rho hn] {c W η : Time} {n : Nat} (hc : Faithful S rho on)
    (hV : (text S rho hn).Valid (counts S rho hn)) (h : Leads S rho hn (n + 1) k P)
    (hex : ∃ m, (rho.key (runProposer S rho hn (n + 1)), m) ∈
      (today S rho c W η).proposed (n + 1)) :
    (run S rho hn c W η on).outcome.onlyLeader n (rho.key (runProposer S rho hn (n + 1)))
      (proposal S rho hn ⟨P.root⟩) := by
  constructor
  · ext ⟨q, Q⟩
    constructor
    · rintro ⟨m, b, hm, hb, hQ⟩
      obtain ⟨h1, -, h2⟩ := proposed_eq hc h c W η hm
      obtain rfl := (h2 b).1 hb
      exact Prod.ext h1 hQ
    · intro e
      cases e
      obtain ⟨m, hm⟩ := hex
      exact ⟨m, P.root, hm, ((proposed_eq hc h c W η hm).2.2 _).2 rfl, rfl⟩
  · rintro v - Q ⟨b, ⟨hb, -, hs⟩, rfl⟩
    have hf := (TodayCalls.voting_fine (r := run S rho hn c W η on) v n).came b hb
    rcases hf with ⟨ht, rfl | ⟨t, e, hstep⟩⟩
    · exact absurd (hV.genesis.2.symm.trans hs) (Nat.succ_ne_zero n).symm
    obtain ⟨B, q, hB, hBb, hq⟩ := block_accepted hstep
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = b := Name.ext hBb
    have hBh : B ∈ held S rho hn := by
      have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
      have hh := (call_up S rho hn hv ⟨_, hB⟩).1
      unfold held
      rw [← blocks_eq S rho hn hv]
      exact ⟨v, _, simTraceAt_time_nonneg S rho hn hc.valid q, hh,
        (accepted_tree S rho hn hv hh hB le_rfl).2⟩
    rw [sole hc h hB (hq.trans (time_le (by omega))) ((proposal_eq hc hBh).1.symm.trans hs)]
    rfl

/-- **The leader's block holds the transactions** that users gave to an honest node a delay before
or earlier, if the network delivers. -/
theorem brings_txs (hc : Faithful S rho on) (h : Leads S rho hn u k P) {gst t : Time}
    (hs : rho.log.PSync rho.point gst) (ht : t + E.ΔAC ≤ time E (4 * u))
    (hg : gst + E.ΔAC ≤ time E (4 * u)) (hz : time E (4 * u) ≤ rho.horizon)
    {x : Tx} (hx : rho.point.SubmittedToSome x t) : x ∈ decodeTxs P.input := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hΔ := E.ΔAC_pos
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hp := hrun.antitone (time_le (E := E) (Nat.le_succ (4 * u))) h.honest
  obtain ⟨p, hready, hprop⟩ := Obligations.Growing.ready_proposal_at S rho hn hv (c := E.ΔAC)
    (h := 0) hz (P := P) ⟨_, k, ⟨hp, fun τ h1 h2 => (simTraceAt_awake_bounds S rho hn _ _).2
      ⟨h.ready.2 τ (max_le ((le_max_left 0 _).trans h1)
        (by linarith [(le_max_right 0 (time E (4 * u) - E.ΔAC - 1)).trans h1,
          catchUp_ge (rho := rho)])) h2,
          (le_max_left 0 _).trans h1, h2.trans hz⟩⟩, by rwa [add_zero], h.proposes, h.clock⟩
  have hin : P.input = _ := honestProposal_payload hv hprop
  rw [hin, decode_encodeTxs]
  obtain ⟨u', τ₀, h0, h1, hu', haw', hx⟩ := hx
  obtain ⟨a, ha⟩ : ∃ a, a = time E (4 * u) - E.ΔAC := ⟨_, rfl⟩
  have hdl : max a gst + E.ΔAC - 1 = time E (4 * u) - 1 := by
    rw [max_eq_left (by linarith), ha]
    ring
  have held := hs.txs u' x τ₀ h0 hu' haw' hx (rho.key p) a (by linarith)
  change _ → _ → _ → rho.point.AwakeOnClosed _ _ (max a gst + E.ΔAC - 1) →
    CommLog.TxHeld _ _ _ (max a gst + E.ΔAC - 1) at held
  have hz' : max a gst + E.ΔAC - 1 ≤ rho.horizon := by
    rw [hdl]
    linarith
  have held := held hz' hz' (fun hf => hready.1 (rho.faultyAt_mono (by
      change max a gst + E.ΔAC - 1 ≤ _
      rw [hdl]
      linarith) hf)) fun τ h2 h3 => hready.2 τ
    (max_le (by have := time_nonneg (E := E) (4 * u); linarith) (by linarith)) (by
      rw [hdl] at h3
      linarith)
  rw [hdl] at held
  exact rho.txHeld_mem_mempool held (by linarith)

/-- So its block has all transactions that users gave to an honest node a delay before. -/
theorem Leads.holds [Ordered S rho hn] (hc : Faithful S rho on) (h : Leads S rho hn u k P)
    (hP : P ∈ held S rho hn) {gst t : Time} (hs : rho.log.PSync rho.point gst)
    (ht : t + E.ΔAC ≤ time E (4 * u)) (hg : gst + E.ΔAC ≤ time E (4 * u))
    (hz : time E (4 * u) ≤ rho.horizon) (x : Tx) (hx : rho.point.SubmittedToSome x t) :
    HoldsTx S rho hn ⟨P.root⟩ x :=
  ⟨_, P, .inl rfl, ⟨hP, rfl⟩, brings_txs hc h hs ht hg hz hx⟩

omit [DecidableEq V] in
theorem slotTime_time (S : Setup) (u : Nat) :
    (goldilocks S (pubOf E)).skel.grid.slotTime u = time E (4 * u) := by
  change (u : Time) * (4 * E.ΔAC) = ((4 * u : Nat) : Time) * E.ΔAC
  push_cast
  ring

/-- **Whoever is selected for slot `n + 1` is honest and ready** when it starts, and honest a delay
later. -/
def Led (S : Setup) (rho : Run (compiled (goldilocks S)) E) (c : Time) (n : Nat) : Prop :=
  HonestReadyIn rho.point rho.key (fun s => rho.sel (.proposer s)) (n + 1) c
    (time E (4 * (n + 1))) (((1 : Nat) : Time) * E.ΔAC)

omit [DecidableEq V] in
theorem led_iff_ready {c : Time} {n : Nat} : Led S rho c n ↔
    HonestReadyIn rho.point rho.key (fun s => rho.sel (.proposer s)) (n + 1) c
      (time E (4 * (n + 1))) (((1 : Nat) : Time) * E.ΔAC) := Iff.rfl

omit [DecidableEq V] in
/-- **The leaders of today's progress condition**, in slots: a pattern starts in the next slots
after a time, as many as its gap. -/
theorem leaders_come {K : Advert} {cap : Capability} {i : K.Idx} {X : Nat}
    {start z : Time} (h : LedOn (shapeLeaders S) K rho cap i start z)
    (hz : z ≤ rho.horizon) {t : Time} (h0 : max start 0 ≤ t)
    (ht : t + ((K.progress cap i).len : Time) * (4 * E.ΔAC) ≤ z)
    (gap : ((K.progress cap i).gap : Nat) = X := by rfl)
    (hold : (K.progress cap i).hold = 1 := by rfl) :
    ∃ n, t < time E (4 * (n + 1)) ∧ time E (4 * (n + 1)) ≤
      t + (X : Time) * (4 * E.ΔAC) ∧
      ∀ j ∈ (K.progress cap i).pattern.offsets,
        Led S rho (delays rho K.params.catchUp) (n + j) := by
  classical
  have hrec : PatternRecurrence rho.point rho.key (fun s => rho.sel (.proposer s))
      (goldilocks S (pubOf E)).skel.grid (K.progress cap i)
        (delays rho K.params.catchUp) start z := by
    have h := h
    unfold LedOn at h
    rw [shapeLeaders_role, shapeLeaders_grid] at h
    exact h
  obtain ⟨u, h1, h2, h3⟩ := hrec t h0 ht (ht.trans hz)
  rw [slotTime_time] at h1 h2
  rw [gap] at h2
  obtain ⟨n, rfl⟩ : ∃ n, u = n + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    have := (le_max_right start 0).trans_lt (h0.trans_lt h1)
    simp [time] at this)
  refine ⟨n, h1, h2, fun j hj => ?_⟩
  have h3 := h3 j hj
  rw [slotTime_time, show n + 1 + j = n + j + 1 from Nat.add_right_comm n 1 j, hold] at h3
  exact h3

/-- **An honest leader that is ready proposes a block.** -/
theorem leads_block (hc : Faithful S rho on) {n : Nat} (hz : time E (4 * (n + 1)) ≤ rho.horizon)
    (h : Led S rho (delays rho (goldilocksSleepyAdvert S).params.catchUp) n) :
    ∃ k P, Leads S rho hn (n + 1) k P := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hΔ := E.ΔAC_pos
  have hts : (par E S hn).ts (n + 1 : Nat) = time E (4 * (n + 1)) := by
    have := ts_time (E := E) S hn (n + 1) 0
    rwa [Nat.cast_zero, zero_mul, add_zero, add_zero] at this
  have h1 := h
  unfold Led at h1
  rw [← slotTime_time S (n + 1)] at h1
  obtain ⟨k, P, hp, hP, hk, hPs, -⟩ := Obligations.Growing.duty_proposal_at S V ⟨E, rho⟩ hn hv
    hc.digests (by
      change 12 * E.ΔAC - 1 ≤ catchUp rho
      linarith [catchUp_ge (rho := rho)]) n.succ_pos (hts.trans_le hz) h1
  have h6 : (par E S hn).ts (n + 1 : Nat) + ((1 : Nat) : Time) * E.ΔAC =
      time E (4 * (n + 1) + 1) := by
    have := ts_time (E := E) S hn (n + 1) 1
    rw [Nat.cast_one] at this ⊢
    exact this
  have hr := (h.2 (runProposer S rho hn (n + 1)) (by
    change _ ∈ rho.sel (ShapeRole.proposer (n + 1))
    rw [selValid_proposer S rho hn hv.selValid]
    exact Finset.mem_singleton_self _)).1
  exact ⟨k, P, h6 ▸ hp, hP, hk.trans hts, hPs, n.succ_pos, hr⟩

/-- **It is the only leader of the slot**, and its block is one of the run. -/
theorem Leads.only [Ordered S rho hn] {W η : Time} {n : Nat} (hc : Faithful S rho on)
    (hV : (text S rho hn).Valid (counts S rho hn)) (hz : time E (4 * (n + 1)) ≤ rho.horizon)
    (L : Leads S rho hn (n + 1) k P) :
    (run S rho hn (delays rho (goldilocksSleepyAdvert S).params.catchUp) W η
      on).outcome.onlyLeader n (rho.key (runProposer S rho hn (n + 1)))
        (proposal S rho hn ⟨P.root⟩) ∧ P ∈ held S rho hn := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hΔ := E.ΔAC_pos
  obtain ⟨m, hm⟩ := todayProposes V E S rho
    (delays rho (goldilocksSleepyAdvert S).params.catchUp) W η
    hc.valid hc.signed hc.digests (by
      change 4 * E.ΔAC ≤ catchUp rho
      linarith [catchUp_ge (rho := rho)])
    (n + 1) n.succ_pos hz (rho.key (runProposer S rho hn (n + 1))) (by
      change rho.ownKey (rho.key _) ∈ rho.sel (ShapeRole.proposer (n + 1))
      rw [show rho.ownKey (rho.key _) = _ from rho.key.symm_apply_apply _,
        selValid_proposer S rho hn hv.selValid]
      exact Finset.mem_singleton_self _) L.ready
  exact ⟨only_leader hc hV L ⟨m, hm⟩, (proposed_eq hc L _ W η hm).2.1⟩

/-- **An honest leader that is ready is the only one**, and its block has all transactions that
users gave to an honest node a delay before. -/
theorem leads_at [Ordered S rho hn] {gst W η : Time} {n : Nat}
    (hc : Faithful S rho on) (hV : (text S rho hn).Valid (counts S rho hn))
    (hs : rho.log.PSync rho.point gst)
    (hg : gst + E.ΔAC ≤ time E (4 * (n + 1))) (hz : time E (4 * (n + 1)) ≤ rho.horizon)
    (h : Led S rho (delays rho (goldilocksSleepyAdvert S).params.catchUp) n) :
    ∃ p Q, (run S rho hn (delays rho (goldilocksSleepyAdvert S).params.catchUp) W η
        on).outcome.onlyLeader n p Q ∧ (text S rho hn).slot Q.block = n + 1 ∧
      ∀ x t, t + E.ΔAC ≤ time E (4 * (n + 1)) → rho.point.SubmittedToSome x t →
        HoldsTx S rho hn Q.block x := by
  obtain ⟨k, P, L⟩ := leads_block (hn := hn) hc hz h
  obtain ⟨only, hPh⟩ := L.only (W := W) (η := η) hc hV hz
  obtain ⟨p1, p2, -⟩ := proposal_eq hc hPh
  refine ⟨_, _, only, ?_, fun x t ht hx => ?_⟩
  · rw [p2, p1, L.slot]
  · rw [p2]
    exact ⟨_, P, .inl rfl, ⟨hPh, rfl⟩, brings_txs hc L hs ht hg hz hx⟩

/-- **Every `X` slots a sole leader brings all transactions.** Take any time `t` from the start of
slot `a` on. One of the `X` slots that start at `t + ΔAC` or later has a sole leader whose block
holds what users gave until `t`. This is so as long as leaders come, until time `z`. -/
@[expose] def Brings (S : Setup) (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    [Ordered S rho hn] (c W η : Time) (a X : Nat) (z : Time)
    (on : Bool := false) : Prop :=
  ∀ t, time E (4 * a) ≤ t → t + E.ΔAC + (X : Time) * (4 * E.ΔAC) ≤ z →
    ∃ n p Q, a ≤ n ∧ t + E.ΔAC ≤ time E (4 * (n + 1)) ∧
      time E (4 * (n + 1)) < t + E.ΔAC + (X : Time) * (4 * E.ΔAC) ∧
      (run S rho hn c W η on).outcome.onlyLeader n p Q ∧ (text S rho hn).slot Q.block = n + 1 ∧
        ∀ x, rho.point.SubmittedToSome x t → HoldsTx S rho hn Q.block x

/-- The same counted from the start of a slot `s`: the leader comes in one of the next `X` slots. -/
theorem Brings.next [Ordered S rho hn] {c W η z : Time} {a X : Nat}
    (B : Brings S rho hn c W η a X z on) {s : Nat} (hs : a ≤ s)
    (hz : time E (4 * (s + X) + 1) ≤ z) : ∃ n p Q, s ≤ n ∧ n < s + X ∧
      (run S rho hn c W η on).outcome.onlyLeader n p Q ∧ (text S rho hn).slot Q.block = n + 1 ∧
        ∀ x, rho.point.SubmittedToSome x (time E (4 * s)) → HoldsTx S rho hn Q.block x := by
  have e : time E (4 * s) + E.ΔAC + (X : Time) * (4 * E.ΔAC) = time E (4 * (s + X) + 1) := by
    unfold time
    push_cast
    ring
  obtain ⟨n, p, Q, -, h1, h2, h3⟩ := B (time E (4 * s)) (time_le (by omega)) (e.trans_le hz)
  rw [e] at h2
  rw [← time_succ] at h1
  have h1 := time_lt (h1.trans_lt (time_lt_succ _))
  have h2 := time_lt h2
  exact ⟨n, p, Q, by omega, by omega, h3⟩

/-- **This is so in every run that is synchronous** from slot `a` on: the leader is the only one. -/
theorem brings [Ordered S rho hn] {X : ℕ+}
    {gst start W η z : Time} {a : Nat} (hc : Faithful S rho on)
    (hV : (text S rho hn).Valid (counts S rho hn))
    (hs : rho.log.PSync rho.point gst) (hg : gst ≤ time E (4 * a))
    (hled : LedOn (shapeLeaders S) (goldilocksSleepyAdvert S) rho .available X start z)
    (hst : start ≤ time E (4 * a)) (hzh : z ≤ rho.horizon) :
    Brings S rho hn (delays rho (goldilocksSleepyAdvert S).params.catchUp) W η a (X : Nat) z
      on := by
  intro t hat hz
  have hΔ : 1 ≤ E.ΔAC := E.ΔAC_pos
  have h0 := time_nonneg (E := E) (4 * a)
  -- times are whole numbers, so a slot after `t + ΔAC - 1` starts at `t + ΔAC` or later
  obtain ⟨n, h1, h2, h3⟩ := leaders_come (X := (X : Nat)) hled hzh (t := t + E.ΔAC - 1)
    (max_le (by linarith) (by linarith)) (by
      change _ + ((X : Nat) : Time) * (4 * E.ΔAC) ≤ z
      linarith)
  replace h1 : t + E.ΔAC ≤ time E (4 * (n + 1)) := Int.sub_one_lt_iff.1 h1
  have han := time_lt ((by linarith : time E (4 * a) < time E (4 * (n + 1))))
  obtain ⟨p, Q, h6, h7, h8⟩ := leads_at (hn := hn) (W := W) (η := η) hc hV hs
    (by linarith) (by linarith) (h3 0 (List.mem_singleton_self 0))
  exact ⟨n, p, Q, by omega, h1, by linarith, h6, h7, fun x => h8 x _ h1⟩

end Consensus.Layers.Slots.TodayRun
end
