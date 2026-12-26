module
public import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryLive
import ConsensusLeanTest.Layers.Check.TodayCallsRun
import ConsensusLeanTest.Layers.Slots.TodayProposes
import ConsensusLeanTest.Layers.Slots.TodayRunEngine
import ConsensusLeanTest.Layers.Slots.TodayRunGood
import ConsensusLeanTest.Layers.Slots.TodayRunRecoveryProof
import ConsensusLeanTest.Layers.Slots.TodayRunVote
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.Reads
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Lemmas.Shape.Payload
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Transactions get in once today's engine has recovered: the proof

* **No second block** (`sole`). Until one delay after a slot began, every block of the slot that an
  honest node accepts is the one that the slot's honest leader made.
* **So the leader is the only one** (`only_leader`), in the words of the chain: nobody else
  proposes, and no voter has received another proposal when it votes, early or not.
* **Its block has the transactions** (`brings_txs`): it holds all that the leader had, and what
  users gave to an honest node a delay before has reached the leader.

`Recovered.live` then says that every node that is awake confirms the block. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-- **An honest leader of slot `u`** and its block: it is still honest one delay later. -/
private structure Leads (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (u k : Nat) (P : Blk (params (E := E) S hn)) : Prop where
  honest : runProposer S rho hn u ∈ honestKeysAt S rho (time E (4 * u + 1))
  proposes : (simTraceAt S rho hn).ProposesAt (runProposer S rho hn u) k P
  time : (simTraceAt S rho hn).time k = TodayRun.time E (4 * u)
  slot : P.slot = u
  pos : 0 < u

variable {u k : Nat} {P : Blk (params (E := E) S hn)}

/-- **There is no other block of the slot** until one delay after the slot began. -/
private theorem sole (hc : Clean S rho) (h : Leads S rho hn u k P) {y : Fin (Fintype.card V)}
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
private theorem proposed_eq (hc : Clean S rho) (h : Leads S rho hn u k P) (c W η : Time)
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

/-- **The leader is the only one**, for the chain. -/
private theorem only_leader [Ordered S rho hn] {c W η : Time} {n : Nat} (hc : Clean S rho)
    (hV : (text S rho hn).Valid) (h : Leads S rho hn (n + 1) k P)
    (hex : ∃ m, (rho.key (runProposer S rho hn (n + 1)), m) ∈
      (today S rho c W η).proposed (n + 1)) :
    (run S rho hn c W η).outcome.onlyLeader n (rho.key (runProposer S rho hn (n + 1)))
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
    have hf := (TodayCalls.voting_fine (r := run S rho hn c W η) v n).came b hb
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
or earlier, if the network delivers and the leader is awake for so long. -/
private theorem brings_txs (hc : Clean S rho) (h : Leads S rho hn u k P) {gst t : Time}
    (hs : rho.log.PSync rho.point gst) (ht : t + E.ΔAC ≤ time E (4 * u))
    (hg : gst + E.ΔAC ≤ time E (4 * u)) (hz : time E (4 * u) ≤ rho.horizon)
    (haw : ∀ τ, time E (4 * u) - E.ΔAC - 1 ≤ τ → τ ≤ time E (4 * u) →
      E.awake (rho.key (runProposer S rho hn u)) τ = true)
    {x : Tx} (hx : rho.point.SubmittedToSome x t) : x ∈ decodeTxs P.input := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hΔ := E.ΔAC_pos
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hp := hrun.antitone (time_le (E := E) (Nat.le_succ (4 * u))) h.honest
  obtain ⟨p, hready, hprop⟩ := Obligations.Growing.ready_proposal_at S rho hn hv (c := E.ΔAC)
    (h := 0) hz (P := P) ⟨_, k, ⟨hp, fun τ h1 h2 => (simTraceAt_awake_bounds S rho hn _ _).2
      ⟨haw τ ((le_max_right 0 _).trans h1) h2, (le_max_left 0 _).trans h1, h2.trans hz⟩⟩,
        by rwa [add_zero], h.proposes, h.time⟩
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

/-- **An honest leader comes in every `X` slots.** -/
private theorem leader_comes (hc : Clean S rho) {A : ContractAssumptions S}
    {X : (goldilocksAdvert A).Idx} {gst z : Time} {s : Nat}
    (hled : LedOn (shapeLeaders S) (goldilocksAdvert A) rho .available X
      (readyFrom (goldilocksAdvert A) rho gst) z)
    (hzh : z ≤ rho.horizon) (h0 : 0 ≤ readyFrom (goldilocksAdvert A) rho gst)
    (hs : readyFrom (goldilocksAdvert A) rho gst ≤ time E (4 * s))
    (hz : time E (4 * (s + (X.1 : Nat))) ≤ z) :
    ∃ n, s ≤ n ∧ n < s + (X.1 : Nat) ∧ ∃ k P, Leads S rho hn (n + 1) k P := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hprog : (Sys (goldilocks S) V).prog (shapeProgress (goldilocks S) V) (Obligations.K S A)
      .available X (readyFrom (goldilocksAdvert A) rho gst) z ⟨E, rho⟩ := by
    have hp : (Sys (goldilocks S) V).prog ((shapeLeaders S).progress V) (Obligations.K S A)
      .available X (readyFrom (goldilocksAdvert A) rho gst) z ⟨E, rho⟩ := hled
    rwa [shapeLeaders_progress] at hp
  have hts (u : Nat) : (par E S hn).ts u = time E (4 * u) := by
    have := ts_time (E := E) S hn u 0
    rwa [Nat.cast_zero, zero_mul, add_zero, add_zero] at this
  have h4 : time E (4 * (s + 1)) = time E (4 * s) + 4 * E.ΔAC := by
    unfold time
    push_cast
    ring
  obtain ⟨x, h1, h2, k, P, hp, hP, hk, hPs⟩ :=
    Obligations.Growing.healthy_preparation_gap_at S A V ⟨E, rho⟩ hn hv hc.digests (.inl rfl) hzh
      hprog (s₀ := s + 1) (N := s + (X.1 : Nat)) (by
        change max _ 0 + 4 * E.ΔAC ≤ (par E S hn).ts (s + 1 : Nat)
        rw [max_eq_left h0, hts, h4]
        linarith) ((hts _).trans_le hz) (s + 1) le_rfl (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
  have h5 : (par E S hn).ts (n + 1 : Nat) + (par E S hn).Δ = time E (4 * (n + 1) + 1) := by
    have := ts_time (E := E) S hn (n + 1) 1
    rwa [Nat.cast_one, one_mul] at this
  exact ⟨n, by omega, by omega, k, P, h5 ▸ hp, hP, hk.trans (hts _), hPs, n.succ_pos⟩

/-- **In every `X` slots a new block brings all transactions**, from the slot on in which the chain
has recovered: its leader is the only one, so all nodes confirm it from its own slot on. The leaders
need to come only until time `z`. -/
theorem new_block [Ordered S rho hn] {A : ContractAssumptions S} {X : (goldilocksAdvert A).Idx}
    {gst W z : Time} {s₀ a s : Nat} (hc : Clean S rho) (hW : 4 * E.ΔAC ≤ W)
    (h : LedRun S rho A X gst s₀) (hled : LedOn (shapeLeaders S) (goldilocksAdvert A) rho
      .available X (readyFrom (goldilocksAdvert A) rho gst) z) (hzh : z ≤ rho.horizon)
    (hs₀ : s₀ ≤ a)
    (hrec : (healthyRun S rho hn A W).Recovered a)
    (hgood : ∀ s ≥ a, time E (4 * s + 6) ≤ rho.horizon →
      (healthyRun S rho hn A W).outcome.good s) (hs : a ≤ s)
    (hzs : time E (4 * (s + (X.1 : Nat))) ≤ z)
    (hz : time E (4 * (s + (X.1 : Nat)) + 1) ≤ rho.horizon) :
    ∃ b, s < (text S rho hn).slot b ∧ (text S rho hn).slot b ≤ s + (X.1 : Nat) ∧
      (∀ x, rho.point.SubmittedToSome x (time E (4 * s)) → HoldsTx S rho hn b x) ∧
        ∀ n ≥ (text S rho hn).slot b, time E (4 * n + 6) ≤ rho.horizon →
          ∀ v ∈ (healthyRun S rho hn A W).outcome.awake n,
            (healthyRun S rho hn A W).outcome.confirms v n b := by
  have hΔ := E.ΔAC_pos
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  obtain ⟨_, hV, -, -⟩ := engineRuns (S := S) (rho := rho) (hn := hn)
    (delays rho (goldilocksAdvert A).params.catchUp) W 0 hc hW (.inl le_rfl)
  have hr : max gst 0 + 19 * E.ΔAC + 1 ≤ time E (4 * s) :=
    h.ready.trans (time_le (by omega))
  have hg0 := le_max_right gst 0
  have hg1 := le_max_left gst 0
  obtain ⟨n, h1, h2, k, P, hP⟩ := leader_comes (hn := hn) hc hled hzh
    (by change 0 ≤ max gst 0 + 19 * E.ΔAC + 1; linarith) hr hzs
  have hsn : time E (4 * s) + E.ΔAC ≤ time E (4 * (n + 1)) := by
    rw [← time_succ]
    exact time_le (by omega)
  have hzn : time E (4 * (n + 1) + 1) ≤ rho.horizon := (time_le (by omega)).trans hz
  have hzn' : time E (4 * (n + 1)) ≤ rho.horizon := (time_le (by omega)).trans hz
  -- the leader is honest and awake
  have hh : rho.point.HonestAt (rho.key (runProposer S rho hn (n + 1))) (time E (4 * (n + 1))) := by
    have := (simTraceAt_goldilocksRun S rho hn hv).antitone
      (time_le (E := E) (Nat.le_succ (4 * (n + 1)))) hP.honest
    rwa [mem_honestKeysAt_iff, min_eq_left hzn'] at this
  have haw : ∀ τ, max gst 0 ≤ τ → τ ≤ time E (4 * (n + 1)) →
      E.awake (rho.key (runProposer S rho hn (n + 1))) τ = true := fun τ h3 h4 =>
    h.healthy.2.1.2 _ τ h3 (h4.trans hzn') fun hf => hh (rho.point.faultyAt_mono h4 hf)
  obtain ⟨m, hm⟩ := todayProposes V E S rho (delays rho (goldilocksAdvert A).params.catchUp) W 0
    hc.valid hc.signed hc.digests (by
      change 4 * E.ΔAC ≤ ((19 : Nat) : Time) * E.ΔAC
      push_cast
      linarith) (n + 1) n.succ_pos hzn' (rho.key (runProposer S rho hn (n + 1))) (by
      change rho.ownKey (rho.key _) ∈ rho.sel (ShapeRole.proposer (n + 1))
      rw [show rho.ownKey (rho.key _) = _ from rho.key.symm_apply_apply _,
        selValid_proposer S rho hn hv.selValid]
      exact Finset.mem_singleton_self _) ⟨hh, fun τ h3 h4 => haw τ (by
        have h3 := (le_max_right _ _).trans h3
        change time E (4 * (n + 1)) - ((19 : Nat) : Time) * E.ΔAC - 1 ≤ τ at h3
        push_cast at h3
        linarith) h4⟩
  have hPh := (proposed_eq hc hP _ W 0 hm).2.1
  obtain ⟨p1, p2, -⟩ := proposal_eq hc hPh
  refine ⟨⟨P.root⟩, ?_, ?_, fun x hx => ⟨_, P, .inl rfl, ⟨hPh, rfl⟩,
    brings_txs hc hP h.healthy.1 hsn (by linarith) hzn' (fun τ h3 h4 => haw τ (by linarith) h4)
      hx⟩, fun n' h3 h4 v hv' => ?_⟩
  · rw [p1, hP.slot]
    omega
  · rw [p1, hP.slot]
    omega
  rw [p1, hP.slot] at h3
  have hgood' : ∀ {i j}, a ≤ i → j ≤ n' → (healthyRun S rho hn A W).outcome.GoodFrom i j :=
    fun h5 h6 i' h7 h8 => hgood i' (h5.trans h7) ((time_le (by omega)).trans h4)
  have key := hrec.live n _ _ ⟨hgood' le_rfl (by omega), by omega, .inr (by omega)⟩
    (only_leader hc hV hP ⟨m, hm⟩) trivial n' (by omega) (hgood' (by omega) le_rfl) v hv'
  rwa [p2] at key

/-- **After recovery transactions get in within a bounded time.** -/
theorem engineLive : EngineLive S rho hn := by
  intro A X gst W s₀ hc hW h hled
  obtain ⟨o, a, hs₀, ha, hrec, hgood⟩ := recovers_from (hn := hn) hc hW h
  refine ⟨o, a, ha, hrec, fun s hs hz => ?_⟩
  obtain ⟨b, h1, h2, h3, h4⟩ := new_block hc hW h hled le_rfl hs₀ hrec hgood hs
    ((time_le (by omega)).trans hz) ((time_le (by omega)).trans hz)
  exact ⟨b, h1, h2, h3, fun n hn => h4 n (h2.trans hn)⟩

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineLive
end
