module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Service
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeBase
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Retention
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Core
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SentForward
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Network transport under growing faults: service after GST

The partial-synchrony (`PSync g`) service of the canonical growing trace, with senders honest at
their event and recipients honest at their call:

* `received_forward_stamp_le_of_stamp_at`: a received wrapper of a signer honest at its stamp is
  stamped no later than the receipt;
* `held_forward_blockCall_before_at`, `block_service_psync_at`: block service;
* `message_service_psync_at`: message service;
* `postStopService_of_psync_at`: message service with acceptance relay at the effective
  `max(source, GST)` deadline;
* `resetService_of_psync_upTo`: the reset service of a healthy run;
* `catchRun_of_psync_at`: old acceptances catch up by the first `2Δ` snapshot after GST. -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation
open Shape Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E)

/-- A received forwarding wrapper of a signer honest at its stamp carries a stamp no later than
the receipt: were the receipt earlier, the signer would be honest at it. -/
theorem received_forward_stamp_le_of_stamp_at (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) {i : Nat} {v : V}
    {receipt o : Wire (Fintype.card V) S.vote} {x : Fin (Fintype.card V)} {t u : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (Model.pubOf E) hn)}
    (he : rho.events[i]? = some (.deliver v receipt u))
    (hc : Model.Obj.Contains receipt o) (hx : rho.key x ∉ rho.faultyAt t)
    (hd : decodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B)) : t ≤ u := by
  by_contra h
  have hut : u ≤ t := (lt_of_not_ge h).le
  exact h (received_forward_stamp_le_at S rho hn hv he hc
    (fun hf => hx (rho.faultyAt_mono hut hf)) hd)

/-- A fast publication of an uncompromised origin is held by a recipient honest at its call
strictly before that call's deadline. -/
private theorem publication_held_before_deadline_at (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) {g : Time} (hnet : rho.log.PSync rho.point g)
    {x y : Fin (Fintype.card V)} {j : Nat} {τ : Time} {o : Wire (Fintype.card V) S.vote}
    (hrel : rho.releases (rho.key x) o τ) (hx : rho.key x ∉ rho.faultyAt τ)
    (hrow : ¬ rho.log.slow o) (hτ : 0 ≤ τ)
    (hy : y ∈ honestKeysAt S rho ((simTraceAt S rho hn).time j))
    (hj : (simTraceAt S rho hn).IsCall y j) (hb : (simTraceAt S rho hn).time j ≤ rho.horizon)
    (hd : (simTraceAt S rho hn).deadline y j (max τ g) (S.params (Model.pubOf E) hn).Δ ≤
      (simTraceAt S rho hn).time j) :
    ∃ d, rho.log.Held rho.point (rho.key y) o d ∧
      d < (simTraceAt S rho hn).deadline y j (max τ g) (S.params (Model.pubOf E) hn).Δ := by
  rw [network_trace_eq S rho hn] at hy hj hb hd ⊢
  rw [network_honestKeysAt_eq] at hy
  exact NodeAsChainShape.CanonicalTrace.publication_held_before_psync
    (network_localRun S rho hn hv) le_rfl hnet hrel hx hrow hy hj hτ (hd.trans hb) hd

/-- Holdings of a decoded wrapper of a signer honest at its stamp give a block call after the
stamp. Local publication uses the actual acceptance; receipt uses recursive block processing. -/
theorem held_forward_blockCall_before_at {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    {y x : Fin (Fintype.card V)} {j : Nat} {o : Wire (Fintype.card V) S.vote} {t d D : Time}
    {p : Option (Wire (Fintype.card V) S.vote)}
    {B : Blk (S.params (Model.pubOf E) hn)}
    (hx : rho.key x ∉ rho.faultyAt t)
    (hheld : rho.log.Held rho.point (rho.key y) o d)
    (hdecode : decodeForward (S.params
      (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B))
    (hd : d < D) (hj : D ≤ (simTraceAt S rho hn).time j) :
    ∃ k ≤ j, t ≤ (simTraceAt S rho hn).time k ∧
      (simTraceAt S rho hn).BlockCallAt y k B ∧
        (simTraceAt S rho hn).time k <
          D := by
  rw [simTraceAt_eq S rho hn] at hj ⊢
  obtain ⟨u, hud, hsource, _⟩ := hheld
  have huD : u < D := hud.trans_lt hd
  have hkey : rho.ownKey (rho.key y) = y := rho.key.symm_apply_apply _
  have before {k : Nat} (hk : (simTrace S rho hn).time k < D) : k ≤ j := by
    by_contra h
    have := (simTraceAt_goldilocksRun S rho hn hv).time_mono (show j ≤ k by omega)
    rw [simTraceAt_eq] at this
    linarith
  rcases hsource with ⟨i, hi, ho⟩ | ⟨i, hi⟩
  · obtain ⟨hstamp, k, _, ha, ht⟩ := sent_forward_accepted S rho hn hv hi ho hdecode
    have hk : (simTrace S rho hn).time k < D := ht ▸ hstamp ▸ huD
    exact ⟨k, before hk, ht.ge, ⟨true, ha⟩, hk⟩
  · have htu := received_forward_stamp_le_of_stamp_at S rho hn hv hi (.refl o) hx hdecode
    obtain ⟨k, _, hc, ht⟩ := received_forward_blockCall S rho hn hi rfl hdecode htu
    have hk : (simTrace S rho hn).time k < D := ht ▸ huD
    exact ⟨k, before hk, ht ▸ htu, hkey ▸ hc, hk⟩

/-- Finite GST block service for blocks accepted or proposed by a node honest at its cut, at a
recipient honest at its call within the horizon, with the source-time lower bound and the
effective `max(source, GST)` processing deadline. -/
theorem block_service_psync_at {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (hnc : Compose.NoCollRun (digestOf S rho)
      (simTraceAt S rho hn))
    {g : Time} (hnet : rho.log.PSync rho.point g)
    {x : Fin (Fintype.card V)} {i : Nat}
    (hx : x ∈ honestKeysAt S rho
      ((simTraceAt S rho hn).time i))
    {B : Blk (S.params (Model.pubOf E) hn)}
    (hi : (simTraceAt S rho hn).AcceptAt x i B ∨
        (simTraceAt S rho hn).OwnBlockAt x i B)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : y ∈ honestKeysAt S rho
      ((simTraceAt S rho hn).time j))
    (hj : (simTraceAt S rho hn).IsCall y j)
        (hb : (simTraceAt S rho hn).time j ≤ rho.horizon)
    (hd : (simTraceAt S rho hn).deadline y j
        (max ((simTraceAt S rho hn).time i) g)
      (S.params (Model.pubOf E) hn).Δ ≤
        (simTraceAt S rho hn).time j) :
    (simTraceAt S rho hn).BlockDeliveredBy y j
      ((simTraceAt S rho hn).time i)
      (max ((simTraceAt S rho hn).time i) g) B := by
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have h0 := hrun.time_nonneg i
  have ha : (simTraceAt S rho hn).AcceptAt x i B := hi.elim id fun h =>
    ((RunTrace.upTo_acceptAt _).mp (Healing.accept_of_ownBlockAt_from (hrun.upTo h0).toLocalRun
      hrun.genesis_root_ok (hnc.upTo _) hx (Compose.requirements_from _ (hrun.vstart x))
      ((RunTrace.upTo_ownBlockAt _).mpr ⟨le_rfl, h⟩)).1).2
  obtain ⟨o, parent, ev, _, _, hs, ho, hdecode, hrow⟩ := acceptancePublication S rho hn hv hx ha
  have hxt := not_faulty_of_mem_honestKeysAt S rho hx le_rfl
    (isCall_time_le_horizon S rho hn hv ⟨_, ha⟩)
  obtain ⟨k, hkj, ⟨hlo, hc⟩, ht⟩ := RunTrace.service_at_processing_cut hrun.toLocalRun
    (inScope := fun k => (simTraceAt S rho hn).time k ≤ rho.horizon)
    (processed := fun k => (simTraceAt S rho hn).time i ≤ (simTraceAt S rho hn).time k ∧
      (simTraceAt S rho hn).BlockCallAt y k B)
    (fun hkj _ h => (hrun.time_mono hkj).trans h)
    (fun k hy hk hb hd => by
      obtain ⟨d, hh, hlt⟩ := publication_held_before_deadline_at S rho hn hv hnet ⟨ev, hs, ho⟩
        hxt hrow h0 hy hk hb hd
      obtain ⟨l, hl, hlo, ⟨acc, hc⟩, ht⟩ :=
        held_forward_blockCall_before_at S rho hn hv hxt hh hdecode hlt hd
      exact ⟨l, hl, ⟨_, hc⟩, ⟨hlo, acc, hc⟩, ht⟩) hy hj hb hd
  exact ⟨k, hkj, hlo, hc, ht⟩

/-- AC sends and fresh admissions by a node honest at its cut are processed within the PSync
deadline by every recipient honest at its call within the horizon. The sender processes at the
source time; other nodes use the first-release envelope. -/
theorem message_service_psync_at (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    {x : Fin (Fintype.card V)} {i : Nat}
    (hx : x ∈ honestKeysAt S rho ((simTraceAt S rho hn).time i))
    {m : AC.Vote (Fintype.card V)} (hi : (simTraceAt S rho hn).SendOrAdmitAt x i m)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : y ∈ honestKeysAt S rho ((simTraceAt S rho hn).time j))
    (hj : (simTraceAt S rho hn).IsCall y j) (hb : (simTraceAt S rho hn).time j ≤ rho.horizon)
    (hd : (simTraceAt S rho hn).deadline y j (max ((simTraceAt S rho hn).time i) g)
      (S.params (Model.pubOf E) hn).Δ ≤ (simTraceAt S rho hn).time j) :
    (simTraceAt S rho hn).MsgDeliveredBy y j ((simTraceAt S rho hn).time i)
      (max ((simTraceAt S rho hn).time i) g) m := by
  have hr := simTraceAt_goldilocksRun S rho hn hv
  have hsim := simTraceAt_simulates S rho hn hv
  have htr := network_trace_eq S rho hn
  have hrun := network_localRun S rho hn hv
  have hih := isCall_time_le_horizon S rho hn hv ⟨_, hi.choose_spec.1⟩
  have hhon := not_faulty_of_mem_honestKeysAt S rho hx le_rfl hih
  have h0 := hr.time_nonneg i
  rw [htr] at hhon h0 hb hj hd ⊢
  rw [htr, network_honestKeysAt_eq] at hy
  refine NodeAsChainShape.CanonicalTrace.messageDeliveredBy hrun (MsgPub := VotePublication S rho)
    (le_max_left _ _) ?_ ?_ hhon ?_ ?_ hy hj (hd.trans hb) hd
  · rw [← htr]
    obtain ⟨k, hp, ht⟩ := sendOrAdmit_process_same_time_at S rho hn hv hx hi
    obtain ⟨ℓ, hc, hm⟩ := hp
    have hc := Compose.projAC_callAt.mp hc
    exact ⟨k, hm.imp (⟨ℓ, hc, ·⟩) (⟨ℓ, hc, ·⟩), ht⟩
  · rw [← htr]
    have hproj : (simTraceAt S rho hn).projAC.SendOrAdmit x i m := by
      obtain ⟨l, hc, hs⟩ := hi
      exact ⟨l, Compose.projAC_callAt.mpr hc, by rwa [projAC_state_at hr hx]⟩
    obtain ⟨source, _, _, hs, hrel, hfirst⟩ := hsim.vote_forwarded x i m hx
      (sendOrAdmit_forward_source_at hr hx hproj)
    exact ⟨_, votePublication_intro S rho hs hrel hfirst, ⟨source, hs, hrel⟩,
      by simp [log_slow_iff, isFGAtt, IsAttObj]⟩
  · intro o hrel hrow k hy hj
    exact NodeAsChainShape.CanonicalTrace.publication_held_before_psync hrun
      le_rfl hnet hrel hhon hrow hy hj h0
  · intro o d
    rw [← htr]
    exact votePublication_process S rho hn hv

/-- **The service after GST**: message service and acceptance relay, including acceptances before
GST, from nodes honest at their cuts to recipients honest at their calls. -/
theorem postStopService_of_psync_at (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (hnc : Compose.NoCollRun (digestOf S rho) (simTraceAt S rho hn)) {g : Time}
    (hnet : rho.log.PSync rho.point g) :
    Generic.PostStopService (simTraceAt S rho hn) (honestKeysAt S rho) g := by
  refine ⟨fun _ _ _ hx hi _ _ hy hj => message_service_psync_at S rho hn hv hnet hx hi hy hj
    (isCall_time_le_horizon S rho hn hv hj), fun x i B hx hi y j hy hj hd hF => ?_⟩
  have hb := isCall_time_le_horizon S rho hn hv hj
  have hpub := acceptancePublication S rho hn hv hx hi
  have hxt := not_faulty_of_mem_honestKeysAt S rho hx le_rfl
    (isCall_time_le_horizon S rho hn hv ⟨_, hi⟩)
  have htr := network_trace_eq S rho hn
  rw [htr, network_honestKeysAt_eq] at hy hF
  rw [htr] at hpub hxt hj hb hd ⊢
  have hrun := network_localRun S rho hn hv
  apply NodeAsChainShape.CanonicalTrace.acceptanceRelay hrun hxt hpub
    (fun _ hrel hrow _ hy hj => NodeAsChainShape.CanonicalTrace.publication_held_before_psync
      hrun le_rfl hnet hrel hxt hrow hy hj (hrun.time_nonneg i)) _ hy hj hb (hd.trans hb) hd hF
  intro o parent k t₀ d D hdecode hj₀ hy hx hrel held hlt hd hF
  rw [← htr] at hj₀ hd ⊢
  rw [← htr, ← network_honestKeysAt_eq S rho] at hF
  exact held_forward_accepted_before_at S rho hn hv hnc hj₀ hy hx hrel held hdecode hlt hd hF

/-- **The AC part of the reset service from partial synchrony**, at any positive FG delay:
message, block and relay delivery. It needs no participation and nothing about slow messages, so it
holds for a run that is only sleepy after a hand-over. -/
theorem acResetService_of_psync_at {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (hnc : Compose.NoCollRun (digestOf S rho)
      (simTraceAt S rho hn))
    {g ΔF : Time} (hnet : rho.log.PSync rho.point g) (hΔF : 0 < ΔF) :
    Healing.Growing.ACResetService (simTraceAt S rho hn) (honestKeysAt S rho) g ΔF := by
  have hs := postStopService_of_psync_at S rho hn hv hnc hnet
  exact ⟨hΔF, hs.message, fun _ _ _ hx hi _ _ hy hj =>
    block_service_psync_at S rho hn hv hnc hnet hx hi hy hj (isCall_time_le_horizon S rho hn hv hj),
    fun x i B hx hi _ => hs.relay x i B hx hi⟩

/-- The finite valid engine run supplies every reset-service field under growing faults through
a bound `b`, with attestation service at a parametric `Δ_F` and release hold
`hold` as a premise (`hrow`). Senders are honest at their event, recipients at their call. With
`hold ≠ 0`, the attestation service also reads the participation of a healthy run through `b`
(`hawake`). -/
theorem resetService_of_psync_upTo {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (hnc : Compose.NoCollRun (digestOf S rho)
      (simTraceAt S rho hn))
    {g ΔF hold b : Time} (hnet : rho.log.PSync rho.point g)
    (hrow : FGAttServiceAt S rho
      (simTraceAt S rho hn)
        (honestKeysAt S rho) ΔF g b hold)
    (hawake : hold ≠ 0 → ∀ v t, max g 0 ≤ t → t ≤ b → rho.point.HonestAt v t →
      rho.point.env.awake v t = true)
    (hΔF : 0 < ΔF) (hhold : hold ≤ ΔF) :
    Healing.Growing.ResetService (simTraceAt S rho hn)
      (honestKeysAt S rho) g ΔF b hold := by
  have h := acResetService_of_psync_at S rho hn hv hnc hnet hΔF
  exact ⟨hΔF, h.message, h.block, h.relay, fun x i a hx hs hxh y j hy hj hjb =>
    (fgAttServiceAt_iff S rho _ _ _ g b hold).mp hrow x i a hx hs hxh y j hy hj hjb
      fun h0 v t ht htj => hawake h0 v t ht (htj.trans hjb), hhold⟩

/-- Old acceptances by nodes honest at their cut catch up before the first `2Δ` snapshot after GST
at every node honest at that snapshot, when every node honest at a time of
`[max g 0, max g 0 + Δ − 1]` (within the horizon) is awake then: the snapshot node's publication
window. The snapshot supplies the finite service horizon. -/
theorem catchRun_of_psync_at {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    (hnc : Compose.NoCollRun (digestOf S rho)
      (simTraceAt S rho hn))
    {g : Time} (hnet : rho.log.PSync rho.point g)
    (hawake : ∀ v u, max g 0 ≤ u → u ≤ rho.horizon → u ≤ max g 0 + E.ΔAC - 1 →
      v ∉ rho.faultyAt u → E.awake v u = true) :
    Healing.Growing.CatchRun (simTraceAt S rho hn)
      (honestKeysAt S rho) g
      (2 * (S.params (Model.pubOf E) hn).Δ) := by
  intro x i B hx hi hbefore y j hy hfirst hF
  have hpos := E.ΔAC_pos
  change y ∈ honestKeysAt S rho (max g 0 + 2 * E.ΔAC) at hy
  obtain ⟨hstart, hfirst⟩ : max g 0 + 2 * E.ΔAC ≤ (simTraceAt S rho hn).time j ∧
    ∀ k < j, (simTraceAt S rho hn).time k < max g 0 + 2 * E.ΔAC := hfirst
  have hbound : (simTraceAt S rho hn).time j ≤ rho.horizon + 1 := by
    rw [simTraceAt_eq S rho hn]
    cases hj : (allCuts S rho hn)[j]? with
    | none => exact (simTrace_of_getElem?_none S rho hn hj).2.le
    | some r =>
      exact (simTrace_labelled_time_le S rho hn hv (by rw [simTrace_label, hj]; simp)).trans
        (by linarith)
  obtain ⟨o, parent, ev, _, _, hs, ho, hdecode, hrow⟩ := acceptancePublication S rho hn hv hx hi
  have hxt := not_faulty_of_mem_honestKeysAt S rho hx le_rfl
    (isCall_time_le_horizon S rho hn hv ⟨_, hi⟩)
  have hservice : max g 0 + E.ΔAC - 1 ≤ rho.horizon := by linarith
  have hyT {u : Time} (hu : u ≤ max g 0 + E.ΔAC - 1) : rho.key y ∉ rho.faultyAt u :=
    not_faulty_of_mem_honestKeysAt S rho hy (by linarith) (hu.trans hservice)
  have held := hnet.msgs _ _ _ ⟨ev, hs, ho⟩ hxt hrow (rho.key y) (max g 0) hbefore.le
  simp only [max_eq_left (le_max_left g 0)] at held
  obtain ⟨k, hk, ha, ht⟩ := held_forward_accepted_before_at S rho hn hv hnc
    (t₀ := min (max g 0 + 2 * E.ΔAC) rho.horizon)
    (fun k hk => le_min (hfirst k hk).le
      (Int.lt_add_one_iff.mp ((hfirst k hk).trans_le (hstart.trans hbound))))
    (not_faulty_of_mem_honestKeysAt S rho hy (min_le_left _ _) (min_le_right _ _)) hxt
    ⟨ev, hs, ho⟩ (held hservice hservice (hyT le_rfl)
      fun u hlo hhi => hawake _ u hlo (hhi.trans hservice) hhi (hyT hhi)) hdecode
    (sub_one_lt _) (by change max g 0 + E.ΔAC ≤ _; linarith) hF
  exact ⟨k, lt_of_le_of_ne hk (by rintro rfl; change _ < max g 0 + E.ΔAC at ht; linarith), ha⟩

end Consensus.Goldilocks.Obligations.Growing

end
