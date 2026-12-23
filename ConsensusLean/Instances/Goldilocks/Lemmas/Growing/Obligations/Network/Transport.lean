module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Interface
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ForwardingInvariant
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationProvenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Simulates
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Attestations
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Forward.Receipt
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Forward.Accepted
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Forward.Tick
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Forward.AtAcceptance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.NetworkTransport
public import ConsensusLean.Instances.Goldilocks.Results.Spec.NodeCanonicalTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Retention
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Core
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeDeliveryOrigin
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.DeadlineWake
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Holding
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.ProcessingCut
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OwnReleaseProcessing
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.HeldRefusal
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.HeldFlush
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.HeldSign
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.HeldRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Release
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.PublishedAttestations
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.ReleasedPool

public section

/-! # Network transport under growing faults: holdings, deadlines and attestation service

The engine-to-node network transport of `Obligations/NetworkTransport` on the canonical growing
trace `simTraceAt`, with honesty read at the time each law reads it:

* a sender is honest at its send (the L0 network laws read `HonestAt v t` at the send time `t`);
* a recipient honest at its reading call is honest at every earlier time of its delivery interval
  (compromise only grows), which is where the L0 laws read it (`HonestAt w (dl a)`);
* node-local run facts at a cut are the static ones on the prefix through that cut's time.

Contents: releases by a deadline (`signed_released_by_at`), the attestation service contract
`FGAttServiceAt` with its monotone lift, and its base supplier `signed_row_service_psync_at`
at the release hold `R·Δ_AC` of a release schedule of gap `R`. -/

namespace Consensus.Goldilocks.RunTrace

variable {P : Params} {A : NodeAC P} {tr : RunTrace A}
  {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {H : Time → Set (Fin P.n)} {sg : A.Msg → Fin P.n} {ini : Fin P.n → A.State}

/-- Move the observation back to the processing cut if a restart enlarged its deadline.
`inScope` carries the prefix bound (or ancestry) needed by the particular reader. -/
theorem service_at_processing_cut (hr : Growing.LocalRun proposer dg H sg tr ini)
    {y : Fin P.n} {τ Δ : Time} {inScope processed : Nat → Prop}
    (earlier : ∀ {k j}, k ≤ j → y ∈ H (tr.time j) → inScope j → inScope k)
    (step : ∀ j, y ∈ H (tr.time j) → tr.IsCall y j → inScope j →
      tr.deadline y j τ Δ ≤ tr.time j →
      ∃ k ≤ j, tr.IsCall y k ∧ processed k ∧ tr.time k < tr.deadline y j τ Δ)
    {j : Nat} (hy : y ∈ H (tr.time j)) (hj : tr.IsCall y j) (hs : inScope j)
    (hd : tr.deadline y j τ Δ ≤ tr.time j) :
    ∃ k ≤ j, processed k ∧ tr.time k < tr.deadline y k τ Δ :=
  service_at_processing_cut_of_time_mono hr.time_mono hr.antitone earlier step hy hj hs hd

end Consensus.Goldilocks.RunTrace

namespace Consensus.Goldilocks.NodeAsChainShape.CanonicalTrace

open Shape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  {O : OutputSchema} {I : Type} [DecidableEq I] [Countable I]
  {F : ChainShapeFamily O I} {p : Params} {hN : p.n = Fintype.card V}
  {hn : 1 ≤ Fintype.card V} {A : NodeAC (paramsAtCount p (Fintype.card V) hN hn)}
  {e : Encoding F E p hN hn A} {rho : Model.Run (compiled F) E}
  {proposer : Nat → Fin (Fintype.card V)} {sg : A.Msg → Fin (Fintype.card V)}
  {ini : Fin (Fintype.card V) → A.State}

omit [DecidableEq V] in
/-- Honesty at the observation implies engine honesty at earlier in-horizon times. -/
theorem not_faulty_of_mem_honestKeysAt {y : Fin (Fintype.card V)} {t a : Time}
    (hy : y ∈ honestKeysAt rho t) (hat : a ≤ t) (hah : a ≤ rho.horizon) :
    rho.key y ∉ rho.faultyAt a := by
  rw [mem_honestKeysAt_iff] at hy
  exact fun h => hy (rho.faultyAt_mono (le_min hat hah) h)

/-- The recipient is awake from its effective send/wake start through the reading call. -/
private theorem deadline_awake_interval
    (hr : Growing.LocalRun proposer (digestOf e rho) (honestKeysAt rho) sg (simTrace e rho) ini)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : y ∈ honestKeysAt rho ((simTrace e rho).time j)) (hj : (simTrace e rho).IsCall y j)
    {τ : Time} (hτ : 0 ≤ τ) (Δ : Time) :
    ∃ a, τ ≤ a ∧ (simTrace e rho).deadline y j τ Δ = a + Δ ∧
      rho.point.AwakeOnClosed (rho.key y) a ((simTrace e rho).time j) := by
  obtain ⟨a, hτa, heq, hw⟩ := (simTrace e rho).deadline_awake_of_call hr.time_mono hj
    (hr.awake_of_call y j hy hj) (fun u => hr.restart_at_wake y u _ hy)
    (fun k hk hkj => hr.sleep_of_restart y k (hr.antitone hkj hy) hk) hτ Δ
  exact ⟨a, hτa, heq, fun u hau huj => (simTrace_awake_iff e rho y u).mp (hw u hau huj) |>.1⟩

/-- A published non-FG object is held strictly before the reading cut's deadline.
The service function is supplied by `SyncUntil` or `PSync`; in the latter case the
effective send time is at least GST, so the start supplied to the log is also at least GST. -/
private theorem publication_held_before_deadline
    (hr : Growing.LocalRun proposer (digestOf e rho) (honestKeysAt rho) sg (simTrace e rho) ini)
    (hΔ : E.ΔAC ≤ p.Δ) {b : Time} (hbh : b ≤ rho.horizon)
    {y : Fin (Fintype.card V)} {j : Nat} {σ : Time}
    {o : (Model.protoOf (compiled F) E).Object}
    (hnet : ∀ a, σ ≤ a → a + E.ΔAC - 1 ≤ b → a + E.ΔAC - 1 ≤ rho.horizon →
      rho.key y ∉ rho.faultyAt (a + E.ΔAC - 1) →
      rho.point.AwakeOnClosed (rho.key y) a (a + E.ΔAC - 1) →
      rho.log.Held rho.point (rho.key y) o (a + E.ΔAC - 1))
    (hy : y ∈ honestKeysAt rho ((simTrace e rho).time j)) (hj : (simTrace e rho).IsCall y j)
    (hσ : 0 ≤ σ) (hb : (simTrace e rho).deadline y j σ p.Δ ≤ b)
    (hd : (simTrace e rho).deadline y j σ p.Δ ≤ (simTrace e rho).time j) :
    ∃ d, rho.log.Held rho.point (rho.key y) o d ∧ d < (simTrace e rho).deadline y j σ p.Δ :=
  CommLog.held_before_deadline_of_awake hΔ hbh hnet
    (fun _ hdj hdh => not_faulty_of_mem_honestKeysAt hy hdj hdh)
    (deadline_awake_interval hr hy hj hσ p.Δ) hb hd

/-- The holding step before the stop, keeping the original send time. -/
theorem publication_held_before_syncUntil
    (hr : Growing.LocalRun proposer (digestOf e rho) (honestKeysAt rho) sg (simTrace e rho) ini)
    (hΔ : E.ΔAC ≤ p.Δ) {b : Time} (hbh : b ≤ rho.horizon)
    (hnet : rho.log.SyncUntil rho.point b) {x y : Fin (Fintype.card V)} {j : Nat} {τ : Time}
    {o : (Model.protoOf (compiled F) E).Object}
    (hrel : rho.releases (rho.key x) o τ) (hx : rho.key x ∉ rho.faultyAt τ)
    (hrow : ¬ rho.log.slow o)
    (hy : y ∈ honestKeysAt rho ((simTrace e rho).time j)) (hj : (simTrace e rho).IsCall y j)
    (hτ : 0 ≤ τ) (hb : (simTrace e rho).deadline y j τ p.Δ ≤ b)
    (hd : (simTrace e rho).deadline y j τ p.Δ ≤ (simTrace e rho).time j) :
    ∃ d, rho.log.Held rho.point (rho.key y) o d ∧ d < (simTrace e rho).deadline y j τ p.Δ :=
  publication_held_before_deadline hr hΔ hbh
    (fun a ha hb hh hy hw => hnet.msgs _ _ _ hrel hx hrow _ a ha hb hh hy hw) hy hj hτ hb hd

/-- The holding step after the stop, with the effective time `max τ g`. -/
theorem publication_held_before_psync
    (hr : Growing.LocalRun proposer (digestOf e rho) (honestKeysAt rho) sg (simTrace e rho) ini)
    (hΔ : E.ΔAC ≤ p.Δ) {g : Time} (hnet : rho.log.PSync rho.point g)
    {x y : Fin (Fintype.card V)} {j : Nat} {τ : Time}
    {o : (Model.protoOf (compiled F) E).Object}
    (hrel : rho.releases (rho.key x) o τ) (hx : rho.key x ∉ rho.faultyAt τ)
    (hrow : ¬ rho.log.slow o)
    (hy : y ∈ honestKeysAt rho ((simTrace e rho).time j)) (hj : (simTrace e rho).IsCall y j)
    (hτ : 0 ≤ τ) (hb : (simTrace e rho).deadline y j (max τ g) p.Δ ≤ rho.horizon)
    (hd : (simTrace e rho).deadline y j (max τ g) p.Δ ≤ (simTrace e rho).time j) :
    ∃ d, rho.log.Held rho.point (rho.key y) o d ∧
      d < (simTrace e rho).deadline y j (max τ g) p.Δ := by
  apply publication_held_before_deadline hr hΔ le_rfl _ hy hj (hτ.trans (le_max_left _ _)) hb hd
  intro a ha _ hh hy hw
  have h := hnet.msgs _ _ _ hrel hx hrow (rho.key y) a ((le_max_left τ g).trans ha)
  simp only [max_eq_left ((le_max_right τ g).trans ha)] at h
  exact h hh hh hy hw

end Consensus.Goldilocks.NodeAsChainShape.CanonicalTrace

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation
open Shape Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E)

omit [DecidableEq V] in
/-- The Goldilocks network instance reads the canonical honest-key set. -/
theorem network_honestKeysAt_eq :
    honestKeysAt S rho = NodeAsChainShape.CanonicalTrace.honestKeysAt rho := by
  funext t; ext y
  rw [mem_honestKeysAt_iff, NodeAsChainShape.CanonicalTrace.mem_honestKeysAt_iff]

/-- The Goldilocks network instance uses the encoded replay. -/
theorem network_trace_eq (hn : 1 ≤ Fintype.card V) :
    simTraceAt S rho hn = NodeAsChainShape.CanonicalTrace.simTrace (traceEncoding S hn) rho :=
  (simTraceAt_eq S rho hn).trans (simTrace_encoding S rho hn).1

/-- The structural laws specialized to the network instance's canonical replay. -/
theorem network_localRun (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) :
    Growing.LocalRun (runProposer S rho hn)
      (NodeAsChainShape.CanonicalTrace.digestOf (traceEncoding S hn) rho)
      (NodeAsChainShape.CanonicalTrace.honestKeysAt rho) AC.Vote.val
      (NodeAsChainShape.CanonicalTrace.simTrace (traceEncoding S hn) rho) (simIni S rho hn) := by
  obtain ⟨_, hdg⟩ := runProposer_digestOf S rho hn
  rw [← hdg, ← network_trace_eq, ← network_honestKeysAt_eq]
  exact (simTraceAt_goldilocksRun S rho hn hv).toLocalRun

omit [DecidableEq V] in
/-- A key honest at `t` is the key of an engine node uncompromised at every in-horizon `a ≤ t`. -/
theorem not_faulty_of_mem_honestKeysAt {y : Fin (Fintype.card V)} {t a : Time}
    (hy : y ∈ honestKeysAt S rho t) (hat : a ≤ t) (hah : a ≤ rho.horizon) :
    rho.key y ∉ rho.faultyAt a :=
  NodeAsChainShape.CanonicalTrace.not_faulty_of_mem_honestKeysAt
    (network_honestKeysAt_eq S rho ▸ hy) hat hah

/-- A call cut of the trace is at or before the engine horizon. -/
theorem isCall_time_le_horizon (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {j : Nat} (hj : (simTraceAt S rho hn).IsCall y j) :
    (simTraceAt S rho hn).time j ≤ rho.horizon := by
  exact simTraceAt_labelled_time_le S rho hn hv (by rw [hj.choose_spec.2]; simp)

omit [DecidableEq V] in
/-- The concrete codec reads the canonical attestation object of a well-formed attestation. -/
private theorem decode_attObj (hn : 1 ≤ Fintype.card V) (a : FG.Att (Fintype.card V))
    (hwf : a.WellFormed) :
    NodeAsChainShape.canonEvent
      (traceEncoding (E := E) S hn).codec
      (Model.digests rho.hash (attObj a))
      (NodeAsChainShape.CanonicalTrace.wireOf (traceEncoding S hn) (attObj a)) =
        some (.attestation a) := by
  apply traceEncoding_induction S hn (fun e _ => NodeAsChainShape.canonEvent
    e.codec
    (Model.digests rho.hash (attObj a)) (NodeAsChainShape.CanonicalTrace.wireOf e (attObj a)) =
      some (.attestation a))
  intro _ _
  rw (config := { transparency := .default }) [NodeAsChainShape.CanonicalTrace.wireOf_eq]
  exact canonEvent_attObj (sp := S.params (Model.pubOf E) hn) _ a hwf

/-- A well-formed attestation held by a node is processed by it no later than its holding: at or
before its own release, or at its receipt. -/
private theorem held_att_processAt (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {a : FG.Att (Fintype.card V)} (hwf : a.WellFormed) {d : Time}
    (hh : rho.log.Held rho.point (rho.key y) (attObj a) d) :
    ∃ k, (simTraceAt S rho hn).ProcessAttAt y k a ∧ (simTraceAt S rho hn).time k ≤ d := by
  have hkey : rho.ownKey (rho.key y) = y := rho.key.symm_apply_apply _
  obtain ⟨u, hud, hs | ⟨i, hi⟩, _⟩ := hh
  · obtain ⟨k, hk, ht⟩ := released_att_processAt S rho hn hv hs
    rw [simTraceAt_eq]
    exact ⟨k, hkey ▸ hk, ht.trans hud⟩
  · obtain ⟨k, _, _, hk, ht⟩ := NodeAsChainShape.CanonicalTrace.received_att_processAt
      (traceEncoding S hn) rho hi
      ⟨_, NodeAsChainShape.CanonicalTrace.mem_delivered_self _ (traceEncoding S hn).adapter _ _ _,
        decode_attObj S rho hn a hwf⟩
    rw [network_trace_eq]
    exact ⟨k, hkey ▸ hk, ht.le.trans hud⟩

/-- **A signing is released by its release-gap bound.** For a release schedule of gap `R`
(`ReleaseGapAt`), a signing at `i` by `x` honest then is released at some `u` with
`time i ≤ u ≤ max (time i) g + R·Δ_AC`, by `x` uncompromised at `u`: at the signing tick when the
schedule allows release then, and otherwise from the held queue by the first awake tick allowing
release (`released_by_of_release_liveness` with `held_flush`). In that case `R ≠ 0`, and the
premises are those of `FGAttServiceAt` at hold `R·Δ_AC`: `x` honest at the bound, the
bound `c` within the horizon and participation from `max g 0` through `c`. -/
private theorem signed_released_by_at (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) {R : ℕ}
    (hgap : ReleaseGapAt (S.params (Model.pubOf E) hn).toParams (S.release (Model.pubOf E)) R 0)
    {g : Time} {x : Fin (Fintype.card V)} {i : Nat} {a : FG.Att (Fintype.card V)}
    (hx : x ∈ honestKeysAt S rho ((simTraceAt S rho hn).time i))
    (hs : (simTraceAt S rho hn).SignAt x i a)
    (hxR : (R : Time) * E.ΔAC ≠ 0 →
      x ∈ honestKeysAt S rho (max ((simTraceAt S rho hn).time i) g + (R : Time) * E.ΔAC))
    {c : Time} (hc : max ((simTraceAt S rho hn).time i) g + (R : Time) * E.ΔAC ≤ c)
    (hch : c ≤ rho.horizon)
    (haw : (R : Time) * E.ΔAC ≠ 0 → ∀ v t, max g 0 ≤ t → t ≤ c → rho.point.HonestAt v t →
      rho.point.env.awake v t = true) :
    ∃ u, (simTraceAt S rho hn).time i ≤ u ∧
      u ≤ max ((simTraceAt S rho hn).time i) g + (R : Time) * E.ΔAC ∧
      rho.releases (rho.key x) (attObj a) u ∧ rho.key x ∉ rho.faultyAt u := by
  obtain ⟨v, rfl⟩ : ∃ v, rho.ownKey v = x := ⟨_, ownKey_key S rho x⟩
  have hh := isCall_time_le_horizon S rho hn hv ⟨_, hs.choose_spec⟩
  have hrel := simTraceAt_att_released S rho hn hv _ i a hx hs
  obtain ⟨j, s, he, hp, hts, C, hcut⟩ := signAt_tick_cut_at S rho hn hs
  rw [ownKey_key'] at he hcut ⊢
  rw [hts] at hx hxR hc hh hrel ⊢
  have hs0 : 0 ≤ s := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  have hxs : (R : Time) * E.ΔAC ≠ 0 → ∀ u, u ≤ max s g + (R : Time) * E.ΔAC →
      v ∉ rho.faultyAt u := fun hR u hu => by
    have := not_faulty_of_mem_honestKeysAt S rho (hxR hR) hu (hu.trans (hc.trans hch))
    rwa [ownKey_key'] at this
  cases hR : S.release (Model.pubOf E) (rho.ownKey v) s
  · have hR0 : (R : Time) * E.ΔAC ≠ 0 := by
      intro h0
      obtain ⟨t', h1, h2, h3⟩ := hgap (rho.ownKey v) s hs0
      have h2' : t' ≤ s + (R : Time) * E.ΔAC := h2
      rw [le_antisymm (by linarith) h1, hR] at h3
      exact Bool.false_ne_true h3
    have ha := tick_sign_held S rho hn hv he hp (preNode_releasable_at S rho hn hv he) hcut hR
    have hobj := heldObj_eq_attObj S rho (attest_val_of_mem_exec _ _ _ _ _ _ hcut)
    obtain ⟨r, hsr, hre, hr⟩ := released_by_of_release_liveness (Δ := E.ΔAC) (e := max s g)
      (release := S.release (Model.pubOf E) (rho.ownKey v))
      (awake := fun t => E.awake v t = true ∧ v ∉ rho.faultyAt t ∧ t ≤ rho.horizon)
      (released := fun t => rho.releases v (attObj a) t) (hgap (rho.ownKey v))
      (le_max_of_le_left hs0) (le_max_left _ _)
      (fun t h1 h2 => ⟨haw hR0 v t (max_le ((le_max_right _ _).trans h1)
          (hs0.trans ((le_max_left _ _).trans h1))) (h2.trans hc) (hxs hR0 t h2),
        hxs hR0 t h2, h2.trans (hc.trans hch)⟩)
      (fun t hst _ ⟨hw, hf, hth⟩ hrt hnot => by
        have := held_flush S rho hn hv he ha hst hth hf hw hrt (by rwa [hobj])
        rwa [hobj] at this)
    exact ⟨r, hsr, hre, hr, hxs hR0 r hre⟩
  · have hu := not_faulty_of_mem_honestKeysAt S rho hx le_rfl hh
    rw [ownKey_key'] at hu hrel
    exact ⟨s, le_rfl, (le_max_left _ _).trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le)),
      (releasedFrom_iff S rho _ _ _).mp (hrel hR), hu⟩

variable {sp : AC.ACParams}
  (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (ΔF : Time)

/-- Signed FG attestations of a node honest at the signing cut are processed before the
attestation deadline at delay `ΔF` at recipient calls up to `b`, by every
recipient honest at its call. An earlier processing of the identical attestation is sufficient.
With a release hold `hold ≠ 0` (own attestations published up to `hold` after the effective
signing time), the signer must also be honest at `max (time i) g + hold`, in the form of
`SyncOnAt.attestation`, and every node honest at a time from `max g 0` up to the reading call is
awake then (the participation of `HealthyOn`). At `hold = 0` both premises are vacuous. -/
def FGAttServiceAt (g b : Time) (hold : Time := 0) : Prop :=
  ∀ x i a, x ∈ H (tr.time i) → tr.SignAt x i a →
    (∀ k ≤ i, tr.SignAt x k a → tr.time k = tr.time i → hold ≠ 0 →
      x ∈ H (max (tr.time i) g + hold)) →
    ∀ y j, y ∈ H (tr.time j) → tr.IsCall y j → tr.time j ≤ b →
      (hold ≠ 0 → ∀ v t, max g 0 ≤ t → t ≤ tr.time j → rho.point.HonestAt v t →
        rho.point.env.awake v t = true) →
      tr.deadline y j (max (tr.time i) g) ΔF ≤ tr.time j →
      ∃ k ≤ j, tr.ProcessAttAt y k a ∧
        tr.time k < tr.deadline y k (max (tr.time i) g) ΔF

omit [DecidableEq V] in
/-- The signed-attestation service contract, without exposing its definition to consumers. -/
theorem fgAttServiceAt_iff (g b : Time) (hold : Time := 0) :
    FGAttServiceAt S rho tr H ΔF g b hold ↔
      ∀ x i a, x ∈ H (tr.time i) → tr.SignAt x i a →
        (∀ k ≤ i, tr.SignAt x k a → tr.time k = tr.time i → hold ≠ 0 →
          x ∈ H (max (tr.time i) g + hold)) →
        ∀ y j, y ∈ H (tr.time j) → tr.IsCall y j → tr.time j ≤ b →
          (hold ≠ 0 → ∀ v t, max g 0 ≤ t → t ≤ tr.time j → rho.point.HonestAt v t →
            rho.point.env.awake v t = true) →
          tr.deadline y j (max (tr.time i) g) ΔF ≤ tr.time j →
          ∃ k ≤ j, tr.ProcessAttAt y k a ∧
            tr.time k < tr.deadline y k (max (tr.time i) g) ΔF := by
  rfl

/-- **The base attestation supplier, at the slow delay and release hold**, under growing faults: for
a release schedule of gap `R`, slow messages that arrive within `D` for deadlines up to `b` serve
the signed attestations of a node honest at its signing cut at the release hold `R·Δ_AC` and the
delay `D + R·Δ_AC`, at every recipient call up to `b` by a recipient honest at the call. Held
attestations are released within the hold through `held_flush`. -/
theorem signed_row_service_psync_at {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) {R : ℕ}
    (hgap : ReleaseGapAt (S.params (Model.pubOf E) hn).toParams (S.release (Model.pubOf E)) R 0)
    {g D b : Time} (hD : 0 < D) (hbh : b ≤ rho.horizon)
    (hslow : rho.log.Arrives rho.point rho.log.slow (fun a => max a g + D - 1) b) :
    FGAttServiceAt S rho (simTraceAt S rho hn) (honestKeysAt S rho)
      (D + (R : Time) * E.ΔAC) g b ((R : Time) * E.ΔAC) := by
  rw [fgAttServiceAt_iff (hold := (R : Time) * E.ΔAC)]
  intro x i a hx hs hxh y j₀ hy hj hb haw₀ hd
  let tr := simTraceAt S rho hn
  have hr := (simTraceAt_goldilocksRun S rho hn hv).toLocalRun
  have hhold : 0 ≤ (R : Time) * E.ΔAC := mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le
  apply RunTrace.service_at_processing_cut hr (inScope := fun k => tr.time k ≤ tr.time j₀)
    (processed := fun k => tr.ProcessAttAt y k a) (fun hkj _ h => (hr.time_mono hkj).trans h)
    _ hy hj le_rfl hd
  intro j hy hj hbj hd
  have hjb := hbj.trans hb
  have hjh := hjb.trans hbh
  have hawake := NodeAsChainShape.CanonicalTrace.deadline_awake_interval (e := traceEncoding S hn)
    (network_localRun S rho hn hv) (y := y) (j := j)
      (τ := max (tr.time i) g)
  rw [← network_trace_eq, ← network_honestKeysAt_eq] at hawake
  obtain ⟨w, hw, heq, haw⟩ := hawake hy hj ((hr.time_nonneg i).trans (le_max_left _ g))
    (D + (R : Time) * E.ΔAC)
  rw [heq] at hd ⊢
  obtain ⟨u, -, hub, hrel, hxu⟩ := signed_released_by_at S rho hn hv hgap hx hs
    (hxh i le_rfl hs rfl) (c := tr.time j) (by linarith) hjh
    fun h0 v t hgt htj => haw₀ h0 v t hgt (htj.trans hbj)
  -- `c` starts the delivery interval of the released attestation
  obtain ⟨c, huc, hwc, hcw⟩ : ∃ c, u ≤ c ∧ w ≤ c ∧ c ≤ w + (R : Time) * E.ΔAC :=
    ⟨max u w, le_max_left _ _, le_max_right _ _, max_le (by linarith) (by linarith)⟩
  have hbound : c + D - 1 ≤ tr.time j := by linarith
  have held := hslow (rho.key x) (attObj a) u hrel hxu
    ((log_slow_iff S rho _).mpr (isFGAtt_attObj a)) (rho.key y) c huc
  simp only [max_eq_left ((le_max_right _ g).trans (hw.trans hwc))] at held
  obtain ⟨k, hp, ht⟩ := held_att_processAt S rho hn hv (Growing.LocalRun.signAt_wellFormed hr hx hs)
    (held (hbound.trans hjb) (hbound.trans hjh)
      (not_faulty_of_mem_honestKeysAt S rho hy hbound (hbound.trans hjh))
      fun t hct htd => haw t (hwc.trans hct) (htd.trans hbound))
  refine ⟨k, le_of_not_gt fun h => ?_, ?_, hp, by linarith⟩
  · linarith [hr.time_mono h.le]
  · rcases hp with hp | ⟨B, hp, _⟩ <;> exact ⟨_, hp⟩

end Consensus.Goldilocks.Obligations.Growing

end
