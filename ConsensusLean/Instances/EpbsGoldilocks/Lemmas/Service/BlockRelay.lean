module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Spec.Problem.Basic
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

/-! # Block row: the acceptor's envelope reaches the reader

An honest acceptor of a child binding its parent FULL held a binding envelope of the parent, which
it sent or admitted no later than the acceptance. Once the reader has a message call of that
envelope, the receipt deadline gives it a sample of the parent's payload
(`reader_sample_before_from`). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Healthy deadlines.** Under Healthy no honest node restarts after `max g 0`
(`restart_event_le_gst_of_healthy`), so a deadline from `τ ≥ max g 0` is `τ + δ`. -/
theorem deadline_eq_of_healthy (hv : (epbsSystem ep V).Valid r)
    {g : Time} (hh : HealthyFor r g)
    (y : V) (k : Nat) {τ : Time} (hτ : max g 0 ≤ τ) (δ : Time) :
    deadline r y k τ δ = τ + δ := by
  refine le_antisymm ?_ ?_
  · have h := Family.deadline_le (r := r) (y := y) (k := k) (τ := τ) (δ := δ) (S := max g 0)
      (fun j _ hR => by
        obtain ⟨w, hw⟩ := Family.restart_event hv hR
        rw [evtTime_of_getElem hw]
        exact restart_event_le_gst_of_healthy hv hh (List.mem_of_getElem? hw))
    rwa [max_eq_left hτ] at h
  · unfold deadline
    cases lastRestart r y k with
    | none => exact le_refl _
    | some w =>
      simp only [Option.elim]
      linarith [le_max_left τ w]

open Family Model in
/-- **The envelope reaches the reader by `a + Δ − 1`.** A message call of `y` on an envelope
stores it (or finds it stored), with a stamp at most the call's time. -/
theorem envelope_stored_of_call (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {P : Envelope (Fintype.card V)} (hs : SendOrAdmitAt r x i (.envelope P))
    {y : V} {k' : Nat} (hcall : MsgCallAt r y k' (.envelope P)) :
    ∃ u ≤ evtTime r k', (P, u) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes := by
  obtain ⟨ℓ, ⟨hk'l, e, he, hecut⟩, hℓ⟩ := hcall
  have hE : EnvEntry P e := envEntry_iff.mpr ⟨ℓ, hecut, hℓ⟩
  obtain ⟨t, hev⟩ := sends_iff.mp (sends_of_entry he (fun h => h.env P hE))
  have ht0 : 0 ≤ t := by
    rcases hev with hev | ⟨o, hev⟩ <;>
      exact (hv.in_horizon _ (List.mem_of_getElem? hev)).1
  obtain ⟨u, hu⟩ := ((HeadFrame.event y ht0 hev).ehit P e he hE).resolve_right
    (envelope_root_ne_of_sendOrAdmit hv hs)
  have hm := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨i₀, hi₀, hcut, -⟩ := envelope_receipt_cut r.2 hv y (by omega) hu
  have hu' : u ≤ evtTime r k' := by
    have hcut' : r.2.cutTime i₀ = u := hcut
    rw [← hcut']
    have hk1 : k' + 1 ≤ r.2.events.length := by omega
    exact hm.cutTime_mono i₀ (k' + 1) hi₀ hk1
  exact ⟨u, hu', envelope_mono r.2 hv y (by omega) le_rfl hu⟩

/-- **Reader sample before `a + Δ`.** The acceptor of a child binding its parent `C` FULL holds a
binding envelope, sent or admitted by the acceptance; the reader stores it by `a + Δ − 1`, and
the receipt deadline (`SampleDeadline`) at `t = w = a` (the reader awake on `[a, a + Δ]`) gives a
cut before `a + Δ` with the envelope and a sample of `C`'s payload. -/
theorem reader_sample_before_from (hv : (epbsSystem ep V).Valid r) {y : V} {a : Time}
    (henv : ∀ x' i' P, r.2.point.HonestAt x' (evtTime r i') →
      SendOrAdmitAt r x' i' (.envelope P) → evtTime r i' ≤ a →
      ∃ k', MsgCallAt r y k' (.envelope P) ∧ evtTime r k' ≤ a + r.1.ΔAC - 1)
    (hawake : r.2.point.AwakeOnClosed y a (a + r.1.ΔAC))
    (hhon : r.2.point.HonestAt y (a + r.1.ΔAC)) (hH : a + r.1.ΔAC ≤ r.2.horizon)
    {x : V} {i : Nat} {D C : Beacon (Fintype.card V)} {ρ : Nat}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hA : AcceptAt r x i D) (hia : evtTime r i ≤ a)
    (hp : D.parent = some ρ)
    (hC : (Reads.atCut r x (i + 1)).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ∃ P : Envelope (Fintype.card V), P.Binds C id ∧ ∃ i' ≤ r.2.events.length,
      r.2.cutTime i' < a + r.1.ΔAC ∧
      (∃ u, (P, u) ∈ (Reads.atCut r y i').node.ac.envelopes) ∧
      ∃ receipt ≤ r.2.cutTime i',
        (payloadId C, receipt) ∈ Reads.samples (Reads.atCut r y i').node.ac := by
  classical
  have hτ0 := evtTime_nonneg hv i
  have hil : i < r.2.events.length := hA.1
  -- the envelope at the reader by `a + Δ − 1`
  obtain ⟨P, hP, hb, ts, hts⟩ := full_parent_ready_of_accept hv hA hp hC hf
  obtain ⟨i', hi', hs⟩ := Family.envelope_admitted hv x hP
  have hle : evtTime r i' ≤ evtTime r i := evtTime_mono hv (by omega) hil
  obtain ⟨k', hcall, hk'⟩ := henv x i' P (honestAt_of_le hle hx) hs (hle.trans hia)
  obtain ⟨u, hu, hfin⟩ := envelope_stored_of_call hv hs hcall
  -- availability of `C`'s payload at `a`
  have hsamp : (payloadId C, ts) ∈ Reads.samples (Reads.atCut r x (i + 1)).node.ac := by
    rw [payloadId_of_binds hb, envelopePayload_eq]
    exact hts
  have hav := (relayed_of_valid hv).2 x (i + 1) hil hx _ _ hsamp
  have hts_le : ts ≤ evtTime r i := sample_time_le_cut r.2 hv x hil hsamp
  have hah : a ≤ r.2.horizon := by linarith [r.1.ΔAC_pos]
  have hava : availFromSamples r (payloadId C) a := (relayed_of_valid hv).1.1 _ _ _ hav
    (hts_le.trans hia) hah
  -- the first receipt of `P` in the final-cut envelope list
  set held := (Reads.atCut r y r.2.events.length).node.ac.envelopes
  obtain ⟨e₀, hheld, hfirst⟩ : ∃ e₀, (P, e₀) ∈ held ∧ ∀ τ, (P, τ) ∈ held → e₀ ≤ τ := by
    obtain ⟨⟨P', e₀⟩, he, hmin⟩ := (held.filter (·.1 = P)).toFinset.exists_min_image Prod.snd
      ⟨(P, u), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hfin, by simp⟩)⟩
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he hmin
    obtain ⟨he, rfl⟩ := he
    exact ⟨e₀, he, fun τ hτ => hmin (P', τ) ⟨hτ, rfl⟩⟩
  have hw := sample_before_of_service (relayed_of_valid hv).1 hb hava (hτ0.trans hia) hheld hfirst
  rw [max_self] at hw
  obtain ⟨i'', hi'', -, hlt, henv', receipt, hrec, hs'⟩ :=
    hw ((hfirst u hfin).trans (hu.trans hk')) hH hhon hawake
  exact ⟨P, hb, i'', hi'', hlt, ⟨e₀, henv'⟩, receipt, hrec, hs'⟩

end Consensus.EpbsGoldilocks

end
