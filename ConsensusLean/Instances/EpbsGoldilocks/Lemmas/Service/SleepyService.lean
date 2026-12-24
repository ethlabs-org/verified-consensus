module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgTimely
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ServedCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith

/-! # Pre-stop AC service from synchronous delivery

`ACServiceBefore r b` from a delivery that holds every honest non-attestation release by
`a + Δ − 1` for every start `a ≥ 0`, for deadlines up to `b`: synchrony up to `b` (the pre-stop
half of an outage, with `b = b₀`) and Sleepy's `PSync 0` up to the horizon. The message row is
the first timely message call (`msgCall_timely`) serving the message (`servedBy_of_call`); the
relay row is `acceptedBy_of_delivers`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **`ACService` from a delivery** whose deadline for a start `a` is `max a g + Δ − 1`. -/
theorem acService_of_delivers (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g b : Time} {dl : Time → Time}
    (hdel : r.2.log.Delivers r.2.point dl b) (hdl : ∀ a, 0 ≤ a → dl a = max a g + r.1.ΔAC - 1)
    (hdl' : ∀ a, g ≤ a → dl a = a + r.1.ΔAC - 1) :
    ACService r g b where
  message := by
    intro x i m hx hsa y j q e ℓ hy hq _ hb hd
    have hne : eventLog r y j ≠ [] := List.ne_nil_of_mem (List.mem_of_getElem? hq)
    obtain ⟨t, hev⟩ := reader_event_of_deadline hv hne hd
    have hj : r.2.SendsAt y j t := hev
    have hjt : evtTime r j = t := (sendsAt_time hj).1
    obtain ⟨k, hkj, hcall, htime⟩ := msgCall_timely (g := g) hv hdel hdl hx hsa hj
      (hjt ▸ hy) (hjt ▸ hd) ((sub_le_self _ zero_le_one).trans hb)
    exact servedBy_of_call hv hsa hcall hkj htime hq
  relay := by
    intro x i B hx hA y j q hy hq hb hd hanc
    exact acceptedBy_of_delivers hv hnc hdel hdl' (envelopeCalls_of_delivers hv hdel hdl') hx hA
      (le_max_left _ _) (le_max_right _ _) hy hq hd ((sub_le_self _ zero_le_one).trans hb) hanc

/-- **Service through the horizon from partial synchrony** with GST `g`. -/
theorem acService_of_psync (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g : Time} (hsync : r.2.log.PSync r.2.point g) :
    ACService r (max g 0) r.2.horizon :=
  acService_of_delivers hv hnc hsync
    (fun a ha => by rw [max_comm g 0, ← max_assoc, max_eq_left ha]; rfl)
    fun a ha => by change max a g + r.1.ΔAC - 1 = _; rw [max_eq_left ((le_max_left g 0).trans ha)]

/-- **`ACServiceBefore r b` from synchrony up to `b`** (the pre-stop half of an outage). -/
theorem acServiceBefore_of_syncUntil (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b : Time} (hsync : r.2.log.SyncUntil r.2.point b) :
    ACServiceBefore r b :=
  acService_of_delivers hv hnc hsync (fun a ha => by rw [max_eq_left ha]; rfl) fun _ _ => rfl

/-- The message row of service from the start of the run, with the plain deadline of the send. -/
theorem ACServiceBefore.served {b : Time} (svc : ACServiceBefore r b) {x : V} {i : Nat}
    {m : Message (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hs : SendOrAdmitAt r x i m) (h0 : 0 ≤ evtTime r i) {y : V} {j q : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hy : r.2.point.HonestAt y (evtTime r j)) (he : (eventLog r y j)[q]? = some e)
    (hℓ : e.cut = .ac ℓ) (hb : deadline r y j (evtTime r i) r.1.ΔAC ≤ b)
    (hd : deadline r y j (evtTime r i) r.1.ΔAC ≤ evtTime r j) :
    ServedBy r y j q (evtTime r i) (evtTime r i) m := by
  have h := svc.message x i m hx hs y j q e ℓ hy he hℓ
  rw [max_eq_left h0] at h
  exact h hb hd

/-- The block row of service from the start of the run, with the plain deadline of the
acceptance. -/
theorem ACServiceBefore.accepted {b : Time} (svc : ACServiceBefore r b) {x : V} {i : Nat}
    {B : Beacon (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hA : AcceptAt r x i B) (h0 : 0 ≤ evtTime r i) {y : V} {j q : Nat}
    (hy : r.2.point.HonestAt y (evtTime r j)) (hq : q < (eventLog r y j).length)
    (hb : deadline r y j (evtTime r i) r.1.ΔAC ≤ b)
    (hd : deadline r y j (evtTime r i) r.1.ΔAC ≤ evtTime r j)
    (hF : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j q).F B) :
    AcceptedBy r y j q (evtTime r i) B := by
  have h := svc.relay x i B hx hA y j q hy hq
  rw [max_eq_left h0] at h
  exact h hb hd hF

/-- **The Sleepy field of `RegimeService`**: Sleepy's synchrony `PSync 0` gives pre-stop service
up to the horizon. -/
theorem regimeService_sleepy : ∀ (r : (epbsSystem ep V).Run), (epbsSystem ep V).Valid r →
    ¬ (epbsSystem ep V).Excuse r → (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal
    (epbsContract ep) r →
    ACServiceBefore r r.2.horizon := by
  intro r hv hnc hs
  have h := acService_of_psync hv hnc
    ((Model.sysOf_delivers_iff (O := epbsSchema) (F := epbsFamily ep) r.2 _ _).mp hs.1)
  rwa [max_self] at h

end Consensus.EpbsGoldilocks

end
