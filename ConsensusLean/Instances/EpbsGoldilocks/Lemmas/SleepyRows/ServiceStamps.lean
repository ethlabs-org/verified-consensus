module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut

/-! # Stamped relay under AC service before a bound

The block and envelope relays of `ACService` with the receipt stamps kept: an honest
node's stored block above a receiver's finalized block, and an envelope it held, reach a later
AC call of the receiver stamped before the relay deadline `max τ S + Δ`, where `τ` bounds the
source's events and `S` the receiver's restarts. HEAD ballots are `head_held_of_row` with
`headRelayRow_of_service`. Callers compare the stamps with a view's cut (a voter's freeze, a
proposer's slot start). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The relay deadline of an event `e` before the cut `i`, at an event `k' ≤ k` of a receiver whose
restarts up to `k` are by `S`. -/
private theorem relay_deadline_le {g S : Time} {y : V} {i k e k' : Nat}
    (hrs : ∀ k' ≤ k, RestartAt r y k' → evtTime r k' ≤ S) (hg : g ≤ max (r.2.cutTime i) S)
    (hei : evtTime r e ≤ r.2.cutTime i) (hk' : k' ≤ k) :
    deadline r y k' (max (evtTime r e) g) r.1.ΔAC ≤ max (r.2.cutTime i) S + r.1.ΔAC :=
  (Family.deadline_le fun j hj hR => hrs j (hj.trans hk') hR).trans
    (add_le_add_left (max_le (max_le (hei.trans (le_max_left _ _)) hg) (le_max_right _ _)) _)

/-- **A block an honest node stored reaches a later call before the deadline.** Let `w` be honest at
cut `i` with `B` in its store, and `y` honest at event `k` with a logged call there, its restarts up
to `k` by `S`, and `B` above its finalized block at `k`. If the deadline `max (cutTime i) S + Δ` is
at most the bound and the event's time, `B` is in `y`'s store at a cut before the deadline. -/
theorem early_cut_of_service (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (hsvc : ACService r g b) {w : V} {i : Nat} (hil : i ≤ r.2.events.length)
    (hw : r.2.point.HonestAt w (r.2.cutTime i)) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r w i).node.fg.tree) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : 0 < (eventLog r y k).length) {S : Time}
    (hrs : ∀ k' ≤ k, RestartAt r y k' → evtTime r k' ≤ S)
    (hg : g ≤ max (r.2.cutTime i) S) (hb : max (r.2.cutTime i) S + r.1.ΔAC ≤ b)
    (hk : max (r.2.cutTime i) S + r.1.ΔAC ≤ evtTime r k)
    (hanc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F B) :
    ∃ m ≤ k, B ∈ (Reads.atCut r y m).node.fg.tree ∧
      r.2.cutTime m < max (r.2.cutTime i) S + r.1.ΔAC := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  rcases Family.tree_first w hB with h0 | ⟨e, he, hn, h1⟩
  · exact ⟨0, Nat.zero_le _, h0, (hl.cutTime_mono 0 i (Nat.zero_le _) hil).trans_lt
      (lt_add_of_le_of_pos (le_max_left _ _) r.1.ΔAC_pos)⟩
  have hei : evtTime r e ≤ r.2.cutTime i := hl.cutTime_mono (e + 1) i he hil
  have hdl {k' : Nat} (hk' : k' ≤ k) := relay_deadline_le hrs hg hei hk'
  obtain ⟨m, p, e', hearl, he', hcut, hlt⟩ := hsvc.relay w e B (honestAt_of_le hei hw)
    (Family.new_block hv w hn h1).1 y k 0 hy hc ((hdl le_rfl).trans hb) ((hdl le_rfl).trans hk) hanc
  have hm : m < k := by rcases hearl with h | ⟨-, h⟩ <;> omega
  have hkl : k < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at hc
  exact ⟨m + 1, hm, Family.accept_tree hv ⟨hm.trans hkl, e', List.mem_of_getElem? he', hcut⟩,
    hlt.trans_le (hdl hm.le)⟩

/-- `early_cut_of_service` with the AC block entry, stamped before the deadline. -/
theorem block_entry_of_service (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (hsvc : ACService r g b) {w : V} {i : Nat} (hil : i ≤ r.2.events.length)
    (hw : r.2.point.HonestAt w (r.2.cutTime i)) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r w i).node.fg.tree) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : 0 < (eventLog r y k).length) {S : Time}
    (hrs : ∀ k' ≤ k, RestartAt r y k' → evtTime r k' ≤ S)
    (hg : g ≤ max (r.2.cutTime i) S) (hb : max (r.2.cutTime i) S + r.1.ΔAC ≤ b)
    (hk : max (r.2.cutTime i) S + r.1.ΔAC ≤ evtTime r k)
    (hanc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F B) :
    B ∈ (Reads.atCut r y k).node.fg.tree ∧
      ∃ u < max (r.2.cutTime i) S + r.1.ΔAC,
        (eraseBlock B, u) ∈ (Reads.atCut r y k).node.ac.blocks := by
  obtain ⟨m, hm, hBm, hlt⟩ := early_cut_of_service hv hsvc hil hw hB hy hc hrs hg hb hk hanc
  have hkl : k < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at hc
  obtain ⟨u, hu, hBu⟩ := block_entry_of_early_cut hv hkl hm hBm
  exact ⟨Family.fg_blocks_mono hv y hm hBm, u, hu.trans_lt hlt, hBu⟩

open Family in
/-- **An envelope is held by a time `T` under pre-stop service.** Let an honest `x` send or admit
the envelope `P`. At an honest AC call of `y` whose relay deadline for it is at most `T`, itself
not after the call nor after the service bound `b`, `y` holds `P` stamped before `T`
(`ACService`'s message row; the serving event is before `T`, and a receipt is stamped at
its cut). -/
theorem envelope_held_before_of_service (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (hsvc : ACService r g b) {x : V} {i : Nat} {P : Envelope (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.envelope P)) {y : V}
    {j : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
        (eventLog r y j)[q]? = some e ∧ e.cut = .ac ℓ)
    {T : Time} (hdT : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ T) (hTb : T ≤ b)
    (hTj : T ≤ evtTime r j) :
    ∃ u < T, (P, u) ∈ (Reads.atCut r y j).node.ac.envelopes := by
  obtain ⟨q, e, ℓ, he, hℓ⟩ := hc
  have hjl : j < r.2.events.length := by
    by_contra! hi
    simp [eventLog, List.getElem?_eq_none hi] at he
  obtain ⟨use, -, k, p, e', hearl, he', hcase, hlt, -⟩ :=
    hsvc.message x i (.envelope P) hx hs y j q e ℓ hy he hℓ (hdT.trans hTb) (hdT.trans hTj)
  have hkj : k ≤ j := by rcases hearl with h | ⟨h, -⟩ <;> omega
  have hkT : evtTime r k < T := hlt.trans_le ((deadline_mono hv hkj _ _).trans hdT)
  have hkj' : k < j := hkj.lt_of_ne (by rintro rfl; exact absurd hTj (not_le.mpr hkT))
  have hmem := List.mem_of_getElem? he'
  have hpost : e'.acPost.holds P := by
    rcases hcase with ⟨-, ℓ', hℓ', hcall⟩ | hhold | ⟨hm, -⟩
    · obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hmem hℓ'
      rw [hcall] at hstep
      have h1 := congrArg Prod.fst hstep
      change (AC.tryHead _ (AC.optimistic _ (AC.receive _ (eraseState e'.acPre) _ (.envelope P))
        (eraseFrame ℓ'.frame) _) (eraseFrame ℓ'.frame) _ self).1 = e'.acPost at h1
      obtain ⟨u, hu⟩ := AC.receive_envelope_holds _ (eraseState e'.acPre) (evtTime r k) P
        (envelope_root_ne_of_sendOrAdmit hv hs)
      refine ⟨u, ?_⟩
      rw [← h1, tryHead_envelopes, optimistic_envelopes]
      exact hu
    · exact hhold
    · exact hm.elim
  obtain ⟨u, hu⟩ := hpost
  have hu1 := entry_envelopes_cut hv y hmem _ hu
  obtain ⟨i₀, hi₀, hcut, -⟩ := envelope_receipt_cut r.2 hv y (by omega) hu1
  exact ⟨u, (hcut.symm.trans_le (cutTime_le hv hi₀ (by omega))).trans_lt hkT,
    envelope_mono r.2 hv y (Nat.succ_le_of_lt hkj') hjl.le hu1⟩

/-- **An envelope an honest node held reaches a later AC call, stamped before the deadline.**
Let `w` be honest at cut `i` holding `P`, and `y` honest at event `k` with a logged AC call there,
its restarts up to `k` by `S`. If the deadline `max (cutTime i) S + Δ` is at most the bound and
the event's time, `y` holds `P` at `k` with a receipt stamped before the deadline. -/
theorem envelope_entry_of_service (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (hsvc : ACService r g b) {w : V} {i : Nat} (hil : i ≤ r.2.events.length)
    (hw : r.2.point.HonestAt w (r.2.cutTime i)) {P : Envelope (Fintype.card V)}
    (hP : (Reads.atCut r w i).node.ac.holds P) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k))
    (hc : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y k)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y k)))),
        (eventLog r y k)[q]? = some e ∧ e.cut = .ac ℓ) {S : Time}
    (hrs : ∀ k' ≤ k, RestartAt r y k' → evtTime r k' ≤ S)
    (hg : g ≤ max (r.2.cutTime i) S) (hb : max (r.2.cutTime i) S + r.1.ΔAC ≤ b)
    (hk : max (r.2.cutTime i) S + r.1.ΔAC ≤ evtTime r k) :
    ∃ u < max (r.2.cutTime i) S + r.1.ΔAC, (P, u) ∈ (Reads.atCut r y k).node.ac.envelopes := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨e, he, hs⟩ := Family.envelope_admitted hv w hP
  have hei : evtTime r e ≤ r.2.cutTime i := hl.cutTime_mono (e + 1) i he hil
  have hwe := honestAt_of_le hei hw
  have hdl {k' : Nat} (hk' : k' ≤ k) := relay_deadline_le hrs hg hei hk'
  exact envelope_held_before_of_service hv hsvc hwe hs hy hc (hdl le_rfl) hb hk

end Consensus.EpbsGoldilocks

end
