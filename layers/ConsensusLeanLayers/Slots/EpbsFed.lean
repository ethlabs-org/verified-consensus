module
public import ConsensusLeanLayers.Check.EpbsNext
public import ConsensusLeanLayers.Slots.EpbsRelay
import ConsensusLeanLayers.Slots.EpbsBallots
import ConsensusLeanLayers.Slots.EpbsGood
import ConsensusLeanLayers.Slots.EpbsHeard
import ConsensusLeanLayers.Slots.EpbsLockVote
import ConsensusLeanLayers.Slots.EpbsMessages
import ConsensusLeanLayers.Slots.EpbsReporting
import ConsensusLeanLayers.Slots.EpbsSent
import ConsensusLeanLayers.Slots.EpbsViews
public import ConsensusLeanLayers.Slots.EpbsReady
public import ConsensusLeanLayers.Slots.EpbsAsks
public import ConsensusLeanLayers.Slots.EpbsGoodObligations
public import ConsensusLeanLayers.Slots.EpbsShownObligations
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RoleRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # In a good slot the payload is out

`fed_of`: if the payload of a block is out within a delay (`PayloadOut`), and more than half of the
payload committee that could vote is ready (`PayloadCommittee`), then the run on paper is `Fed`:
more members have the payload when they vote than all others that a next voter hears of, and every
next voter has it too. Then all vote for this payload in the next slot (`Check/EpbsNext`).

* A ready member votes (`ready_casts`), whatever its head is.
* Of the votes that a node has, those of members that are honest until the end of the slot are the
  ones that they cast (`payload_vote`).
* The payload and the votes arrive in a delay (`EpbsRelay`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **The payload of block `b` of slot `n + 1` is out**, in the run on paper. -/
@[expose] def FedIn (r : (epbsSystem ep V).Run) [Ordered r] (c W η : Time) (n : Nat) (b : Name r) : Prop :=
  ∃ tells A O, TodayEpbsQuick.Fed slot Slots.Name.root (bounds r) (heardRun r c W η) (mail r)
    (TodayEpbsQuick.memberLocks ep.k ep.c (committee r c W η) (bounds r) (parts r c W η).ballot (heardRun r c W η) (quick r)) n b tells A O

/-- **Member `x` finds head `H`** in slot `n`, in the run on paper. -/
@[expose] def FindsIn (r : (epbsSystem ep V).Run) [Ordered r] (c W η : Time) : V → Nat → Spot r → Prop :=
  Finds slot Slots.Name.root (bounds r) (heardRun r c W η) (mail r)
    (TodayEpbsQuick.memberLocks ep.k ep.c (committee r c W η) (bounds r) (parts r c W η).ballot (heardRun r c W η) (quick r))

/-- **What gets a payload in, at the moments of the engine**, from a slot on. -/
abbrev Takes (r : (epbsSystem ep V).Run) [Ordered r] (c W η : Time) (life g : Nat) : Prop :=
  TodayEpbsQuick.Taken (bounds r) (FedIn r c W η) (FindsIn r c W η) (heardRun r c W η) (outcome r c W η) (moments r) (display r) life g

omit [Nonempty V] in
private theorem update_eq (n : Nat) : updateTime r n = time r (4 * n + 6) := by unfold updateTime time; push_cast; ring

omit [Nonempty V] in
/-- **A member of the payload committee that is ready 2 delays into the slot votes.** -/
theorem ready_casts (hc : Faithful r) {n : Nat} {k : Fin (Fintype.card V)} (hk : k ∈ r.2.sel (.ptc (n + 1))) (hz : time r (4 * n + 6) ≤ r.2.horizon)
    (hr : r.2.point.Ready (delays r.2 (epbsAdvert ep).params.catchUp) (r.2.key k) (time r (4 * n + 6))) :
    ∃ j y, CastIn (sp := paramsOf r (r.2.key k)) (eventLog r (r.2.key k) j) (.ptc y) ∧ y.slot = n + 1 := by
  have hv := hc.exec
  set x := r.2.key k
  have hy : ReadyRead ep r x (updateTime r n) := by rw [update_eq]; exact ⟨mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le, hz, hr⟩
  obtain ⟨g, hg, hjoin⟩ := update_tick hv hy le_rfl (by linarith [r.1.ΔAC_pos])
  let L := Reads.atCut r x g
  let sp := Family.params L
  let d := updateTime r n
  let L' := (Model.protoOf (epbsFamily ep) r.1).clock L d (Model.mempool r.2.inbox x d)
  let Φ := Goldilocks.Node.frame L.node
  let A := L'.node.ac
  let z := (epbsAC sp).onTick L.key A Φ d
  have hlog : (eventLog r x g)[0]? = some ⟨.duty (.tick d), .ac ⟨.tick, Φ, z.2⟩, A, z.1⟩ := by
    rw [← List.head?_eq_getElem?]
    exact eventLog_tick_first r x g d hg (hv.tick_awake x d (List.mem_of_getElem? hg)) (localDuty_selected hv x)
  have hslot : sp.slot d = n + 1 := slot_updateTime L n
  have ht : d = sp.ts (sp.slot d) + 2 * sp.Δ := by
    rw [hslot]
    change 4 * r.1.ΔAC * n + 6 * r.1.ΔAC = 4 * r.1.ΔAC * ((n + 1 : Nat) : Int) + 2 * r.1.ΔAC
    push_cast; ring
  have hmay : (eraseState A).mayPtc (n + 1) := by
    change L.node.ac.mayPtc (n + 1) = true
    rw [(roles_atCut r x g).2]
    refine decide_eq_true ?_
    rw [show r.2.ownKey x = k from r.2.key.symm_apply_apply k]
    exact hk
  obtain ⟨em, hem, hmsg⟩ := tick_ptc (sp := sp) (A := eraseState A) (Φ := eraseFrame Φ) L.key hjoin hslot ht hmay (sampledSlot_ne hv hg)
  exact ⟨g, _, ⟨_, List.mem_of_getElem? hlog, _, rfl, em, hem, hmsg⟩, rfl⟩

/-- **Who votes on a payload finds a head and reports it**, also in the run on paper. -/
theorem caster_finds [Ordered r] (hc : Faithful r) (ho : (honest r).Nonempty) (c W η : Time) {n k : Nat} {x : V} {y : PtcVote (Fintype.card V)} (hcast : CastIn (sp := paramsOf r x) (eventLog r x k) (.ptc y)) (hs : y.slot = n + 1) :
    ∃ H, FindsIn r c W η x (n + 1) H ∧ (reports r y.target).1 = H.block ∧ ((reports r y.target).2 = true ↔ ⟨H.block, .paid⟩ ∈ (run r c W η).has x (4 * (n + 1) + 2)) := by
  unfold FindsIn
  rw [heard_member]
  exact caster_reports c W η hc ho hcast hs _ (start_member hc c W η (caster_up c W η hc hcast hs).1)

/-- **The vote of a member that is honest until the end of its slot** is the one that it cast, at whatever node one finds it before the next voters have voted. -/
theorem payload_vote [Ordered r] (hc : Faithful r) {w : V} {s d : Nat} (hd : d ≤ 5) {x : V} {z : Name r × Bool} (h : (x, z) ∈ (mail r).votes w s d) :
    r.2.ownKey x ∈ r.2.sel (.ptc s) ∧ (r.2.point.HonestAt x (time r (4 * s + 5)) → ∃ k y, CastIn (sp := paramsOf r x) (eventLog r x k) (.ptc y) ∧ y.slot = s ∧ z = reports r y.target) := by
  have hv := hc.exec
  obtain ⟨y, t, hy, ht, hs, e⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨i, W⟩ := within_at hc w (4 * s + d)
  have hin := W.ptc hy
  have hH : Holds (Reads.atCut r w i).node.ac (.ptc y) := .inr ⟨y, t, rfl, hin⟩
  have hkey : y.signer = r.2.ownKey (r.2.key y.signer) := (r.2.key.symm_apply_apply y.signer).symm
  refine ⟨by rw [← hkey, ← hs]; exact held_seat hv hH rfl, fun hh => ?_⟩
  have hle : r.2.cutTime i ≤ time r (4 * s + 5) := by
    rcases i with _ | l
    · exact absurd hin (by change _ ∉ ([] : List _); exact List.not_mem_nil)
    · exact (W.time l (Nat.lt_succ_self l)).trans (time_mono (by omega))
  obtain ⟨k, -, hk⟩ := held_cast hv W.len hH (congrArg some hkey) fun hf => hh (r.2.point.faultyAt_mono hle hf)
  exact ⟨k, y, hk, hs, rfl⟩

/-- **A payload that is out arrives with its block** within a delay, unless finality at the node is against the block. -/
theorem payload_there [Ordered r] (hc : Faithful r) (ho : (honest r).Nonempty) {g : Time} (P : Prompt r g r.2.horizon) {n i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hBs : B.slot = n + 1)
    (hg : g ≤ time r (4 * (n + 1) + 1)) (out : PayloadOut r.2 B) {w : V} {T : Nat} (h1 : 4 * (n + 1) + 1 ≤ T) (hT : time r (T + 1) ≤ r.2.horizon)
    (hw : r.2.point.HonestAt w (time r (T + 1))) (haw : r.2.point.AwakeOnClosed w (time r T) (time r (T + 1))) (hroot : (atTick r w (T + 1)).root ≤ (⟨⟨B.root⟩, .open⟩ : Spot r)) :
    (⟨⟨B.root⟩, .paid⟩ : Spot r) ∈ (atTick r w (T + 1)).has := by
  have hv := hc.exec
  have t1 : 4 * r.1.ΔAC * ((n : Time) + 1) + r.1.ΔAC = time r (4 * (n + 1) + 1) := by unfold time; push_cast; ring
  have hg := hg.trans (time_mono h1)
  obtain ⟨v, l, E, ⟨hl, hh⟩, hlt, hE, hb⟩ := out (by rw [hBs]; push_cast; rw [t1]; exact (time_mono (by omega)).trans hT)
  rw [hBs] at hlt
  push_cast at hlt
  rw [t1] at hlt
  obtain ⟨j, hj, hs⟩ := Family.envelope_admitted hv v hE
  have hjl : evtTime r j ≤ time r T := by
    rcases l with _ | l
    · omega
    · exact ((evtTime_mono hv (Nat.le_of_lt_succ hj) hl).trans hlt).trans (time_mono h1)
  obtain ⟨u, hu⟩ := id hE
  have hgen : E.root ≠ ep.genesisRoot := by
    obtain ⟨t, h, -⟩ := good_cut hc ho v l
    exact (h.fine.envelopes _ hu).2.1
  obtain ⟨a1, a2⟩ := envelope_arrives hc P hs hgen hjl hg (sub_le_self _ (by norm_num) |>.trans hT) hT hw haw
  have hacc := (proposed_own_accept hv hc.digests hB (by omega)).1
  refine ⟨B, block_arrives hc P hacc ?_ hg (sub_le_self _ (by norm_num) |>.trans hT) hT hw haw (TodayEpbs.block_le hroot), rfl, fun _ => ⟨E, a1, hb, a2⟩⟩
  rw [evtTime_of_getElem hB.1]
  refine le_trans (le_of_eq ?_) (time_mono (r := r) (show 4 * (n + 1) ≤ T by omega))
  change 4 * r.1.ΔAC * (B.slot : Time) = _
  rw [hBs]; unfold time; push_cast; ring

/-- **In a good slot the payload is out**, and the committee says so. -/
theorem fed_of [Ordered r] (hc : Faithful r) (ho : (honest r).Nonempty) {g c W η : Time} (hW : 4 * r.1.ΔAC ≤ W) (P : Prompt r g r.2.horizon) {n i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hBs : B.slot = n + 1)
    (hg : g ≤ time r (4 * (n + 1) + 1)) (hz : time r (4 * (n + 1) + 6) ≤ r.2.horizon) (out : PayloadOut r.2 B) (com : PayloadCommittee r.2 (n + 1)) :
    FedIn r c W η n ⟨B.root⟩ := by
  classical
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  have e6 : 4 * n + 6 = 4 * (n + 1) + 2 := by ring
  have at_time : ∀ d : Nat, 4 * r.1.ΔAC * ((n + 1 : Nat) : Time) + (d : Time) * r.1.ΔAC = time r (4 * (n + 1) + d) := fun d => by unfold time; push_cast; ring
  have t1 := at_time 1
  have t2 := at_time 2
  have t5 := at_time 5
  push_cast at t1 t2 t5
  rw [one_mul] at t1
  let Cast : V → Prop := fun x => ∃ k y, CastIn (sp := paramsOf r x) (eventLog r x k) (.ptc y) ∧ y.slot = n + 1
  let A : Set V := {x | Cast x ∧ r.2.point.HonestAt x (time r (4 * (n + 1) + 5))}
  let O : Set V := {x | x ∉ A ∧ r.2.ownKey x ∈ r.2.sel (.ptc (n + 1)) ∧ (r.2.point.HonestAt x (time r (4 * (n + 1) + 5)) → Cast x)}
  -- what a member of `A` says
  have tells : ∀ {x k y}, CastIn (sp := paramsOf r x) (eventLog r x k) (.ptc y) → y.slot = n + 1 → (members r c W η).tells (n + 1) x = reports r y.target := fun {x k y} hcast hs => by
    have : Nonempty Sample := ⟨⟨0, 0, false⟩⟩
    have h3 := released_ptc hv hcast
    rw [hs] at h3
    exact congrArg (reports r) h3
  have only : ∀ {w d}, d ≤ 5 → ∀ x ∈ A, ∀ z, (x, z) ∈ (mail r).votes w (n + 1) d → z = (members r c W η).tells (n + 1) x := fun hd x hx z hz' => by
    obtain ⟨k, y, h1, h2, e⟩ := (payload_vote hc hd hz').2 hx.2
    exact e.trans (tells h1 h2).symm
  have when : ∀ {x k y}, CastIn (sp := paramsOf r x) (eventLog r x k) (.ptc y) → y.slot = n + 1 → evtTime r k = time r (4 * n + 6) ∧ r.2.point.HonestAt x (time r (4 * n + 6)) ∧ r.2.point.AwakeOnClosed x (time r (4 * n)) (time r (4 * n + 6)) :=
    fun h1 h2 => cast_when hc h1 h2
  have voter : ∀ {w}, w ∈ (heardRun r c W η).voters (n + 2) → r.2.point.HonestAt w (time r (4 * (n + 1) + 3)) ∧ r.2.point.AwakeOnClosed w (time r (4 * (n + 1))) (time r (4 * (n + 1) + 3)) := fun {w} hw => by
    have h3 := up_mono c W η hv (n + 1) (show 3 ≤ 5 by omega) (voter_up c W η hc hW (n + 1) hw)
    obtain ⟨a1, a2, -⟩ := up_is h3 (by omega)
    exact ⟨a1, a2⟩
  refine ⟨(members r c W η).tells (n + 1), A, O, ⟨?_, ?_, ?_, ?_, ?_, fun w _ x hx z hz' => only le_rfl x hx z hz', ?_, ?_⟩⟩
  · -- the committee: `F` could vote, and `R` is ready
    have t0 : 4 * r.1.ΔAC * ((n + 1 : Nat) : Time) + 6 * r.1.ΔAC ≤ r.2.horizon := (le_of_eq (by unfold time; push_cast; ring)).trans hz
    have clamp : ∀ {D : Time}, D ≤ 6 * r.1.ΔAC → r.2.point.lookAhead D (4 * r.1.ΔAC * ((n + 1 : Nat) : Time)) = 4 * r.1.ΔAC * ((n + 1 : Nat) : Time) + D := fun {D} hD => min_eq_left (by change _ + D ≤ r.2.horizon; linarith)
    unfold PayloadCommittee at com
    simp only [clamp (show 2 * r.1.ΔAC ≤ 6 * r.1.ΔAC by linarith), clamp (show 5 * r.1.ΔAC ≤ 6 * r.1.ΔAC by linarith)] at com
    push_cast at com
    rw [t2, t5] at com
    set F := (r.2.sel (.ptc (n + 1))).filter fun k => r.2.point.HonestAt (r.2.key k) (time r (4 * (n + 1) + 5)) → r.1.awake (r.2.key k) (time r (4 * (n + 1) + 2)) = true
    set R := (r.2.sel (.ptc (n + 1))).filter fun k => r.2.point.Ready (delays r.2 (epbsAdvert ep).params.catchUp) (r.2.key k) (time r (4 * (n + 1) + 2)) ∧ r.2.point.HonestAt (r.2.key k) (time r (4 * (n + 1) + 5))
    have h1 : R.card ≤ A.ncard := by
      rw [← Finset.card_map r.2.key.toEmbedding, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _)
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
      obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 hk
      obtain ⟨j, y, a4, a5⟩ := ready_casts hc a1 (e6 ▸ (time_mono (by omega)).trans hz) (e6 ▸ a2)
      exact ⟨⟨j, y, a4, a5⟩, a3⟩
    have h2 : (A ∪ O).ncard ≤ F.card := by
      rw [← Finset.card_map r.2.key.toEmbedding, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _)
      have hx : r.2.ownKey x ∈ r.2.sel (.ptc (n + 1)) ∧ (r.2.point.HonestAt x (time r (4 * (n + 1) + 5)) → Cast x) := by
        rcases hx with ⟨⟨k, y, a1, a2⟩, -⟩ | hx
        · obtain ⟨-, -, hmay, -⟩ := (event_casts hv x k).own _ a1
          refine ⟨?_, fun _ => ⟨k, y, a1, a2⟩⟩
          have h4 : decide (r.2.ownKey x ∈ r.2.sel (.ptc y.slot)) = true := (congrFun (roles_atCut r x k).2 _).symm.trans hmay
          rw [a2] at h4
          exact of_decide_eq_true h4
        · exact hx.2
      have hkx : r.2.key (r.2.ownKey x) = x := r.2.key.apply_symm_apply x
      refine Finset.mem_coe.2 (Finset.mem_map.2 ⟨r.2.ownKey x, Finset.mem_filter.2 ⟨hx.1, fun hh => ?_⟩, hkx⟩)
      rw [hkx] at hh ⊢
      obtain ⟨k, y, a1, a2⟩ := hx.2 hh
      exact (when a1 a2).2.2 _ (time_mono (by omega)) (time_mono (by omega))
    rw [Set.ncard_union_eq (Set.disjoint_left.2 fun x h h' => h'.1 h) (Set.toFinite _) (Set.toFinite _)] at h2
    omega
  · rintro x ⟨⟨k, y, h1, h2⟩, -⟩
    exact caster_up c W η hc h1 h2
  · rintro x ⟨⟨k, y, h1, h2⟩, -⟩
    rw [tells h1 h2]
    exact caster_finds hc ho c W η h1 h2
  · rintro x ⟨⟨k, y, h1, h2⟩, -⟩ hroot
    obtain ⟨-, a1, a2⟩ := when h1 h2
    have := payload_there (w := x) (T := 4 * (n + 1) + 1) hc ho P hB hBs hg out le_rfl ((time_mono (by omega)).trans hz) (e6 ▸ a1) (fun u a b => a2 u ((time_mono (by omega)).trans a) (e6 ▸ b))
    rw [← at_eq (r := r) (by omega)] at this
    exact this hroot
  · rintro w hw x hx
    obtain ⟨⟨k, y, h1, h2⟩, hh⟩ := hx
    obtain ⟨a0, -, -⟩ := when h1 h2
    obtain ⟨b1, b2⟩ := voter hw
    have hsend : SendOrAdmitAt r x k (.ptc y) := by
      obtain ⟨e, he, a, ha, m, hm, hmy⟩ := id h1
      exact ⟨trivial, (cast_event hv h1).1, e, he, a, ha, .inl ⟨m, hm, hmy⟩⟩
    have hkey : r.2.key y.signer = x := by
      rw [show y.signer = r.2.ownKey x from ((event_casts hv x k).own _ h1).1]
      exact r.2.key.apply_symm_apply x
    have h3 := ptc_arrives (T := 4 * (n + 1) + 2) (w := w) hc P hsend h2 (a0.trans (by rw [e6])).le (by omega) (by omega) (hg.trans (time_mono (by omega))) ((sub_le_self _ (by norm_num)).trans ((time_mono (by omega)).trans hz)) ((time_mono (by omega)).trans hz) b1 b2
    rw [hkey, ← tells h1 h2, ← at_eq (r := r) (T := 4 * (n + 1) + 2 + 1) (by omega)] at h3
    refine h3.resolve_right ?_
    rintro ⟨z, z', h4, h5, h6⟩
    exact h6 ((only (d := 3) (by omega) x ⟨⟨k, y, h1, h2⟩, hh⟩ z h4).trans (only (d := 3) (by omega) x ⟨⟨k, y, h1, h2⟩, hh⟩ z' h5).symm)
  · rintro w hw x z hz'
    by_cases hA : x ∈ A
    · exact .inl hA
    · obtain ⟨h1, h2⟩ := payload_vote hc le_rfl hz'
      exact .inr ⟨hA, h1, fun hh => let ⟨k, y, h3, h4, _⟩ := h2 hh; ⟨k, y, h3, h4⟩⟩
  · rintro w hw hroot
    obtain ⟨b1, b2⟩ := voter hw
    have := payload_there (w := w) (T := 4 * (n + 1) + 2) hc ho P hB hBs hg out (by omega) ((time_mono (by omega)).trans hz) b1 (fun u a b => b2 u ((time_mono (by omega)).trans a) b)
    rw [← at_eq (r := r) (by omega)] at this
    exact this hroot

end Consensus.Layers.Slots.EpbsRun
end
