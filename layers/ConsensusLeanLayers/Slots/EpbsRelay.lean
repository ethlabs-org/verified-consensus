module
public import ConsensusLeanLayers.Slots.EpbsBlocks
public import ConsensusLeanLayers.Slots.EpbsKnows
import ConsensusLeanLayers.Check.EpbsWalk
import ConsensusLeanLayers.Slots.EpbsAdds
import ConsensusLeanLayers.Slots.EpbsMessages
import ConsensusLeanLayers.Slots.EpbsProgRun
import ConsensusLeanLayers.Slots.EpbsProposals
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.CallSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NetDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring

public section

/-! # What one ePBS node has, the others have one delay later

As long as the network keeps its deadlines (`Prompt`). A node passes on all that it takes, in the
event in which it takes it: votes, votes of the payload committee, blocks and payloads. So it does
not matter if it falls asleep right after. What the network owes and what a node then does with a
message is proved in the library (`Lemmas/Service`, `Lemmas/Healing/HeadRelayRun`). Here it is said
at the full delays at which the paper level reads its nodes. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-! ## The network -/

/-- **The network keeps its deadlines** from time `g` on, up to time `cut`: what an honest node sends arrives within one delay after `a`, for each `a ≥ g` at or after the sending. -/
@[expose] def Prompt (r : (epbsSystem ep V).Run) (g cut : Time) : Prop :=
  ∃ dl, r.2.log.Delivers r.2.point dl cut ∧ ∀ a, g ≤ a → dl a = a + r.1.ΔAC - 1

theorem prompt_of_psync {g : Time} (h : r.2.log.PSync r.2.point g) : Prompt r g r.2.horizon :=
  ⟨_, h, fun a ha => by rw [max_eq_left ha]; rfl⟩

theorem prompt_of_syncUntil {b : Time} (h : r.2.log.SyncUntil r.2.point b) (g : Time) : Prompt r g b := ⟨_, h, fun _ _ => rfl⟩

/-- An honest node sends only while it is honest. -/
theorem sends_honest (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat} {t : Time} (h : r.2.SendsAt v j t) : r.2.point.HonestAt v t :=
  h.elim (fun h => (show r.2.ExecutionValid from hv).honest_only _ (List.mem_of_getElem? h)) fun ⟨_, h⟩ => (show r.2.ExecutionValid from hv).honest_only _ (List.mem_of_getElem? h)

private theorem accept_honest (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat} {B : Beacon (Fintype.card V)} (h : AcceptAt r x i B) : r.2.point.HonestAt x (evtTime r i) := by
  obtain ⟨-, e, he, -⟩ := h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
  obtain ⟨-, -, -, -, -, h⟩ := call_event hv hj
  exact h

/-- **A message that an honest node sent or took reaches a call of every other node.** -/
private theorem called (hv : (epbsSystem ep V).Valid r) {g cut : Time} (P : Prompt r g cut) {x : V} {i : Nat} {m : Message (Fintype.card V)} (hs : SendOrAdmitAt r x i m) {y : V} {a : Time} (ha : evtTime r i ≤ a) (hg : g ≤ a)
    (hcut : a + r.1.ΔAC - 1 ≤ cut) (hhor : a + r.1.ΔAC ≤ r.2.horizon) (hy : r.2.point.HonestAt y (a + r.1.ΔAC)) (haw : r.2.point.AwakeOnClosed y a (a + r.1.ΔAC)) :
    ∃ k, MsgCallAt r y k m ∧ evtTime r k < a + r.1.ΔAC := by
  obtain ⟨dl, hd, e⟩ := P
  have e := e a hg
  have hΔ : 1 ≤ r.1.ΔAC := r.1.ΔAC_pos
  have hle : dl a ≤ a + r.1.ΔAC := by rw [e]; linarith
  obtain ⟨k, h1, h2⟩ := msgCall_of_delivers hv hd (sends_honest hv (released_of_sendOrAdmit hs)) hs ha (by rw [e]; linarith) (by rw [e]; exact hcut) (hle.trans hhor)
    (honestAt_of_le hle hy) fun u a b => haw u a (b.trans hle)
  exact ⟨k, h1, by rw [e] at h2; linarith⟩

/-! ## Times -/

variable [Nonempty V]

theorem slot_lt {t : Time} {n : Nat} (h0 : 0 ≤ t) (h : t < time r (4 * n)) : (params r).slot t < n := by
  have hΔ := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  have hq := Int.ediv_nonneg h0 h4.le
  have e : ∀ n : Nat, time r (4 * n) = n * (4 * r.1.ΔAC) := fun n => by unfold time; push_cast; ring
  have h1 : time r (4 * (t / (4 * r.1.ΔAC)).toNat) ≤ t := by
    rw [e, Int.toNat_of_nonneg hq]; exact Int.ediv_mul_le t h4.ne'
  have h2 : t < time r (4 * ((t / (4 * r.1.ΔAC)).toNat + 1)) := by
    rw [e, Nat.cast_add, Int.toNat_of_nonneg hq]; exact Int.lt_ediv_add_one_mul_self t h4
  rw [slot_at h1 h2]
  have h3 := h1.trans_lt h
  rw [e, e] at h3
  exact_mod_cast lt_of_mul_lt_mul_right h3 h4.le

theorem start_of_slot {t : Time} {n : Nat} (h0 : 0 ≤ t) (h : n ≤ (params r).slot t) : time r (4 * n) ≤ t :=
  not_lt.1 fun hlt => absurd h (not_le.2 (slot_lt h0 hlt))

/-! ## Where it comes from -/

/-- **All that is there at moment `m`, the node has after its first `i` events**, and these are over by time `T`. -/
structure Within (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (T : Nat) (m : Moment r) : Prop where
  len : i ≤ r.2.events.length
  time : ∀ k < i, evtTime r k ≤ time r T
  tree : m.fg.tree ⊆ (Reads.atCut r v i).node.fg.tree
  heads : m.ac.heads ⊆ (Reads.atCut r v i).node.ac.heads
  ptc : m.ac.ptc ⊆ (Reads.atCut r v i).node.ac.ptc
  envelopes : m.ac.envelopes ⊆ (Reads.atCut r v i).node.ac.envelopes

theorem Within.mono {v : V} {i T T' : Nat} {m : Moment r} (h : Within r v i T m) (hT : T ≤ T') : Within r v i T' m :=
  { h with time := fun k hk => (h.time k hk).trans (time_mono hT) }

theorem within_at [Ordered r] (hc : Faithful r) (v : V) (T : Nat) : ∃ i, Within r v i T (EpbsRun.at r v T) := by
  have hv := hc.exec
  rcases at_cases (r := r) v T with ⟨h4, h⟩ | ⟨-, e⟩
  · obtain ⟨k, j, e, ℓ, E⟩ := early_of hv h
    obtain ⟨ev, hev, -⟩ := call_event hv E.entry
    have hk := (List.getElem?_eq_some_iff.1 hev).1
    have K := call_kept hv E.entry E.call E.move
    have hlt := E.before
    rw [show 4 * (T / 4) + 1 = T by omega] at hlt
    rw [E.is]
    exact ⟨k + 1, hk, fun l hl => (evtTime_mono hv (Nat.lt_succ_iff.1 hl) hk).trans hlt.le, (before_end hc hk E.honest j).1, fun x hx => K.2.1.1 x hx, fun x hx => K.2.2.1 x hx, fun x hx => K.1.2.1.1 x hx⟩
  · rw [e]
    refine ⟨cut r T, List.countP_le_length, fun k hk => ?_, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
    have hkl := hk.trans_le List.countP_le_length
    have he := List.getElem?_eq_getElem hkl
    rw [evtTime_of_getElem he]
    exact ((lt_cut hv he).1 hk).elim le_of_lt fun h => h.1.le

omit [Nonempty V] in
theorem head_source (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat} {y : HeadVote (Fintype.card V)} {u : Time} (h : (y, u) ∈ (Reads.atCut r v i).node.ac.heads) :
    ∃ j < i, SendOrAdmitAt r v j (.head y) ∧ u = evtTime r j := by
  obtain ⟨l, hl, h1, h2⟩ := exists_first_step (P := fun i => (y, u) ∈ (Reads.atCut r v i).node.ac.heads) (fun h => List.not_mem_nil h) h
  exact ⟨l, hl, Family.admitted_event hv v l h2 h1⟩

omit [Nonempty V] in
private theorem block_source (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat} {A : Beacon (Fintype.card V)} (h : A ∈ (Reads.atCut r v i).node.fg.tree) :
    A ∈ (Reads.atCut r v 0).node.fg.tree ∨ ∃ j < i, AcceptAt r v j A :=
  (Family.tree_first v h).imp id fun ⟨j, hj, h1, h2⟩ => ⟨j, hj, (Family.new_block hv v h1 h2).1⟩

/-! ## Votes arrive -/

omit [Nonempty V] in
/-- A call with a message is in a tick or a delivery. -/
private theorem call_sends {y : V} {k : Nat} {m : Message (Fintype.card V)} (h : MsgCallAt r y k m) :
    ∃ ℓ e, e ∈ eventLog r y k ∧ e.cut = .ac ℓ ∧ (ℓ.call = .message m ∨ ∃ em ∈ ℓ.emits, em.msg = m) ∧ Family.Sends r y k := by
  obtain ⟨ℓ, ⟨-, e, he, hl⟩, h⟩ := h
  refine ⟨ℓ, e, he, hl, h, Family.sends_of_entry he fun hs => ?_⟩
  obtain ⟨h1, h2⟩ := Family.silent_iff.1 hs ℓ hl
  rcases h with h | ⟨em, hm, -⟩
  · exact h1 _ h
  · rw [h2] at hm; cases hm

omit [Nonempty V] in
private theorem sends_cut (hv : (epbsSystem ep V).Valid r) {y : V} {k T : Nat} (h : Family.Sends r y k) : k < cut r T ↔ evtTime r k < time r T := by
  obtain ⟨t, h | ⟨o, h⟩⟩ := Family.sends_iff.1 h <;>
  · rw [lt_cut hv h, evtTime_of_getElem h]
    exact ⟨fun h => h.resolve_right fun h => by have h := h.2; simp [Model.Event.phase] at h, .inl⟩

omit [Nonempty V] in
/-- A node that is up from the start of slot `s` keeps what it takes in the slot. -/
private theorem no_restart_since (hv : (epbsSystem ep V).Valid r) {y : V} {s T k : Nat} (haw : r.2.point.AwakeOnClosed y (time r (4 * s)) (time r T)) (hk : Family.Sends r y k) (h0 : time r (4 * s) ≤ evtTime r k) :
    ∀ j, k + 1 ≤ j → j < cut r T → ∀ w, r.2.events[j]? ≠ some (.restart y w) := by
  intro j h1 h2 w
  have hjl := h2.trans_le List.countP_le_length
  have he := List.getElem?_eq_getElem hjl
  have hcut : cut r (4 * s) ≤ j := (not_lt.1 fun h => absurd ((sends_cut hv hk).1 h) (not_lt.2 h0)).trans (by omega)
  refine no_restart hv (T := 4 * s) (t := time r T) haw hcut ?_ w
  rw [evtTime_of_getElem he]
  exact ((lt_cut hv he).1 h2).elim le_of_lt fun h => h.1.le

section Arrive

variable {g cutoff : Time} {s T : Nat} {w : V}

/-- **A vote that a node sent or took by time `T`, another node has at time `T + 1`**, if it is awake since the slot of the vote began, or two other votes of the same sender. -/
theorem head_arrives (hc : Faithful r) (P : Prompt r g cutoff) {x : V} {i : Nat} {y : HeadVote (Fintype.card V)} (hs : SendOrAdmitAt r x i (.head y)) (hy : y.slot = s) (hi : evtTime r i ≤ time r T) (h4 : 4 * s ≤ T) (h6 : T + 1 ≤ 4 * s + 6)
    (hg : g ≤ time r T) (hcut : time r (T + 1) - 1 ≤ cutoff) (hhor : time r (T + 1) ≤ r.2.horizon) (hw : r.2.point.HonestAt w (time r (T + 1))) (haw : r.2.point.AwakeOnClosed w (time r (4 * s)) (time r (T + 1))) :
    (r.2.key y.signer, target r s y.target) ∈ (atTick r w (T + 1)).heads s ∨ r.2.key y.signer ∈ votedTwice ((atTick r w (T + 1)).heads s) := by
  have hv := hc.exec
  have hT : time r (T + 1) = time r T + r.1.ΔAC := by unfold time; push_cast; ring
  obtain ⟨k, hk, hlt⟩ := called hv P hs hi hg (by rw [← hT]; exact hcut) (by rw [← hT]; exact hhor) (by rw [← hT]; exact hw) (by rw [← hT]; exact fun u a b => haw u ((time_mono h4).trans a) b)
  rw [← hT] at hlt
  obtain ⟨ℓ, e, he, hl, hcase, hsend⟩ := call_sends hk
  have hkl := hsend.lt_length
  have h0 := (Family.cutTime_succ_mem hv hkl).1
  -- the call is in the slot of the vote or later
  have hslot : y.slot ≤ (params r).slot (evtTime r k) := by
    rcases hcase with h | ⟨em, h1, h2⟩
    · exact (eventLog_ballot_slot hv he hl).1 y h
    · exact ((event_casts hv w k).own (.head y) ⟨e, he, ℓ, hl, em, h1, h2⟩).2.1.le
  have hstart := start_of_slot h0 (hy ▸ hslot)
  have hlate : (params r).slot (evtTime r k) ≤ y.slot + 1 := by
    rw [hy]
    exact Nat.lt_succ_iff.1 (slot_lt h0 (hlt.trans_le (time_mono (by omega))))
  have F := hsend.frame hv
  have I := Family.poolInv hv w k
  have hin := F.hit (Family.poolBound_atCut hv w hkl I) (Family.poolInv_iff.1 I).1 y hlate e he (Family.headEntry_iff.2 ⟨ℓ, hl, hcase⟩)
  have hkc : k + 1 ≤ cut r (T + 1) := (sends_cut hv hsend).2 hlt
  have hin := hin.mono (Family.heads_persist hv w hkc (no_restart_since hv haw hsend hstart))
  have mem : ∀ z : HeadVote (Fintype.card V), z.slot = s → (∃ u ≤ evtTime r k, (z, u) ∈ (Reads.atCut r w (cut r (T + 1))).node.ac.heads) → (r.2.key z.signer, target r s z.target) ∈ (atTick r w (T + 1)).heads s :=
    fun z hz ⟨u, hu, h⟩ => ⟨z, u, h, hu.trans_lt (hlt.trans_le (time_mono h6)), hz, rfl⟩
  rcases AC.headIn_iff.1 hin with h | ⟨a, b, hab, -, -, a1, b1, a2, b2, ha, hb⟩
  · exact .inl (mem y hy h)
  · refine .inr ⟨target r s a.target, target r s b.target, ?_, ?_, fun h => hab ?_⟩
    · rw [← a1]; exact mem a (a2.trans hy) ha
    · rw [← b1]; exact mem b (b2.trans hy) hb
    · obtain ⟨_, _, _⟩ := a
      obtain ⟨_, _, _⟩ := b
      dsimp only at a1 b1 a2 b2 h
      rw [a1, b1, a2, b2, target_injective s h]

/-- **So does a vote of the payload committee.** -/
theorem ptc_arrives (hc : Faithful r) (P : Prompt r g cutoff) {x : V} {i : Nat} {y : PtcVote (Fintype.card V)} (hs : SendOrAdmitAt r x i (.ptc y)) (hy : y.slot = s) (hi : evtTime r i ≤ time r T) (h4 : 4 * s ≤ T) (h6 : T + 1 ≤ 4 * s + 6)
    (hg : g ≤ time r T) (hcut : time r (T + 1) - 1 ≤ cutoff) (hhor : time r (T + 1) ≤ r.2.horizon) (hw : r.2.point.HonestAt w (time r (T + 1))) (haw : r.2.point.AwakeOnClosed w (time r (4 * s)) (time r (T + 1))) :
    (r.2.key y.signer, reports r y.target) ∈ (atTick r w (T + 1)).payloads s ∨ r.2.key y.signer ∈ votedTwice ((atTick r w (T + 1)).payloads s) := by
  have hv := hc.exec
  have hT : time r (T + 1) = time r T + r.1.ΔAC := by unfold time; push_cast; ring
  obtain ⟨k, hk, hlt⟩ := called hv P hs hi hg (by rw [← hT]; exact hcut) (by rw [← hT]; exact hhor) (by rw [← hT]; exact hw) (by rw [← hT]; exact fun u a b => haw u ((time_mono h4).trans a) b)
  rw [← hT] at hlt
  obtain ⟨ℓ, e, he, hl, hcase, hsend⟩ := call_sends hk
  have hkl := hsend.lt_length
  have h0 := (Family.cutTime_succ_mem hv hkl).1
  have hslot : y.slot ≤ (params r).slot (evtTime r k) := by
    rcases hcase with h | ⟨em, h1, h2⟩
    · exact (eventLog_ballot_slot hv he hl).2 y h
    · exact ((event_casts hv w k).own (.ptc y) ⟨e, he, ℓ, hl, em, h1, h2⟩).2.1.le
  have hstart := start_of_slot h0 (hy ▸ hslot)
  have hlate : (params r).slot (evtTime r k) ≤ y.slot + 1 := by
    rw [hy]
    exact Nat.lt_succ_iff.1 (slot_lt h0 (hlt.trans_le (time_mono (by omega))))
  have F : Family.PtcFrame (evtTime r k) (Reads.atCut r w k) (Reads.atCut r w (k + 1)) (eventLog r w k) := by
    refine Family.PtcFrame.event w h0 ?_
    obtain ⟨t, h | ⟨o, h⟩⟩ := Family.sends_iff.1 hsend
    · exact .inl (by rw [evtTime_of_getElem h]; exact h)
    · exact .inr ⟨o, by rw [evtTime_of_getElem h]; exact h⟩
  have B := Family.poolBound_iff.1 (Family.poolBound_atCut hv w hkl (Family.poolInv hv w k))
  have hin := F.phit (Family.timeOk_iff.2 ⟨B.1, B.2.1⟩) (Family.ptcInv_iff.1 (Family.ptcInv hv w k)).1 y hlate e he (Family.ptcEntry_iff.2 ⟨ℓ, hl, hcase⟩)
  have hkc : k + 1 ≤ cut r (T + 1) := (sends_cut hv hsend).2 hlt
  have hin := AC.counts_mono hin (Family.ptc_persist hv w hkc (no_restart_since hv haw hsend hstart))
  have mem : ∀ z : PtcVote (Fintype.card V), z.slot = s → z ∈ ((Reads.atCut r w (cut r (T + 1))).node.ac.ptc : List _).map Prod.fst → (r.2.key z.signer, reports r z.target) ∈ (atTick r w (T + 1)).payloads s := by
    intro z hz h
    obtain ⟨⟨z', u⟩, h1, e⟩ := List.mem_map.1 h
    obtain rfl : z' = z := e
    exact ⟨z', u, h1, ((heard_before hv w (T + 1)).2 _ h1).trans_le (time_mono h6), hz, rfl⟩
  rcases hin with h | ⟨a, ha, b, hb, hab, a2, b2, a1, b1⟩
  · exact .inl (mem y hy h)
  · refine .inr ⟨reports r a.target, reports r b.target, ?_, ?_, fun h => hab ?_⟩
    · rw [← a1]; exact mem a (a2.trans hy) ha
    · rw [← b1]; exact mem b (b2.trans hy) hb
    · obtain ⟨_, _, _⟩ := a
      obtain ⟨_, _, _⟩ := b
      dsimp only at a1 b1 a2 b2 h
      rw [a1, b1, a2, b2, reports_injective hc h]

end Arrive

/-! ## Blocks and payloads arrive -/

section Blocks

variable [Ordered r] {g cutoff : Time} {T : Nat} {w : V}

/-- **A block that a node took by time `T`, another node has at time `T + 1`**, unless its root is against it. -/
theorem block_arrives (hc : Faithful r) (P : Prompt r g cutoff) {x : V} {i : Nat} {B : Beacon (Fintype.card V)} (hA : AcceptAt r x i B) (hi : evtTime r i ≤ time r T)
    (hg : g ≤ time r T) (hcut : time r (T + 1) - 1 ≤ cutoff) (hhor : time r (T + 1) ≤ r.2.horizon) (hw : r.2.point.HonestAt w (time r (T + 1))) (haw : r.2.point.AwakeOnClosed w (time r T) (time r (T + 1)))
    (hroot : (atTick r w (T + 1)).root.block ≤ (⟨B.root⟩ : Name r)) : B ∈ (atTick r w (T + 1)).fg.tree := by
  have hv := hc.exec
  have hx : r.2.ExecutionValid := hv
  have hT : time r (T + 1) = time r T + r.1.ΔAC := by unfold time; push_cast; ring
  have hle : time r T ≤ time r (T + 1) := time_mono (Nat.le_succ T)
  have h0 : ∀ T, 0 ≤ time r T := fun T => mul_nonneg (Int.natCast_nonneg T) r.1.ΔAC_pos.le
  -- the tick at this time
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (hx.tick_total w _ (h0 _) hhor hw (haw _ hle le_rfl))
  have hjt : evtTime r j = time r (T + 1) := evtTime_of_getElem hj
  have hcutj := atTick_eq hv hj
  have hil := hA.1
  have honx : r.2.point.HonestAt x (evtTime r i) := accept_honest hv hA
  have hB := Family.accept_tree hv hA
  have hstx := isStore_atCut (r := r) (y := x) (i := i + 1) hil (Family.cutTime_succ_mem hv hil).1 (fun l hl => evtTime_mono hv (Nat.lt_succ_iff.1 hl) hil) honx
  have hg' := good_atTick hv hw
  -- its root is below the block
  have hF : Goldilocks.Anc (FGProjection.RunCuts.HeldBlocks r) (Reads.atCut r w j).node.fg.F B := by
    have hFt := (Goldilocks.Store.cache_invariants _ _ _ _ hg'.fine.reach).1
    obtain ⟨A, hA', e, h⟩ := (hstx.below_iff (sound hc) hB).1 hroot
    obtain rfl : A = (atTick r w (T + 1)).fg.F := (sound hc).coherent.1 (hstx.sub hA') (hg'.honest hFt) e
    rw [hcutj]
    exact Goldilocks.Anc.mono (hstx.sub.trans honestBlocks_subset_held) h
  obtain ⟨dl, hd, e⟩ := P
  have hdl : deadline r w j (time r T) r.1.ΔAC ≤ time r (T + 1) := by
    refine (Family.deadline_le (S := time r T) fun l hl hR => ?_).trans (by rw [max_self, hT])
    -- a restart after time `T` would mean that it slept
    obtain ⟨u, hu⟩ := Family.restart_event hv hR
    rw [evtTime_of_getElem hu]
    by_contra hlt
    have hlt := not_le.1 hlt
    have hle' : u ≤ time r (T + 1) := by
      have := evtTime_mono hv hl (List.getElem?_eq_some_iff.1 hj).1
      rwa [evtTime_of_getElem hu, hjt] at this
    have h1 := (hx.restart_at_wake w u (List.mem_of_getElem? hu)).2.2
    have h2 := haw (u - 1) (Int.le_sub_one_of_lt hlt) ((Int.sub_le_self u (by decide)).trans hle')
    exact Bool.false_ne_true (h1.symm.trans h2)
  obtain ⟨m, hm, hBm, -⟩ := tree_by_deadline hv hc.digests hd e honx hA hi hg (y := w) (k := j) (by rw [hjt]; exact hw)
    (by rw [(event_path hv w hj rfl).choose_spec.choose_spec.1]; exact List.cons_ne_nil _ _) (hdl.trans hjt.ge) ((sub_le_sub_right hdl 1).trans hcut) hF
  have := held_atCut_mono w hm hBm
  rw [hcutj] at this
  exact this

omit [Ordered r] in
/-- **A payload that a node sent or took by time `T`, another node has at time `T + 1`.** -/
theorem envelope_arrives (hc : Faithful r) (P : Prompt r g cutoff) {v : V} {j : Nat} {p : Envelope (Fintype.card V)} (hs : SendOrAdmitAt r v j (.envelope p)) (hgen : p.root ≠ ep.genesisRoot) (hj : evtTime r j ≤ time r T)
    (hg : g ≤ time r T) (hcut : time r (T + 1) - 1 ≤ cutoff) (hhor : time r (T + 1) ≤ r.2.horizon) (hw : r.2.point.HonestAt w (time r (T + 1))) (haw : r.2.point.AwakeOnClosed w (time r T) (time r (T + 1))) :
    (atTick r w (T + 1)).ac.holds p ∧ (atTick r w (T + 1)).ac.sampled p := by
  have hv := hc.exec
  have hT : time r (T + 1) = time r T + r.1.ΔAC := by unfold time; push_cast; ring
  obtain ⟨k, hk, hlt⟩ := called hv P hs hj hg (by rw [← hT]; exact hcut) (by rw [← hT]; exact hhor) (by rw [← hT]; exact hw) (by rw [← hT]; exact haw)
  rw [← hT] at hlt
  obtain ⟨ℓ, e, he, hl, hcase, hsend⟩ := call_sends hk
  obtain ⟨u', hu'⟩ := ((hsend.frame hv).ehit p e he (Family.envEntry_iff.2 ⟨ℓ, hl, hcase⟩)).resolve_right hgen
  have hin := (cuts_add hv w ((sends_cut hv hsend).2 hlt)).1.2.1.1 _ hu'
  obtain ⟨t, -, ht⟩ := ((good_atTick hv hw).fine.envelopes _ hin).2.2
  exact ⟨⟨u', hin⟩, t, ht⟩

/-- **The place that a node had by time `T`, another node has at time `T + 1`**, unless its root is against it. With a payload it has the payload too. -/
theorem place_arrives (hc : Faithful r) (ho : (honest r).Nonempty) (P : Prompt r g cutoff) {v : V} {T₀ : Nat} (hT₀ : T₀ ≤ T) {X : Spot r} (hX : X ∈ (EpbsRun.at r v T₀).has)
    (hg : g ≤ time r T) (hcut : time r (T + 1) - 1 ≤ cutoff) (hhor : time r (T + 1) ≤ r.2.horizon) (hw : r.2.point.HonestAt w (time r (T + 1))) (haw : r.2.point.AwakeOnClosed w (time r T) (time r (T + 1)))
    (hroot : (atTick r w (T + 1)).root ≤ X) : X ∈ (atTick r w (T + 1)).has := by
  have hv := hc.exec
  have hT : time r (T + 1) = time r T + r.1.ΔAC := by unfold time; push_cast; ring
  obtain ⟨i, W⟩ := within_at hc v T₀
  have W := W.mono hT₀
  obtain ⟨A, hA, eA, hpay⟩ := hX
  have hroot := TodayEpbs.block_le hroot
  rw [← show (⟨A.root⟩ : Name r) = X.block from Slots.Name.ext eA] at hroot
  have G := good_atTick hv hw
  refine ⟨A, ?_, eA, fun hp => ?_⟩
  · rcases block_source hv (W.tree hA) with h | ⟨j, hj, h⟩
    · exact held_atCut_mono w (Nat.zero_le (cut r (T + 1))) (show A ∈ (Reads.atCut r w 0).node.fg.tree from h)
    · exact block_arrives hc P h (W.time j hj) hg hcut hhor hw haw hroot
  · obtain ⟨p, ⟨u, hu⟩, hb, hsam⟩ := hpay hp
    obtain ⟨j, hj, hs⟩ := Family.envelope_admitted hv v ⟨u, W.envelopes hu⟩
    have hgen : p.root ≠ ep.genesisRoot := by
      obtain ⟨t, h, -⟩ := good_cut hc ho v i
      exact (h.fine.envelopes _ (W.envelopes hu)).2.1
    obtain ⟨h1, h2⟩ := envelope_arrives hc P hs hgen (W.time j hj) hg hcut hhor hw haw
    exact ⟨p, h1, hb, h2⟩

end Blocks

end Consensus.Layers.Slots.EpbsRun
end
