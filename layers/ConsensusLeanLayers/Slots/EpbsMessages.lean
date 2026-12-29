module
public import ConsensusLeanLayers.Slots.EpbsGenuine
public import ConsensusLeanLayers.Slots.EpbsKeeps
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # Whose votes reach an ePBS node, and who is awake to vote

`seen_genuine` and `payloads_genuine` say that only members vote, in the committee of a slot and in
its payload committee, and that an honest member's vote is the one that it cast. `voter_up` and
`member_up` say that who votes was awake since the start of the slot before. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-! ## When a vote came -/

/-- **Each vote came in the event whose time it bears.** -/
theorem arrived (hv : (epbsSystem ep V).Valid r) (v : V) (i : Nat) :
    (∀ x ∈ ((Reads.atCut r v i).node.ac : State (Fintype.card V)).heads, ∃ k < r.2.events.length, evtTime r k = x.2 ∧ x ∈ ((Reads.atCut r v (k + 1)).node.ac : State (Fintype.card V)).heads) ∧
      ∀ x ∈ ((Reads.atCut r v i).node.ac : State (Fintype.card V)).ptc, ∃ k < r.2.events.length, evtTime r k = x.2 ∧ x ∈ ((Reads.atCut r v (k + 1)).node.ac : State (Fintype.card V)).ptc := by
  induction i with
  | zero => exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | succ i ih =>
    by_cases hr : ∃ t, r.2.events[i]? = some (.restart v t)
    · obtain ⟨t, he⟩ := hr
      obtain ⟨e1, e2⟩ := restart_pools hv he
      rw [e1, e2]
      exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
    · have h := (event_adds hv v i).2 fun t he => hr ⟨t, he⟩
      have now : ∀ {u}, At r v i u → i < r.2.events.length ∧ evtTime r i = u := fun ⟨ev, he, _, _, e⟩ => ⟨(List.getElem?_eq_some_iff.1 he).1, (evtTime_of_getElem he).trans e⟩
      exact ⟨fun x hx => (h.1.2 x hx).elim (ih.1 x) fun h => ⟨i, (now h).1, (now h).2, hx⟩, fun x hx => (h.2.2 x hx).elim (ih.2 x) fun h => ⟨i, (now h).1, (now h).2, hx⟩⟩

variable [Nonempty V]

/-- The same for the moments at which the level reads a node. -/
theorem arrived_at (hv : (epbsSystem ep V).Valid r) (v : V) (T : Nat) :
    (∀ x ∈ (EpbsRun.at r v T).ac.heads, ∃ k < r.2.events.length, evtTime r k = x.2 ∧ x ∈ ((Reads.atCut r v (k + 1)).node.ac : State (Fintype.card V)).heads) ∧
      ∀ x ∈ (EpbsRun.at r v T).ac.ptc, ∃ k < r.2.events.length, evtTime r k = x.2 ∧ x ∈ ((Reads.atCut r v (k + 1)).node.ac : State (Fintype.card V)).ptc := by
  rcases at_cases (r := r) v T with ⟨-, he⟩ | ⟨-, e⟩
  · obtain ⟨k, j, e, ℓ, E⟩ := early_of hv he
    have h := (call_kept hv E.entry E.call E.move).2
    rw [E.is]
    exact ⟨fun x hx => (arrived hv v (k + 1)).1 x (h.1.1 x hx), fun x hx => (arrived hv v (k + 1)).2 x (h.2.1 x hx)⟩
  · rw [e]
    exact arrived hv v (cut r T)

/-! ## The committee of a slot -/

section
variable (c W η : Time)

/-- **Only members vote, and a voter's vote is the one that it cast** (`Chain.Run.Follows.genuine`). -/
theorem seen_genuine [Ordered r] (hc : Faithful r) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) (v : V) (s d : Nat) (x : V) (X : Spot r) (h : (x, X) ∈ (run r c W η).seen v s d) :
    (x ∈ (run r c W η).voters s ∨ x ∈ (run r c W η).others s) ∧ (x ∈ (run r c W η).voters s → X = (run r c W η).vote s x) := by
  obtain ⟨y, t, hy, ht, hs, e⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨k, hk, hkt, hy⟩ := (arrived_at hc.exec v _).1 _ hy
  have h := held_genuine hc c W η hW hη (i := k + 1) hk (le_of_eq_of_le hkt ht.le) (.inl ⟨y, t, rfl, hy⟩) hs
  exact ⟨h.1, fun hx => congrArg (target r s) (h.2 hx).1.symm⟩

/-- Voters and others are members of the committee (`Quick.Rule.members`). -/
theorem in_committee [Ordered r] (s : Nat) : (run r c W η).voters s ∪ (run r c W η).others s ⊆ committee r c W η s := by
  rintro x (hx | hx)
  · exact (World.voter_spec hx).1
  · have hx : x ∈ World.others _ s := hx
    unfold World.others at hx
    split_ifs at hx
    · exact (Finset.mem_inter.1 hx).2
    · exact (Finset.mem_inter.1 (Finset.mem_sdiff.1 hx).1).2

/-- **Who votes in a slot was awake from the start of the one before until it voted** (`Chain.Run.Follows.joined`). -/
theorem voter_up [Ordered r] (hc : Faithful r) (hW : 4 * r.1.ΔAC ≤ W) (s : Nat) : (run r c W η).voters (s + 1) ⊆ (run r c W η).up s 5 := by
  intro x hx
  have hv := hc.exec
  obtain ⟨k, y, hcast, hs⟩ := voter_cast hc c W η hW hx
  obtain ⟨-, m2, -, m4, m5⟩ := (event_casts hv x k).own _ hcast
  obtain ⟨hk, hsend, hh⟩ := cast_event hv hcast
  have hslot : (paramsOf r x).slot (evtTime r k) = s + 1 := m2.symm.trans hs
  have hle : evtTime r k ≤ time r (4 * s + 5) := by
    rw [hs] at m4
    refine m4.trans (le_of_eq ?_)
    change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + r.1.ΔAC = ((4 * s + 5 : Nat) : Int) * r.1.ΔAC
    push_cast; ring
  have haw := joined_awake hv hsend m5
  rw [hslot] at haw
  rcases hle.lt_or_eq with hlt | he
  · -- before the tick: the call in which it casts the vote
    obtain ⟨e, he, a, ha, z, hz, hzm⟩ := hcast
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
    obtain ⟨g, M, rfl, -⟩ := call_entry hv hj ha
    have ha' := Goldilocks.Cut.ac.inj ha
    have hz : z ∈ ((epbsAC (paramsOf r x)).step (r.2.ownKey x) M.ac (Goldilocks.Node.frame M) (evtTime r k) a.call).2 := by
      have h : _ = a.emits := congrArg Goldilocks.ACLabel.emits ha'
      rw [← h] at hz; exact hz
    rcases (step_casts (sp := paramsOf r x) (r.2.ownKey x) M.ac (Goldilocks.Node.frame M) (evtTime r k) a.call).casts z hz with ⟨w, -, C⟩ | ⟨w, e, -⟩
    · refine .inr ⟨rfl, _, k, j, _, a, hj, ha, hlt, ?_, ?_, rfl⟩
      · have := C.new; rwa [hslot] at this
      · have := C.noted; rwa [hslot] at this
    · rw [hzm] at e; cases e
  · rw [he] at hh
    exact .inl ⟨⟨hh, fun u a b => haw u a (b.trans he.ge)⟩, he.ge.trans (Family.cutTime_succ_mem hv hk).2⟩
end

/-! ## The payload committee -/

section
variable (c W η : Time)

/-- An honest member has cast its vote, 2 delays into the slot. -/
theorem member_cast (hc : Faithful r) {s : Nat} {x : V} (hx : x ∈ (members r c W η).honest s) : ∃ k y, CastIn (sp := paramsOf r x) (eventLog r x k) (.ptc y) ∧ y.slot = s := by
  obtain ⟨-, y, t, h⟩ := hx
  obtain ⟨k, -, hk⟩ := (released_iff hc.exec (.inr ⟨_, rfl⟩)).1 h
  exact ⟨k, _, hk, rfl⟩

/-- **Only members of the payload committee vote on payloads, and an honest one votes once** (`Reports.genuine`). -/
theorem payloads_genuine (hc : Faithful r) (hW : 4 * r.1.ΔAC ≤ W) (v : V) (s d : Nat) (x : V) (z : Name r × Bool) (h : (x, z) ∈ (mail r).votes v s d) :
    (x ∈ (members r c W η).honest s ∨ x ∈ (members r c W η).others s) ∧ (x ∈ (members r c W η).honest s → z = (members r c W η).tells s x) := by
  have hv := hc.exec
  obtain ⟨y, t, hy, ht, hs, e⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨k, hk, hkt, hy⟩ := (arrived_at hv v _).2 _ hy
  have hH : Holds (Reads.atCut r v (k + 1)).node.ac (.ptc y) := .inr ⟨y, t, rfl, hy⟩
  have hkey : y.signer = r.2.ownKey (r.2.key y.signer) := (r.2.key.symm_apply_apply y.signer).symm
  let w := epbsToday r c W η
  have t6 : time r (4 * s + 6) = w.time s 2 + 4 * r.1.ΔAC := by
    change ((4 * s + 6 : Nat) : Time) * r.1.ΔAC = ((4 * s + 2 : Nat) : Time) * r.1.ΔAC + _
    push_cast; ring
  have cast : (w.view s).HonestAt (r.2.key y.signer) (w.time s 2) → ∃ j < k + 1, CastIn (sp := paramsOf r (r.2.key y.signer)) (eventLog r (r.2.key y.signer) j) (.ptc y) := fun hf =>
    held_cast hv hk hH (congrArg some hkey) (World.view_honest hf ((le_of_eq_of_le hkt ht.le).trans (by rw [t6]; exact add_le_add_right hW _)) (Family.cutTime_succ_mem hv hk).2)
  refine ⟨?_, fun hx => ?_⟩
  · by_cases hf : (w.view s).HonestAt (r.2.key y.signer) (w.time s 2)
    · obtain ⟨j, -, hj⟩ := cast hf
      refine .inl ⟨hf, y.target, _, (released_iff hv (.inr ⟨_, rfl⟩)).2 ⟨j, rfl, ?_⟩⟩
      rw [← hkey, ← hs]; exact hj
    · refine .inr ⟨?_, not_not.1 hf⟩
      rw [← hkey, ← hs]; exact held_seat hv hH rfl
  · obtain ⟨j, -, hj⟩ := cast hx.1
    have : Nonempty Sample := ⟨⟨0, 0, false⟩⟩
    have h := released_ptc hv hj
    rw [hs] at h
    exact congrArg (reports r) h.symm

omit [Nonempty V] in
/-- **Who votes on a payload was awake from the start of the slot before until it voted**, 2 delays into the slot. -/
theorem cast_when (hc : Faithful r) {s k : Nat} {x : V} {y : PtcVote (Fintype.card V)} (hcast : CastIn (sp := paramsOf r x) (eventLog r x k) (.ptc y)) (hs : y.slot = s + 1) :
    evtTime r k = time r (4 * s + 6) ∧ r.2.point.HonestAt x (time r (4 * s + 6)) ∧ r.2.point.AwakeOnClosed x (time r (4 * s)) (time r (4 * s + 6)) := by
  have hv := hc.exec
  obtain ⟨-, m2, -, m4, m5⟩ := (event_casts hv x k).own _ hcast
  obtain ⟨hk, hsend, hh⟩ := cast_event hv hcast
  have hslot : (paramsOf r x).slot (evtTime r k) = s + 1 := m2.symm.trans hs
  have he : evtTime r k = time r (4 * s + 6) := by
    rw [hs] at m4
    refine m4.trans ?_
    change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC = ((4 * s + 6 : Nat) : Int) * r.1.ΔAC
    push_cast; ring
  have haw := joined_awake hv hsend m5
  rw [hslot, he] at haw
  exact ⟨he, he ▸ hh, haw⟩

/-- So it has counted the slot before. -/
theorem caster_up (hc : Faithful r) [Ordered r] {s k : Nat} {x : V} {y : PtcVote (Fintype.card V)} (hcast : CastIn (sp := paramsOf r x) (eventLog r x k) (.ptc y)) (hs : y.slot = s + 1) :
    x ∈ (run r c W η).awake s ∩ (run r c W η).up (s + 1) 2 := by
  obtain ⟨he, hh, haw⟩ := cast_when hc hcast hs
  have hhor : time r (4 * s + 6) ≤ r.2.horizon := he ▸ (Family.cutTime_succ_mem hc.exec (cast_event hc.exec hcast).1).2
  have e6 : 4 * (s + 1) + 2 = 4 * s + 6 := by ring
  refine ⟨.inl ⟨⟨hh, haw⟩, hhor⟩, .inl ⟨⟨?_, fun u a b => haw u ((time_mono (by omega)).trans a) (e6 ▸ b)⟩, e6 ▸ hhor⟩⟩
  change r.2.point.HonestAt x (time r (4 * (s + 1) + 2))
  rw [e6]; exact hh

/-- So was an honest member (`Reports.awake`). -/
theorem member_up (hc : Faithful r) [Ordered r] (s : Nat) : (members r c W η).honest (s + 1) ⊆ (run r c W η).awake s ∩ (run r c W η).up (s + 1) 2 := fun _ hx =>
  let ⟨_, _, hcast, hs⟩ := member_cast c W η hc hx
  caster_up c W η hc hcast hs
end

end Consensus.Layers.Slots.EpbsRun
end
