module
public import ConsensusLeanTest.Layers.Slots.EpbsKnows
public import ConsensusLeanTest.Layers.Slots.EpbsMessages
import ConsensusLeanTest.Layers.Slots.EpbsStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import Mathlib.Tactic.Ring

public section

/-! # The moment at which an ePBS voter votes

A node looks for a head to vote for in a call that brings a message or a block, or in its tick 1
delay into the slot. `cast_at` says that the level reads the node at this moment, and what the node
then votes for. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs Goldilocks.AC

/-! ## A call that votes -/

section Call
variable {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **How a call votes**: a message or a block is taken first, and then the node checks for an early confirmation. The tick votes as it is. -/
theorem step_head (c : (epbsAC sp).Call) {x} (hx : x ∈ ((epbsAC sp).step k A Φ t c).2) {y : HeadVote sp.n} (hy : x.msg = .head y) :
    c ≠ .tick ∧ x ∈ (AC.tryHead sp (AC.optimistic sp (taking A t c) (eraseFrame Φ) t) (eraseFrame Φ) t k).2 ∨
      c = .tick ∧ t = sp.ts (sp.slot t) + sp.Δ ∧ x ∈ (AC.tryHead sp (eraseState A) (eraseFrame Φ) t k).2 := by
  classical
  cases c with
  | message m => exact .inl ⟨nofun, hx⟩
  | block B => exact .inl ⟨nofun, hx⟩
  | tick =>
    refine .inr ⟨rfl, ?_⟩
    have key : ∀ x ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t k).2, ∀ y, x.msg = .head y → t = sp.ts (sp.slot t) + sp.Δ ∧ x ∈ (AC.tryHead sp (eraseState A) (eraseFrame Φ) t k).2 := by
      refine AC.tick_ind sp (Q := fun R => ∀ x ∈ R.2, ∀ y, x.msg = .head y → t = sp.ts (sp.slot t) + sp.Δ ∧ x ∈ (AC.tryHead sp (eraseState A) (eraseFrame Φ) t k).2) (fun x hx => absurd hx List.not_mem_nil)
        (fun ht x hx _ _ => ⟨ht, hx⟩) (fun _ U _ x hx => absurd hx List.not_mem_nil) fun _ U _ _ _ v _ _ _ _ _ x hx y hy => ?_
      rw [List.mem_singleton.1 hx] at hy
      cases hy
    exact key x hx y hy
  | proposal | toFG | restart => cases hx

private theorem taking_voted (c : (epbsAC sp).Call) : (taking A t c).voted = A.voted := by
  cases c with
  | message m => exact (receive_guards (eraseState A) m).1
  | block B => unfold taking; dsimp only; split <;> rfl
  | _ => rfl
end Call

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A call that notes the vote of slot `s`. -/
structure Notes (r : (epbsSystem ep V).Run) (v : V) (s : Nat) (k j : Nat) (e : LogEntry (paramsOf r v)) (ℓ) : Prop where
  entry : (eventLog r v k)[j]? = some e
  call : e.cut = .ac ℓ
  move : ℓ.call ≠ .restart
  slot : (paramsOf r v).slot (evtTime r k) = s
  before : (e.acPre : State _).voted ≠ (s : Int)
  after : (e.acPost : State _).voted = (s : Int)

/-- **A node notes its vote of a slot once.** -/
theorem Notes.one (hv : (epbsSystem ep V).Valid r) {v : V} {s k j k' j' : Nat} {e e' ℓ ℓ'} (h : Notes r v s k j e ℓ) (h' : Notes r v s k' j' e' ℓ') : k = k' ∧ j = j' := by
  have no : ∀ {k j k' j' e e' ℓ ℓ'}, Notes r v s k j e ℓ → Notes r v s k' j' e' ℓ' → (k < k' ∨ k = k' ∧ j < j') → False := by
    intro k j k' j' e e' ℓ ℓ' h h' hlt
    have steps : ∀ {k j e ℓ}, Notes r v s k j e ℓ → k < r.2.events.length ∧ ∀ u, r.2.events[k]? ≠ some (.restart v u) := by
      intro k j e ℓ h
      obtain ⟨ev, hev, -⟩ := call_event hv h.entry
      refine ⟨(List.getElem?_eq_some_iff.1 hev).1, fun u hu => ?_⟩
      have p := (event_path hv v hu rfl).1
      have h1 := h.entry
      rw [p] at h1
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? h1)
      cases h.call
      exact h.move rfl
    have fine : ∀ {k}, k < r.2.events.length → 0 ≤ evtTime r k ∧ Fine (sp := paramsOf r v) (evtTime r k) (Reads.atCut r v k).node.ac (Reads.atCut r v k).node.fg := fun {k} hk =>
      ⟨(Family.cutTime_succ_mem hv hk).1, fine_atCut hv v k (Family.cutTime_succ_mem hv hk).1 fun _ hi _ => evtTime_mono hv hi.le hk⟩
    obtain ⟨hk, hr⟩ := steps h
    obtain ⟨hk', hr'⟩ := steps h'
    refine h'.before ?_
    rw [← taking_voted (sp := paramsOf r v) (A := e'.acPre) (t := evtTime r k') ℓ'.call]
    rcases hlt with hlt | ⟨rfl, hlt⟩
    · have : Nonempty V := ⟨v⟩
      have h1 := ((event_steps hv v hr).call_to (fine hk).1 (fine hk).2 h.entry h.call).2.2.1 (by rw [h.after, ← h.slot])
      have h2 : (Reads.atCut r v (k + 1)).node.ac.voted = (s : Int) := h1.trans (congrArg _ h.slot)
      have h3 := voted_on hv (Nat.succ_le_of_lt hlt) h2 fun i a b => slot_between hv (Nat.le_of_succ_le a) b.le hk' h.slot h'.slot
      rcases ((event_steps hv v hr').call_from h'.entry h'.call).1 with h4 | h4
      · exact h4.trans h3
      · exact h4.trans (congrArg _ h'.slot)
    · exact (((event_steps hv v hr).call_next (fine hk).1 (fine hk).2 h.entry h.call hlt h'.entry h'.call).2 (by rw [h.after, ← h.slot])).trans (congrArg _ h.slot)
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · exact (no h h' (.inl hlt)).elim
  · refine ⟨rfl, ?_⟩
    rcases lt_trichotomy j j' with hlt | rfl | hlt
    · exact (no h h' (.inr ⟨rfl, hlt⟩)).elim
    · rfl
    · exact (no h' h (.inr ⟨rfl, hlt⟩)).elim
  · exact (no h' h (.inl hlt)).elim

/-- **What a voter votes for**, read off the moment at which the level reads it. `A` is the state in which it looks for a head: in its tick the state before it, and else the one after the check for an early confirmation. -/
structure CastAt [Nonempty V] (r : (epbsSystem ep V).Run) (v : V) (s : Nat) (t : Time) (A : State (Fintype.card V)) (x : AC.Em (params r)) (y : HeadVote (Fintype.card V)) (k : Nat) : Prop where
  good : Good t (EpbsRun.at r v (4 * s + 5))
  slot : (params r).slot t = s + 1
  state : t < time r (4 * s + 5) ∧ A = AC.optimistic (params r) (EpbsRun.at r v (4 * s + 5)).ac (EpbsRun.at r v (4 * s + 5)).fg.toFrame t ∨
    t = time r (4 * s + 5) ∧ ∃ i, A = { (EpbsRun.at r v (4 * s + 5)).ac with input := i }
  early : (∃ m, votingEarly r v (s + 1) m) → t < time r (4 * s + 5)
  mem : x ∈ (AC.tryHead (params r) A (EpbsRun.at r v (4 * s + 5)).fg.toFrame t (r.2.ownKey v)).2
  msg : x.msg = .head y
  own : CastIn (sp := paramsOf r v) (eventLog r v k) (.head y)
  is : y.slot = s + 1
  time : evtTime r k = t

theorem cast_at [Nonempty V] (hc : Clean r) (c W η : Time) (hW : 4 * r.1.ΔAC ≤ W) {v : V} {s : Nat} (hv : v ∈ (epbsToday r c W η).voters (s + 1)) : ∃ t A x y k, CastAt r v s t A x y k := by
  have hx := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨k, y, hcast, hs⟩ := voter_cast hc c W η hW hv
  obtain ⟨-, m2, -, m4, m5⟩ := (event_casts hx v k).own _ hcast
  obtain ⟨hk, hsend, hh⟩ := cast_event hx hcast
  have hslot : (paramsOf r v).slot (evtTime r k) = s + 1 := m2.symm.trans hs
  have hT : (paramsOf r v).ts ((s + 1 : Nat) : Int) + (paramsOf r v).Δ = time r (4 * s + 5) := by
    change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + r.1.ΔAC = ((4 * s + 5 : Nat) : Int) * r.1.ΔAC
    push_cast; ring
  have hle : evtTime r k ≤ time r (4 * s + 5) := by rw [← hT, ← hs]; exact m4
  have haw := joined_awake hx hsend m5
  rw [hslot] at haw
  -- the call that casts the vote
  obtain ⟨e, he, a, ha, z, hz, hzm⟩ := id hcast
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
  obtain ⟨g, M, rfl, hM, -⟩ := call_entry hx hj ha
  have ha' := Goldilocks.Cut.ac.inj ha
  have hz : z ∈ ((epbsAC (paramsOf r v)).step (r.2.ownKey v) M.ac (Goldilocks.Node.frame M) (evtTime r k) a.call).2 := by
    have h : _ = a.emits := congrArg Goldilocks.ACLabel.emits ha'
    rw [← h] at hz; exact hz
  obtain ⟨hnew, hnoted⟩ : M.ac.voted ≠ ((s + 1 : Nat) : Int) ∧ ((epbsAC (paramsOf r v)).step (r.2.ownKey v) M.ac (Goldilocks.Node.frame M) (evtTime r k) a.call).1.voted = ((s + 1 : Nat) : Int) := by
    rcases (step_casts (sp := paramsOf r v) (r.2.ownKey v) M.ac (Goldilocks.Node.frame M) (evtTime r k) a.call).casts z hz with ⟨w, -, C⟩ | ⟨w, e, -⟩
    · have h1 := C.new; have h2 := C.noted; rw [hslot] at h1 h2; exact ⟨h1, h2⟩
    · rw [hzm] at e; cases e
  have hr : a.call ≠ .restart := fun h => by rw [h] at hz; cases hz
  have N : Notes r v (s + 1) k j _ a := ⟨hj, ha, hr, hslot, hnew, hnoted⟩
  have h4 : (4 * s + 5) / 4 = s + 1 := by omega
  rcases hle.lt_or_eq with hlt | hle
  · -- before the tick
    have hve : ∃ m, votingEarly r v ((4 * s + 5) / 4) m := ⟨_, k, j, _, a, hj, ha, by rw [h4]; exact hlt, by rw [h4]; exact hnew, by rw [h4]; exact hnoted, rfl⟩
    rcases at_cases (r := r) v (4 * s + 5) with ⟨-, hea⟩ | ⟨hn, -⟩
    swap
    · exact (hn ⟨by omega, hve⟩).elim
    rw [h4] at hea
    obtain ⟨k', j', e', ℓ', E⟩ := early_of hx hea
    obtain ⟨rfl, rfl⟩ := N.one hx ⟨E.entry, E.call, E.move, E.slot, E.fresh, E.noted⟩
    obtain rfl := Option.some.inj (hj.symm.trans E.entry)
    obtain rfl := Goldilocks.Cut.ac.inj (ha.symm.trans E.call)
    have hg := (good_call hc E.entry E.call E.honest).1
    rw [← E.is] at hg
    have hf : eraseFrame (Goldilocks.Node.frame M) = (EpbsRun.at r v (4 * s + 5)).fg.toFrame := by
      have : Goldilocks.Node.frame M = (EpbsRun.at r v (4 * s + 5)).fg.toFrame := by rw [E.is]; exact congrArg _ hM
      rw [this]; exact hg.fine.frame
    rcases step_head a.call hz hzm with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [hf] at h
      have hac : taking (sp := paramsOf r v) M.ac (evtTime r k) a.call = (EpbsRun.at r v (4 * s + 5)).ac := (congrArg Moment.ac E.is).symm
      rw [hac] at h
      exact ⟨_, _, z, y, k, hg, hslot, .inl ⟨hlt, rfl⟩, fun _ => hlt, h, hzm, hcast, hs, rfl⟩
    · rw [hslot] at h
      exact absurd (h.trans hT) hlt.ne
  · -- at the tick
    have late : ¬ ∃ m, votingEarly r v (s + 1) m := fun ⟨_, hea⟩ => by
      obtain ⟨k', j', e', ℓ', E⟩ := early_of hx hea
      obtain ⟨rfl, -⟩ := N.one hx ⟨E.entry, E.call, E.move, E.slot, E.fresh, E.noted⟩
      exact absurd (hle ▸ E.before) (lt_irrefl _)
    have hat : EpbsRun.at r v (4 * s + 5) = atTick r v (4 * s + 5) := by
      rcases at_cases (r := r) v (4 * s + 5) with ⟨-, hea⟩ | ⟨-, h⟩
      · exact (late ⟨_, h4 ▸ hea⟩).elim
      · exact h
    -- the tick of this time
    have hhor := (Family.cutTime_succ_mem hx hk).2
    have h0 := (Family.cutTime_succ_mem hx hk).1
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (hx.tick_total v _ h0 hhor hh (haw _ ((time_mono (by omega)).trans hle.ge) le_rfl))
    have hit : evtTime r i = evtTime r k := evtTime_of_getElem hi
    have hji : AC.joined (paramsOf r v) (Reads.atCut r v i).node.ac (evtTime r k) := by
      refine (restart_le_of_awake_tick hx hi haw).trans (WithBot.coe_le_coe.2 (le_of_eq ?_))
      change ((4 * (s + 1 - 1) : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * (((paramsOf r v).slot (evtTime r k) : Int) - 1)
      rw [hslot]; push_cast; ring
    have hdl : evtTime r k = (paramsOf r v).ts ((paramsOf r v).slot (evtTime r k)) + (paramsOf r v).Δ := by rw [hslot, hT]; exact hle
    obtain ⟨inp, ℓ₀, e0, -⟩ := event_path hx v hi rfl
    have first : (eventLog r v i)[0]? = some (acEntry (.duty (.tick (evtTime r k))) (r.2.ownKey v) (withInput (Reads.atCut r v i).node inp : NodeSt ep (Model.pubOf r.1) (card_pos v)) (evtTime r k) .tick) := by rw [e0]; rfl
    have voted0 : ((epbsAC (paramsOf r v)).step (r.2.ownKey v) (withInput (Reads.atCut r v i).node inp : NodeSt ep (Model.pubOf r.1) (card_pos v)).ac (Goldilocks.Node.frame (withInput (Reads.atCut r v i).node inp : NodeSt ep (Model.pubOf r.1) (card_pos v))) (evtTime r k) .tick).1.voted = ((paramsOf r v).slot (evtTime r k) : Int) :=
      tick_votes (sp := paramsOf r v) _ _ hji hdl
    have hir : ∀ u, r.2.events[i]? ≠ some (.restart v u) := fun u hu => by rw [hi] at hu; cases hu
    have hil := (List.getElem?_eq_some_iff.1 hi).1
    have hfi := fine_atCut hx v i (hit ▸ h0) fun _ hl _ => evtTime_mono hx hl.le hil
    have hkr : ∀ u, r.2.events[k]? ≠ some (.restart v u) := fun u hu => by rcases hsend with h | ⟨_, h⟩ <;> (rw [hu] at h; cases h)
    have hvk : M.ac.voted = (taking (sp := paramsOf r v) M.ac (evtTime r k) a.call).voted := (taking_voted a.call).symm
    rcases lt_trichotomy i k with hik | rfl | hik
    · -- the node had voted before this event
      have h1 := ((event_steps hx v hir).call_to (hit ▸ h0) hfi first rfl).2.2.1 (by rw [hit]; exact voted0)
      rw [hit, hslot] at h1
      have h2 := voted_on hx (Nat.succ_le_of_lt hik) h1 fun l a b => slot_between hx (Nat.le_of_succ_le a) b.le hk (by rw [hit]; exact hslot) hslot
      refine (hnew ?_).elim
      rw [hvk]
      rcases ((event_steps hx v hkr).call_from hj ha).1 with h3 | h3
      · exact h3.trans h2
      · exact h3.trans (congrArg _ hslot)
    · rcases j with _ | j
      · -- the tick itself
        have e1 := Option.some.inj (hj.symm.trans first)
        have hMac : M.ac = (withInput (Reads.atCut r v i).node inp : NodeSt ep (Model.pubOf r.1) (card_pos v)).ac := congrArg LogEntry.acPre e1
        have e2 := Goldilocks.Cut.ac.inj (congrArg LogEntry.cut e1)
        have hcall : a.call = .tick := congrArg Goldilocks.ACLabel.call e2
        have hframe : Goldilocks.Node.frame M = Goldilocks.Node.frame (withInput (Reads.atCut r v i).node inp : NodeSt ep (Model.pubOf r.1) (card_pos v)) := congrArg Goldilocks.ACLabel.frame e2
        have hg := good_atTick (r := r) (T := 4 * s + 5) hx (by rw [← hle]; exact hh)
        have hcut : Reads.atCut r v i = Reads.atCut r v (cut r (4 * s + 5)) := atTick_eq hx (by rw [← hle]; exact hi)
        have hN : (withInput (Reads.atCut r v i).node inp : NodeSt ep (Model.pubOf r.1) (card_pos v)).ac = { (atTick r v (4 * s + 5)).ac with input := inp } := by rw [hcut]; rfl
        have hf : eraseFrame (Goldilocks.Node.frame M) = (atTick r v (4 * s + 5)).fg.toFrame := by
          have : Goldilocks.Node.frame M = (atTick r v (4 * s + 5)).fg.toFrame := by rw [hframe, hcut]; rfl
          rw [this]; exact hg.fine.frame
        rcases step_head a.call hz hzm with ⟨h, -⟩ | ⟨-, -, h⟩
        · exact absurd hcall h
        · have hE : eraseState M.ac = { (atTick r v (4 * s + 5)).ac with input := inp } := by
            rw [hMac, hN]
            exact eraseState_eq hg.fine.plainState
          rw [hf, hE] at h
          exact ⟨_, _, z, y, i, by rw [hat, hle]; exact hg, hslot, .inr ⟨hle, inp, by rw [hat]⟩, fun h => (late h).elim, by rw [hat]; exact h, hzm, hcast, hs, rfl⟩
      · refine (hnew ?_).elim
        rw [hvk]
        exact (((event_steps hx v hir).call_next h0 hfi first rfl (Nat.succ_pos j) hj ha).2 voted0).trans (congrArg _ hslot)
    · -- no event of the node with this time is before its tick
      have hs := List.pairwise_iff_getElem.1 hc.valid.sorted k i hk hil hik
      rw [(List.getElem?_eq_some_iff.1 hi).2] at hs
      rcases hsend with h | ⟨o, h⟩
      · have := (hc.valid.nodup.getElem_inj_iff (hi := hil) (hj := hk)).1 ((List.getElem?_eq_some_iff.1 hi).2.trans (List.getElem?_eq_some_iff.1 h).2.symm)
        omega
      · rw [(List.getElem?_eq_some_iff.1 h).2] at hs
        rcases hs with hs | ⟨-, hs⟩
        · exact (lt_irrefl _ hs).elim
        · exact absurd (show 2 ≤ 1 from hs) (by omega)

end Consensus.Layers.Slots.EpbsRun
end
