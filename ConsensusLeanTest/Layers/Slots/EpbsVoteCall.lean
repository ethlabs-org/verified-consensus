module
public import ConsensusLeanTest.Layers.Slots.EpbsProg
public import ConsensusLeanTest.Layers.Slots.EpbsKeeps
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The call in which an ePBS node votes

`vote_call`: a call in which the node notes a vote of slot `s + 1` is at the moment at which the
level reads its vote, and the node uses the votes of the level. This holds for a node that is no
member of the committee too: it settles its locks in the same way. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

section
variable {sp : Goldilocks.AC.ACParams}

/-- What a call takes changes neither the last vote, nor the restart time, nor the locks. -/
theorem taking_same (A : State sp.n) (t : Time) (c : (epbsAC sp).Call) : (taking A t c).voted = A.voted ∧ (taking A t c).restartTime = A.restartTime ∧ (taking A t c).locks = A.locks := by
  cases c with
  | message m =>
    obtain ⟨hs, ps, os, es, pl, e, -⟩ := AC.receive_eq sp (eraseState A) t m
    exact ⟨(congrArg State.voted e).trans rfl, (congrArg State.restartTime e).trans rfl, (congrArg State.locks e).trans rfl⟩
  | block B => unfold taking; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

/-- The votes that a voter uses depend on the slot, not on the time in it. -/
theorem views_slot {A : State sp.n} {Φ : Frame sp.n} {t t' : Time} (h : sp.slot t = sp.slot t') (p : Bool) : AC.views sp A Φ t p = AC.views sp A Φ t' p := by
  unfold AC.views; rw [h]
end

section
variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n} {k : Fin p.n} {t : Time} {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))} {may : (epbsAC (clock ep p hn)).Call → Prop}

/-- The calls on a path are those that it may make, and calls with a block. -/
theorem Path.calls (s : Path may k t N ℓ N') {j : Nat} {e : LogEntry (clock ep p hn)} {a} (he : ℓ[j]? = some e) (hc : e.cut = .ac a) : may a.call ∨ ∃ B, a.call = .block B := by
  obtain ⟨ℓ₁, N₁, m, N₂, ℓ₂, i, -, mv, -, -, -, hi⟩ := s.split he
  have hm := List.mem_of_getElem? hi
  cases mv with
  | quiet => cases hm
  | block =>
    rcases List.mem_cons.1 hm with rfl | hm
    · cases hc
    · obtain rfl := List.mem_singleton.1 hm
      cases hc; exact .inr ⟨_, rfl⟩
  | call g c hb hm' => obtain rfl := List.mem_singleton.1 hm; cases hc; exact .inl hm'
  | _ => obtain rfl := List.mem_singleton.1 hm; cases hc
end

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A logged call but a restart is of an event of its node that is no restart. -/
theorem call_node (hv : (epbsSystem ep V).Valid r) {v : V} {k j : Nat} {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) (hr : ℓ.call ≠ .restart) :
    k < r.2.events.length ∧ (∀ u, r.2.events[k]? ≠ some (.restart v u)) ∧ r.2.SendsAt v k (evtTime r k) := by
  obtain ⟨ev, hev, hy, ht, -⟩ := call_event hv he
  have hnr : ∀ u, r.2.events[k]? ≠ some (.restart v u) := by
    intro u hu
    have p := event_path hv v hu rfl
    rw [p.1] at he
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? he)
    cases hl
    exact hr rfl
  refine ⟨(List.getElem?_eq_some_iff.1 hev).1, hnr, ?_⟩
  cases ev with
  | tick w t => obtain rfl : w = v := hy; exact .inl (ht ▸ hev)
  | deliver w o t => obtain rfl : w = v := hy; exact .inr ⟨o, ht ▸ hev⟩
  | restart w t => obtain rfl : w = v := hy; exact (hnr t hev).elim

variable [Nonempty V]

/-- What a call does to the last vote. -/
theorem call_votes (hc : Clean r) {v : V} {k j : Nat} {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) (hr : ℓ.call ≠ .restart) :
    (e.acPre.voted = (Reads.atCut r v k).node.ac.voted ∨ e.acPre.voted = ((params r).slot (evtTime r k) : Int)) ∧ e.acPre.restartTime = (Reads.atCut r v k).node.ac.restartTime ∧
      EpbsRules.Votes (params r) (evtTime r k) e.acPre e.acPost := by
  have hv := hc.exec
  obtain ⟨hk, hnr, -⟩ := call_node hv he hl hr
  obtain ⟨-, -, -, -, -, hh⟩ := call_event hv he
  obtain ⟨h1, h2, -⟩ := taking_same (sp := params r) e.acPre (evtTime r k) ℓ.call
  have h3 := (event_steps hv v hnr).call_from he hl
  refine ⟨h3.1.imp h1.symm.trans h1.symm.trans, h2.symm.trans h3.2.1, ?_⟩
  have h5 : e.acPost = _ := (good_call hc he hl hh).2.2.1
  have h6 := step_votes_once (sp := params r) (A := e.acPre) (Φ := ℓ.frame) (t := evtTime r k) (r.2.ownKey v) ℓ.call
  rw [← h5] at h6
  exact h6

/-- **A node votes once in a slot**: in one call. -/
theorem vote_unique (hc : Clean r) {v : V} {n k j k' j' : Nat} {e e'} {ℓ ℓ'} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) (hr : ℓ.call ≠ .restart) (he' : (eventLog r v k')[j']? = some e') (hl' : e'.cut = .ac ℓ') (hr' : ℓ'.call ≠ .restart)
    (h1 : e.acPre.voted ≠ (n : Int)) (h2 : e.acPost.voted = (n : Int)) (h1' : e'.acPre.voted ≠ (n : Int)) (h2' : e'.acPost.voted = (n : Int)) : k = k' ∧ j = j' := by
  have hv := hc.exec
  -- one way, for the two in either order
  have key : ∀ {k j k' j' : Nat} {e e'} {ℓ ℓ'}, (eventLog r v k)[j]? = some e → e.cut = .ac ℓ → ℓ.call ≠ .restart → (eventLog r v k')[j']? = some e' → e'.cut = .ac ℓ' → ℓ'.call ≠ .restart →
      e.acPre.voted ≠ (n : Int) → e.acPost.voted = (n : Int) → e'.acPre.voted ≠ (n : Int) → e'.acPost.voted = (n : Int) → ¬ k < k' ∧ (k = k' → ¬ j < j') := by
    intro k j k' j' e e' ℓ ℓ' he hl hr he' hl' hr' h1 h2 h1' h2'
    obtain ⟨hk, hnr, -⟩ := call_node hv he hl hr
    obtain ⟨hk', hnr', -⟩ := call_node hv he' hl' hr'
    have slot : ∀ {k j : Nat} {e} {ℓ}, (eventLog r v k)[j]? = some e → e.cut = .ac ℓ → ℓ.call ≠ .restart → e.acPre.voted ≠ (n : Int) → e.acPost.voted = (n : Int) → (params r).slot (evtTime r k) = n := by
      intro k j e ℓ he hl hr h1 h2
      rcases (call_votes hc he hl hr).2.2 with h | ⟨-, h, -⟩
      · exact absurd (h.symm.trans h2) h1
      · exact_mod_cast h.symm.trans h2
    have s1 := slot he hl hr h1 h2
    have s2 := slot he' hl' hr' h1' h2'
    have h0 := (Family.cutTime_succ_mem hv hk).1
    have hf := fine_atCut hv v k h0 fun _ hi _ => evtTime_mono hv hi.le hk
    have p := event_steps hv v hnr
    have hpre := (taking_same (sp := params r) e'.acPre (evtTime r k') ℓ'.call).1
    constructor
    · intro hlt
      have h3 := (p.call_to h0 hf he hl).2.2.1 (h2.trans (congrArg Int.ofNat s1.symm))
      have h4 := voted_on hv (Nat.succ_le_of_lt hlt) (h3.trans (congrArg Int.ofNat s1)) fun i a b => slot_between hv (i := k) (by omega) b.le hk' s1 s2
      exact h1' ((call_votes hc he' hl' hr').1.elim (·.trans h4) (·.trans (congrArg Int.ofNat s2)))
    · rintro rfl hlt
      have h3 := (p.call_next h0 hf he hl hlt he' hl').2 (h2.trans (congrArg Int.ofNat s1.symm))
      exact h1' (hpre.symm.trans (h3.trans (congrArg Int.ofNat s1)))
  have a := key he hl hr he' hl' hr' h1 h2 h1' h2'
  have b := key he' hl' hr' he hl hr h1' h2' h1 h2
  have e : k = k' := by omega
  exact ⟨e, by have := a.2 e; have := b.2 e.symm; omega⟩

variable [Ordered r]

/-- **The call in which a node votes** in slot `s + 1`. The level reads its vote at this moment, with the same votes. -/
theorem vote_call (hc : Clean r) (c W η : Time) {v : V} {s k j : Nat} {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) (hr : ℓ.call ≠ .restart)
    (h1 : e.acPre.voted ≠ ((s + 1 : Nat) : Int)) (h2 : e.acPost.voted = ((s + 1 : Nat) : Int)) :
    let m : Moment r := { before r v k j with ac := taking (sp := params r) e.acPre (evtTime r k) ℓ.call }
    v ∈ (run r c W η).up s 5 ∧ limits r v (4 * s + 5) = m.known.limits (record r) ∧
      EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame ((run r c W η).view (uses r c W η) v s) (AC.views (params r) m.ac m.fg.toFrame (evtTime r k) false) (target r s) ∧
        (∃ i, EpbsRun.at r v (4 * s + 5) = { m with ac := { m.ac with input := i } }) ∧ (params r).slot (evtTime r k) = s + 1 ∧ evtTime r k ≤ time r (4 * s + 5) := by
  intro m
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hk, hnr, hsend⟩ := call_node hv he hl hr
  obtain ⟨ev, hev, hy, hte, h0, hh⟩ := call_event hv he
  obtain ⟨-, hrt, h3⟩ := call_votes hc he hl hr
  obtain ⟨-, h3, hj, hle⟩ := h3.resolve_left fun h => h1 (h.symm.trans h2)
  have hs : (params r).slot (evtTime r k) = s + 1 := by exact_mod_cast h3.symm.trans h2
  have hle : evtTime r k ≤ time r (4 * s + 5) := by
    refine hle.trans_eq ?_
    rw [hs]
    change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + r.1.ΔAC = ((4 * s + 5 : Nat) : Int) * r.1.ΔAC
    push_cast; ring
  have hb : ∀ S, (uses r c W η).takes (s + 1) v S = {Q | S = {Q} ∧ (mail r).lone v (4 * (s + 1) + 1)} := fun _ => rfl
  -- what it needs once the moments are the same
  have fin : v ∈ (run r c W η).up s 5 → (∃ i, EpbsRun.at r v (4 * s + 5) = { m with ac := { m.ac with input := i } }) → v ∈ (run r c W η).up s 5 ∧ limits r v (4 * s + 5) = m.known.limits (record r) ∧
      EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame ((run r c W η).view (uses r c W η) v s) (AC.views (params r) m.ac m.fg.toFrame (evtTime r k) false) (target r s) ∧
        (∃ i, EpbsRun.at r v (4 * s + 5) = { m with ac := { m.ac with input := i } }) ∧ (params r).slot (evtTime r k) = s + 1 ∧ evtTime r k ≤ time r (4 * s + 5) := by
    rintro hu ⟨i, em⟩
    obtain ⟨t, ht, -, -, hS⟩ := vote_votes hc c W η hu hb
    rw [em] at hS
    have hS : EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame ((run r c W η).view (uses r c W η) v s) (AC.views (params r) m.ac m.fg.toFrame t false) (target r s) := hS
    rw [views_slot (sp := params r) (A := m.ac) (Φ := m.fg.toFrame) (ht.trans hs.symm)] at hS
    exact ⟨hu, (congrArg (fun m : Moment r => m.known.limits (record r)) em).trans rfl, hS, ⟨i, em⟩, hs, hle⟩
  have early_same : ∀ m', votingEarly r v (s + 1) m' → m' = m ∧ evtTime r k < time r (4 * s + 5) := by
    rintro m' ⟨k', j', e', ℓ', he', hl', a0, a1, a2, rfl⟩
    have hr' : ℓ'.call ≠ .restart := by
      intro hr'
      obtain ⟨-, -, -, -, -, hh'⟩ := call_event hv he'
      rw [(good_call hc he' hl' hh').2.2.1, hr'] at a2
      exact a1 a2
    obtain ⟨rfl, rfl⟩ := vote_unique hc he' hl' hr' he hl hr a1 a2 h1 h2
    obtain rfl := Option.some.inj (he.symm.trans he')
    obtain rfl := Goldilocks.Cut.ac.inj (hl.symm.trans hl')
    exact ⟨rfl, by rwa [show 4 * (s + 1) + 1 = 4 * s + 5 by ring] at a0⟩
  by_cases hlt : evtTime r k < time r (4 * s + 5)
  · have hE : votingEarly r v (s + 1) m := ⟨k, j, e, ℓ, he, hl, by rwa [show 4 * (s + 1) + 1 = 4 * s + 5 by ring], h1, h2, rfl⟩
    refine fin (.inr ⟨rfl, m, hE⟩) ⟨m.ac.input, ?_⟩
    rcases at_cases (r := r) v (4 * s + 5) with ⟨-, h⟩ | ⟨h, -⟩
    · rw [show (4 * s + 5) / 4 = s + 1 by omega] at h
      exact (early_same _ h).1
    · exact (h ⟨by omega, m, by rwa [show (4 * s + 5) / 4 = s + 1 by omega]⟩).elim
  -- it votes in its tick
  have ht : evtTime r k = time r (4 * s + 5) := le_antisymm hle (not_lt.1 hlt)
  have hj' : AC.joined (paramsOf r v) (Reads.atCut r v k).node.ac (evtTime r k) := by
    unfold AC.joined at hj ⊢
    exact hrt ▸ hj
  have haw := joined_awake hv hsend hj'
  rw [show (paramsOf r v).slot (evtTime r k) = s + 1 from hs, Nat.add_sub_cancel, ht] at haw
  have hu : v ∈ (run r c W η).up s 5 := .inl ⟨⟨(ht ▸ hh : r.2.point.HonestAt v (time r (4 * s + 5))), haw⟩, ht ▸ (Family.cutTime_succ_mem hv hk).2⟩
  obtain ⟨b1, b2, -⟩ := taking_same (sp := params r) e.acPre (evtTime r k) ℓ.call
  have htick : ℓ.call = .tick := by
    by_contra hnt
    refine h1 (b1.symm.trans (late_voted hv he hl hr hnt hs (by rw [ht, show 4 * (s + 1) + 1 = 4 * s + 5 by ring]) (by unfold AC.joined at hj ⊢; exact b2.symm ▸ hj) ?_))
    rw [show 4 * (s + 1) + 1 = 4 * s + 5 by ring]
    exact haw _ (time_mono (by omega)) le_rfl
  have hev' : r.2.events[k]? = some (.tick v (time r (4 * s + 5))) := by
    cases ev with
    | tick w t => obtain rfl : w = v := hy; rw [hev, ← ht]; exact congrArg (fun t => some (Model.Event.tick w t)) hte
    | restart w t => obtain rfl : w = v := hy; exact (hnr t hev).elim
    | deliver w o t =>
      obtain rfl : w = v := hy
      exact ((event_path hv w hev rfl).calls he hl).elim (fun h => absurd htick h.2) fun ⟨B, h⟩ => by rw [htick] at h; cases h
  obtain ⟨x, ℓ', e0, p⟩ := event_path hv v hev' rfl
  rw [e0] at he
  rcases j with _ | j
  swap
  · exact (p.calls (j := j) he hl).elim (fun h => absurd htick h.2) fun ⟨B, h⟩ => by rw [htick] at h; cases h
  have hf := fine_atCut hv v k h0 fun _ hi _ => evtTime_mono hv hi.le hk
  have hf' : Fine (sp := params r) (evtTime r k) (withInput (Reads.atCut r v k).node x).ac (Reads.atCut r v k).node.fg := hf.quiet ⟨_, x, rfl⟩ fun _ h => h
  refine fin hu ⟨(Reads.atCut r v k).node.ac.input, ?_⟩
  rcases at_cases (r := r) v (4 * s + 5) with ⟨-, h⟩ | ⟨-, h⟩
  · rw [show (4 * s + 5) / 4 = s + 1 by omega] at h
    exact (hlt (early_same _ h).2).elim
  rw [h]
  obtain rfl := Option.some.inj he
  have em : m = ⟨(withInput (Reads.atCut r v k).node x).ac, (Reads.atCut r v k).node.fg⟩ := by
    change (⟨taking (sp := params r) (withInput (Reads.atCut r v k).node x).ac (evtTime r k) ℓ.call, (Reads.atCut r v k).node.fg⟩ : Moment r) = _
    rw [htick]
    exact congrArg (Moment.mk · _) hf'.erased
  rw [em]
  unfold atTick
  rw [← atTick_eq hv hev']
  rfl

end Consensus.Layers.Slots.EpbsRun
end
