module
public import ConsensusLeanTest.Layers.Slots.EpbsGenuine
public import ConsensusLeanTest.Layers.Slots.EpbsKeeps
public import ConsensusLeanTest.Layers.Slots.EpbsBlocks
public import ConsensusLeanTest.Layers.Slots.EpbsProgRun
import ConsensusLeanTest.Layers.Slots.NamesProof
import ConsensusLeanTest.Layers.Slots.EpbsCheck
import ConsensusLeanTest.Layers.Slots.EpbsLockChain
import ConsensusLeanTest.Layers.Slots.EpbsVoteCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring

public section

/-! # What an ePBS node knows when it confirms early

`quick_moments`: a node goes by what it knows at the check, which lies between the start of the slot
and the time at which the level reads it (`Optimistic.Timed.moments`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs

/-! ## The state of a check -/

/-- The state with an own vote, as a node checks with it, has beside what the call takes only own votes. -/
theorem cast_votes {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} {A : State sp.n} {Φ : Frame sp.n} {t : Time} {c : (epbsAC sp).Call} {x} (hx : x ∈ ((epbsAC sp).step k A Φ t c).2) {y : HeadVote sp.n} (hy : x.msg = .head y) :
    OwnVotes sp k t (taking A t c) (AC.receive sp x.readPoint t (.head y)) := by
  classical
  have try' : ∀ (A : State sp.n) (Φ : Frame sp.n), ∀ x ∈ (AC.tryHead sp A Φ t k).2, ∀ y, x.msg = .head y → OwnVotes sp k t A (AC.receive sp x.readPoint t (.head y)) := by
    intro A Φ x hx y hy
    rcases EpbsRules.tries (A := A) (Φ := Φ) (t := t) k with h | ⟨-, U, ⟨q, hU⟩, ⟨-, h⟩ | ⟨-, z, d, h⟩⟩ <;> rw [h] at hx
    · cases hx
    · cases hx
    · obtain rfl := List.mem_singleton.1 hx
      injection hy with hy
      subst hy
      refine (OwnVotes.same (A' := U) ?_).trans (.own (.inl ⟨⟨k, sp.slot t, z⟩, rfl, rfl, rfl⟩))
      rw [hU]; rfl
  cases c with
  | message m => exact (OwnVotes.optimistic _).trans (try' _ _ x hx y hy)
  | block B => exact (OwnVotes.optimistic _).trans (try' _ _ x hx y hy)
  | tick =>
    have key : ∀ x ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t k).2, ∀ y, x.msg = .head y → OwnVotes sp k t (eraseState A) (AC.receive sp x.readPoint t (.head y)) := by
      refine AC.tick_ind sp (Q := fun R => ∀ x ∈ R.2, ∀ y, x.msg = .head y → OwnVotes sp k t (eraseState A) (AC.receive sp x.readPoint t (.head y))) (fun x hx => absurd hx List.not_mem_nil)
        (fun _ => try' _ _) (fun _ U _ x hx => absurd hx List.not_mem_nil) fun _ U _ _ _ v _ _ _ _ _ x hx y hy => ?_
      rw [List.mem_singleton.1 hx] at hy
      cases hy
    exact key x hx y hy
  | proposal | toFG | restart => exact absurd hx List.not_mem_nil

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V]

/-- **Where a check is.** It has the blocks and payloads of a call, beside which it can only have an own vote. -/
structure CheckAt (v : V) (k j : Nat) (e : LogEntry (paramsOf r v)) (ℓ) (m : Moment r) : Prop where
  entry : (eventLog r v k)[j]? = some e
  call : e.cut = .ac ℓ
  move : ℓ.call ≠ .restart
  store : m.fg = (before r v k j).fg
  votes : OwnVotes (params r) (r.2.ownKey v) (evtTime r k) (taking (sp := params r) e.acPre (evtTime r k) ℓ.call) m.ac
  good : Good (evtTime r k) m

theorem check_at (hc : Clean r) {v : V} {k : Nat} {m : Moment r} (hm : m ∈ checks r v k) : ∃ j e ℓ, CheckAt v k j e ℓ m := by
  obtain ⟨j, e, ℓ, he, hl, h⟩ := mem_checks.1 hm
  obtain ⟨-, -, -, -, -, hh⟩ := call_event hc.exec he
  obtain ⟨g, -, -, hem⟩ := good_call hc he hl hh
  refine ⟨j, e, ℓ, ?_⟩
  rcases h with ⟨hcall, rfl⟩ | ⟨x, hx, y, hy, rfl⟩
  · exact ⟨he, hl, by rcases hcall with ⟨x, h⟩ | ⟨B, h⟩ <;> rw [h] <;> nofun, rfl, .refl, g⟩
  · rw [hem] at hx
    have hv := cast_votes (sp := params r) hx hy
    exact ⟨he, hl, fun h => by rw [h] at hx; exact absurd hx List.not_mem_nil, rfl, hv, g.votes hv⟩

/-- Blocks and payloads are all that counts for what a node has. -/
theorem has_sub {m m' : Moment r} (h1 : m.fg.tree ⊆ m'.fg.tree) {P : Time → Prop} (h2 : Stores (n := Fintype.card V) P m.ac m'.ac) : m.has ⊆ m'.has := by
  rintro X ⟨A, hA, e, hp⟩
  refine ⟨A, h1 hA, e, fun hX => ?_⟩
  obtain ⟨E, ⟨w, hE⟩, hb, u, hu⟩ := hp hX
  exact ⟨E, ⟨w, h2.2.1.1 _ hE⟩, hb, u, h2.2.2.1 _ hu⟩

/-! ## Within an event -/

section
variable {p : Model.Public} {hn : 0 < p.n} {k : Fin p.n} {t : Time} {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))}

/-- What a call has, a later one of the event has. -/
theorem Path.next_stores (h0 : 0 ≤ t) (s : Path NoRestart k t N ℓ N') (hf : Fine (sp := clock ep p hn) t N.ac N.fg) {j : Nat} {e : LogEntry (clock ep p hn)} {a : Goldilocks.ACLabel (epbsAC (clock ep p hn))} (he : ℓ[j]? = some e) (hc : e.cut = .ac a)
    {j' : Nat} (hj : j < j') {e' : LogEntry (clock ep p hn)} {a' : Goldilocks.ACLabel (epbsAC (clock ep p hn))} (he' : ℓ[j']? = some e') (hc' : e'.cut = .ac a') :
    Stores (n := p.n) (· = t) (taking (sp := clock ep p hn) e.acPre t a.call) (taking (sp := clock ep p hn) e'.acPre t a'.call) := by
  obtain ⟨g, ℓ₁, M₀, M, ℓ₂, M', p1, h1, rfl, h2, p2, hr, ⟨_, full⟩, h3⟩ := s.at_call he hc
  have hi : ℓ₂[j' - (j + 1)]? = some e' := by rw [← h3, ← he']; congr 1; omega
  have own := (step_votes (sp := clock ep p hn) k (A := M.ac) (Goldilocks.Node.frame M) t a.call hr).adds.1
  have hP : M'.ac = ((epbsAC (clock ep p hn)).step k M.ac (Goldilocks.Node.frame M) t a.call).1 := h2
  rw [← hP] at own
  exact own.trans (p2.adds_call h0 (fun h => h rfl) (full.fine h0 hf) hi hc').1
end

variable [Ordered r]

/-- From a check to any later cut. -/
theorem CheckAt.upto (hc : Clean r) {v : V} {k j : Nat} {e ℓ} {m : Moment r} (C : CheckAt v k j e ℓ m) {n : Nat} (hk : k < n) : m.has ⊆ (cutAt r v n).has ∧ m.root ≤ (cutAt r v n).root := by
  have hv := hc.exec
  obtain ⟨ev, hev, -, -, -, hh⟩ := call_event hv C.entry
  obtain ⟨h1, h2⟩ := before_end hc (List.getElem?_eq_some_iff.1 hev).1 hh j
  have h3 := (call_kept hv C.entry C.call C.move).1
  have h4 := (cuts_add hv v (Nat.succ_le_of_lt hk)).1
  have h5 := (cut_later hc v (Nat.succ_le_of_lt hk))
  have ht : m.fg.tree ⊆ (cutAt r v n).fg.tree := by rw [C.store]; exact h1.trans h5.1
  have hr : m.root ≤ (cutAt r v n).root := by
    have h6 : m.root = (before r v k j).root := by unfold Moment.root; rw [C.store]
    rw [h6]; exact h2.trans h5.2
  refine ⟨has_sub ht (P := fun _ => True) ⟨?_, ?_, ?_⟩, hr⟩
  · refine ⟨fun x hx => h4.1.1 x (h3.1.1 x ?_), fun _ _ => .inr trivial⟩
    rwa [C.votes.blocks] at hx
  · refine ⟨fun x hx => h4.2.1.1 x (h3.2.1.1 x ?_), fun _ _ => .inr trivial⟩
    rwa [C.votes.envelopes] at hx
  · refine ⟨fun x hx => h4.2.2.1 x (h3.2.2.1 x ?_), fun _ _ => .inr trivial⟩
    rwa [C.votes.observations] at hx

/-- From a check to a later tick. -/
theorem CheckAt.until (hc : Clean r) {v : V} {k j : Nat} {e ℓ} {m : Moment r} (C : CheckAt v k j e ℓ m) {T : Nat} (hk : k < cut r T) : m.has ⊆ (atTick r v T).has ∧ m.root ≤ (atTick r v T).root := C.upto hc hk

/-- From an earlier tick to a check. -/
theorem CheckAt.since (hc : Clean r) {v : V} {k j : Nat} {e ℓ} {m : Moment r} (C : CheckAt v k j e ℓ m) {T : Nat} (hk : cut r T ≤ k) : (atTick r v T).has ⊆ m.has ∧ (atTick r v T).root ≤ m.root := by
  have hv := hc.exec
  obtain ⟨ev, hev, -, -, -, hh⟩ := call_event hv C.entry
  have h1 := before_later hc (List.getElem?_eq_some_iff.1 hev).1 hh (Nat.zero_le j)
  have h2 := cut_later hc v hk
  have h3 := (since_call hv hk C.entry C.call C.move).1
  have ht : (atTick r v T).fg.tree ⊆ m.fg.tree := by rw [C.store]; exact h2.1.trans h1.1
  have hr : (atTick r v T).root ≤ m.root := by
    have h6 : m.root = (before r v k j).root := by unfold Moment.root; rw [C.store]
    rw [h6]; exact h2.2.trans h1.2
  refine ⟨has_sub ht (P := fun _ => True) ⟨?_, ?_, ?_⟩, hr⟩
  · exact ⟨fun x hx => by rw [C.votes.blocks]; exact h3.1.1 x hx, fun _ _ => .inr trivial⟩
  · exact ⟨fun x hx => by rw [C.votes.envelopes]; exact h3.2.1.1 x hx, fun _ _ => .inr trivial⟩
  · exact ⟨fun x hx => by rw [C.votes.observations]; exact h3.2.2.1 x hx, fun _ _ => .inr trivial⟩

/-! ## The moments of the level -/

/-- **A check before the vote** comes before the level reads the node at its vote. -/
theorem before_vote (hc : Clean r) {v : V} {s k : Nat} {m : Moment r} (hm : m ∈ checks r v k) (hs : (params r).slot (evtTime r k) = s) (hd : m.ac.voted ≠ (s : Int)) {x : Node} (hx : finds (evtTime r k) m = some x) :
    m.has ⊆ (EpbsRun.at r v (4 * s + 1)).has ∧ m.root ≤ (EpbsRun.at r v (4 * s + 1)).root := by
  have hv := hc.exec
  obtain ⟨-, -, -, -, hkind⟩ := check_in hv hm
  rw [hs] at hkind
  obtain ⟨j, e, ℓ, he, hl, ⟨hr, hnt⟩, rfl⟩ := hkind.resolve_left hd
  obtain ⟨hk, hnr, hsend⟩ := call_node hv he hl hr
  obtain ⟨-, -, -, -, h0, hh⟩ := call_event hv he
  have C : CheckAt v k j e ℓ ({ before r v k j with ac := taking (sp := params r) e.acPre (evtTime r k) ℓ.call } : Moment r) := ⟨he, hl, hr, rfl, .refl, (good_call hc he hl hh).1⟩
  have hf : ∀ {i}, i < r.2.events.length → Fine (sp := params r) (evtTime r i) (Reads.atCut r v i).node.ac (Reads.atCut r v i).node.fg := fun {i} hi => fine_atCut hv v i (Family.cutTime_succ_mem hv hi).1 fun _ hl _ => evtTime_mono hv hl.le hi
  rcases at_cases (r := r) v (4 * s + 1) with ⟨-, h⟩ | ⟨-, h⟩
  · -- it votes early, in this call or a later one
    rw [show (4 * s + 1) / 4 = s by omega] at h
    obtain ⟨k', j', e', ℓ', he', hl', -, a1, a2, em⟩ := h
    obtain ⟨ev', hev', -, -, h0', hh'⟩ := call_event hv he'
    have hk' := (List.getElem?_eq_some_iff.1 hev').1
    have hr' : ℓ'.call ≠ .restart := by
      intro h
      rw [(good_call hc he' hl' hh').2.2.1, h] at a2
      exact a1 a2
    obtain ⟨-, hnr', -⟩ := call_node hv he' hl' hr'
    have hs' : (params r).slot (evtTime r k') = s := by
      obtain ⟨-, h, -⟩ := (call_votes hc he' hl' hr').2.2.resolve_left fun h => a1 (h.symm.trans a2)
      exact_mod_cast h.symm.trans a2
    have p' := event_steps hv v hnr'
    have p := event_steps hv v hnr
    have em1 : (EpbsRun.at r v (4 * s + 1)).fg = (before r v k' j').fg := (congrArg Moment.fg em).trans rfl
    have em2 : (EpbsRun.at r v (4 * s + 1)).ac = taking (sp := params r) e'.acPre (evtTime r k') ℓ'.call := (congrArg Moment.ac em).trans rfl
    have em3 : (EpbsRun.at r v (4 * s + 1)).root = (before r v k' j').root := by unfold Moment.root; rw [em1]
    have order : k < k' ∨ k = k' ∧ j ≤ j' := by
      rcases lt_trichotomy k' k with h | rfl | h
      · refine absurd ?_ hd
        have h3 := (p'.call_to h0' (hf hk') he' hl').2.2.1 (a2.trans (congrArg Int.ofNat hs'.symm))
        have h4 := voted_on hv (Nat.succ_le_of_lt h) (h3.trans (congrArg Int.ofNat hs')) fun i a b => slot_between hv (i := k') (by omega) b.le hk hs' hs
        exact (p.call_from he hl).1.elim (·.trans h4) (·.trans (congrArg Int.ofNat hs))
      · refine .inr ⟨rfl, not_lt.1 fun h => absurd ?_ hd⟩
        exact ((p.call_next h0 (hf hk) he' hl' h he hl).2 (a2.trans (congrArg Int.ofNat hs'.symm))).trans (congrArg Int.ofNat hs)
      · exact .inl h
    rcases order with hlt | ⟨rfl, hle⟩
    · obtain ⟨b1, b2⟩ := before_end hc hk hh j
      have b3 := cut_later hc v (Nat.succ_le_of_lt hlt)
      have b4 := before_later hc hk' hh' (Nat.zero_le j')
      have c1 := (call_kept hv he hl hr).1.mono (Q := fun _ => True) fun _ _ => trivial
      have c2 := (cuts_add hv v (Nat.succ_le_of_lt hlt)).1.mono (Q := fun _ => True) fun _ _ => trivial
      have c3 := (p'.adds_call h0' (fun h => h rfl) (hf hk') he' hl').1.mono (Q := fun _ => True) fun _ _ => trivial
      refine ⟨has_sub ?_ (P := fun _ => True) ?_, ?_⟩
      · rw [em1]; exact b1.trans (b3.1.trans b4.1)
      · rw [em2]; exact c1.trans (c2.trans c3)
      · rw [em3]; exact b2.trans (b3.2.trans b4.2)
    · obtain ⟨b1, b2⟩ := before_later hc hk hh hle
      refine ⟨has_sub (by rw [em1]; exact b1) (P := fun _ => True) ?_, by rw [em3]; exact b2⟩
      rw [em2]
      rcases hle.eq_or_lt with rfl | hlt
      · obtain rfl := Option.some.inj (he.symm.trans he')
        obtain rfl := Goldilocks.Cut.ac.inj (hl.symm.trans hl')
        exact .refl
      · exact (p.next_stores h0 (hf hk) he hl hlt he' hl').mono fun _ _ => trivial
  · -- the level reads it before its tick
    rw [h]
    refine C.until hc ?_
    by_contra hkc
    obtain ⟨ev, hev, hy⟩ := log_event he
    have hp : ev.phase ≠ 0 := by
      cases ev with
      | restart w t => obtain rfl : w = v := hy; exact absurd hev (hnr t)
      | tick | deliver => nofun
    have ht := (event_between (T' := 0) hv hev hp).1 (not_lt.1 hkc)
    have hj := (finds_some hx).1
    have hj' : AC.joined (paramsOf r v) (Reads.atCut r v k).node.ac (evtTime r k) := by
      unfold AC.joined at hj ⊢
      rw [← (call_votes hc he hl hr).2.1, ← (taking_same (sp := params r) e.acPre (evtTime r k) ℓ.call).2.1]
      exact hj
    exact hd (late_voted hv he hl hr hnt hs ht hj (joined_awake hv hsend hj' _ (time_mono (by rw [show (paramsOf r v).slot (evtTime r k) = s from hs]; omega)) ht))

/-- **At each early confirmation a node goes by what it knows then** (`Optimistic.Timed.moments`). -/
theorem quick_moments (hc : Clean r) (c W η : Time) (v : V) (s d : Nat) : ∀ w ∈ quick r v s d, ∃ N,
    Optimistic.Between (record r) justified (knows r) (run r c W η) v (4 * s) (4 * s + d) N ∧ w.limits = N.limits (record r) ∧ w.votes.resolved = {x ∈ w.votes.all | x.2 ∈ N.chains ∧ N.root ≤ x.2} := by
  intro w hw
  have hv := hc.exec
  obtain ⟨k, hk, hs, m, hm, hd, x, hx, rfl⟩ := mem_quick.1 hw
  obtain ⟨j, e, ℓ, C⟩ := check_at hc hm
  obtain ⟨ev, hev, hy⟩ := log_event C.entry
  have hp : ev.phase ≠ 0 := by
    cases ev with
    | restart w t => obtain rfl : w = v := hy; exact ((check_in hv hm).2.1 t hev).elim
    | tick | deliver => nofun
  have h4 : cut r (4 * s) ≤ k := not_lt.1 fun h => by
    have h1 := (event_between (T := 0) hv hev hp).2 h
    refine absurd h1 (not_lt.2 (le_of_eq_of_le ?_ ((ProtocolBlocks.ts_le_iff_le_slot (params r) (Family.cutTime_succ_mem hv hk).1 (s : Nat)).2 (Int.ofNat_le.2 hs.ge))))
    change ((4 * s : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((s : Nat) : Int)
    push_cast; ring
  have low := C.since hc h4
  rw [← at_eq (r := r) (v := v) (T := 4 * s) (by omega)] at low
  have up : m.has ⊆ (EpbsRun.at r v (4 * s + d)).has ∧ m.root ≤ (EpbsRun.at r v (4 * s + d)).root := by
    rcases hd with ⟨rfl, hd⟩ | ⟨rfl, -⟩
    · exact before_vote hc hm hs hd hx
    · rw [at_eq (by omega)]
      exact C.until hc ((lt_cut hv hev).2 (.inl (by rw [← evtTime_of_getElem hev]; exact finds_time hs hx)))
  have g := C.good
  refine ⟨m.known, ⟨⟨low.1, up.1⟩, fun b hb a ha => has_below hc g hb ha, ⟨low.2, up.2⟩, ?_, fun p e => ?_⟩, rfl, rfl⟩
  · refine (g.isStore.root_final (sound hc)).imp (fun e => congrArg (Place.mk · .open) (Slots.Name.ext e)) fun ⟨A, hA, i, e⟩ => ?_
    exact ⟨⟨⟨A.root⟩, .open⟩, ⟨A, hA, rfl, nofun⟩, i, congrArg (Option.map onSpot) e⟩
  · obtain ⟨q, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨A, hA, e⟩ := g.isStore.pair_justified (sound hc) e1
    exact ⟨⟨⟨A.root⟩, .open⟩, ⟨A, hA, rfl, nofun⟩, congrArg (Option.map onSpot) e⟩

/-- info: 'Consensus.Layers.Slots.EpbsRun.quick_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quick_moments
end Consensus.Layers.Slots.EpbsRun
end
