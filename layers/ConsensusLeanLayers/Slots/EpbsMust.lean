module
public import ConsensusLeanLayers.Slots.EpbsLockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun

public section

/-! # An ePBS node confirms early when it must

Whatever a node gets, a vote, a block or a payload, it checks with it at once. So some check of the
slot had all that the node has 2 delays into the slot (`Caught`). `quick_must` follows: a block that
three quarters back then is confirmed early, or one above it (`Quick.Rule.must`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- What a check reads, and since when the node is up. -/
@[expose] def poolOf {n : Nat} (A : State n) := (A.heads, A.blocks, A.envelopes, A.restartTime)

theorem pool_stays {n : Nat} : Stays (n := n) poolOf := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- **One of the checks `ms` had all that the node has now**, or the node has no vote of slot `s + 1`. -/
@[expose] def Caught (s : Nat) (ms : List (Time × Moment r)) (A : State (Fintype.card V)) : Prop :=
  (∀ y ∈ A.heads, y.1.slot ≠ s + 1) ∨ ∃ x ∈ ms, Good x.1 x.2 ∧ (∀ y ∈ A.heads, y ∈ x.2.ac.heads) ∧ (∀ y ∈ A.blocks, (eraseBlock y.1, y.2) ∈ x.2.ac.blocks) ∧
    (∀ y ∈ A.envelopes, y ∈ x.2.ac.envelopes) ∧ x.2.ac.restartTime = A.restartTime

namespace Caught
variable {s : Nat} {ms ms' : List (Time × Moment r)} {A A' : State (Fintype.card V)}

theorem congr (h : Caught s ms A) (e : poolOf A' = poolOf A) (hm : ∀ x ∈ ms, x ∈ ms') : Caught s ms' A' := by
  obtain ⟨e1, e⟩ := Prod.mk.inj e
  obtain ⟨e2, e⟩ := Prod.mk.inj e
  obtain ⟨e3, e4⟩ := Prod.mk.inj e
  unfold Caught
  rw [e1, e2, e3, e4]
  exact h.imp id fun ⟨x, hx, h⟩ => ⟨x, hm x hx, h⟩

theorem here {t : Time} {m : Moment r} (g : Good t m) (hm : (t, m) ∈ ms) : Caught s ms m.ac :=
  .inr ⟨_, hm, g, fun _ h => h, fun y hy => (congrArg (fun B => (B, y.2) ∈ m.ac.blocks) (g.fine.plainState y hy)).mpr hy, fun _ h => h, rfl⟩

theorem erase (h : Caught s ms A) : Caught s ms (eraseState A) := by
  refine h.imp id fun ⟨x, hx, g, h1, h2, h3, h4⟩ => ⟨x, hx, g, h1, fun y hy => ?_, h3, h4⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  exact h2 z hz

/-- **A call** checks with what it brings. -/
theorem call (hc : Faithful r) {v : V} {k j : Nat} {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) (hr : ℓ.call ≠ .restart)
    (hs : (params r).slot (evtTime r k) = s + 1) (hlt : evtTime r k < time r (4 * s + 6)) (h : Caught s ms e.acPre) : Caught s (ms ++ (atCall r v k j).map (evtTime r k, ·)) e.acPost := by
  have hv := hc.exec
  obtain ⟨-, -, -, -, h0, hh⟩ := call_event hv he
  obtain ⟨g, hfr, hpost, hem⟩ := good_call hc he hl hh
  set t := evtTime r k with ht
  set A : State (Fintype.card V) := taking (sp := params r) e.acPre t ℓ.call with hA
  set m : Moment r := { before r v k j with ac := A } with hm
  have hΦ : eraseFrame ℓ.frame = m.fg.toFrame := hfr ▸ g.fine.frame
  have hacall : atCall r v k j = (match ℓ.call with | .message _ | .block _ => [m] | _ => []) ++ casting m t ℓ.emits := by
    unfold atCall
    rw [he]
    dsimp only
    rw [hl]
    rfl
  have opt : ∀ B : State (Fintype.card V), poolOf (AC.optimistic (params r) B m.fg.toFrame t) = poolOf B := fun B => by
    obtain ⟨lk, lc, qs, e, -⟩ := AC.optimistic_eq (params r) B m.fg.toFrame t
    rw [e]; rfl
  -- a try to vote
  have tried : ∀ {A' : State (Fintype.card V)} {ms' : List (Time × Moment r)}, Good t ({ m with ac := A' } : Moment r) → Caught s ms' A' →
      (e.acPost = (AC.tryHead (params r) A' m.fg.toFrame t (r.2.ownKey v)).1 ∧ ℓ.emits = (AC.tryHead (params r) A' m.fg.toFrame t (r.2.ownKey v)).2) → Caught s (ms' ++ (casting m t ℓ.emits).map (t, ·)) e.acPost := by
    rintro A' ms' g' h' ⟨e1, e2⟩
    rcases tries (sp := params r) (A := A') (Φ := m.fg.toFrame) (t := t) (r.2.ownKey v) with h1 | ⟨-, U, ⟨q, hU⟩, ⟨-, h1⟩ | ⟨-, x, d, h1⟩⟩
    · rw [e1, h1]; exact h'.congr rfl fun x hx => List.mem_append_left _ hx
    · rw [e1, h1]; exact h'.congr (by rw [hU]; rfl) fun x hx => List.mem_append_left _ hx
    · rw [e1, e2, h1]
      set y : HeadVote (Fintype.card V) := ⟨r.2.ownKey v, (params r).slot t, x⟩
      have hown : OwnVotes (params r) (r.2.ownKey v) t A' (AC.receive (params r) U t (.head y)) := by
        refine (OwnVotes.same (A' := U) ?_).trans (.own (.inl ⟨y, rfl, rfl, rfl⟩))
        rw [hU]; rfl
      have g2 : Good t ({ m with ac := AC.receive (params r) U t (.head y) } : Moment r) := g'.votes hown
      refine Caught.congr (A := AC.receive (params r) U t (.head y)) (Caught.here (ms := ms' ++ (casting m t [⟨.head y, U, d⟩]).map (t, ·)) g2 ?_) (opt _) fun _ h => h
      refine List.mem_append_right _ (List.mem_map.2 ⟨_, ?_, rfl⟩)
      exact List.mem_singleton.2 rfl
  have still : poolOf e.acPost = poolOf A → Caught s ms A → Caught s (ms ++ (atCall r v k j).map (t, ·)) e.acPost := fun h1 h2 => h2.congr h1 fun x hx => List.mem_append_left _ hx
  have checked : (match ℓ.call with | .message _ | .block _ => [m] | _ => []) = [m] → (e.acPost = (AC.tryHead (params r) (AC.optimistic (params r) A m.fg.toFrame t) m.fg.toFrame t (r.2.ownKey v)).1 ∧ ℓ.emits = (AC.tryHead (params r) (AC.optimistic (params r) A m.fg.toFrame t) m.fg.toFrame t (r.2.ownKey v)).2) →
      Caught s (ms ++ (atCall r v k j).map (t, ·)) e.acPost := by
    intro h1 h2
    have h3 : Caught s (ms ++ [(t, m)]) A := Caught.here g (List.mem_append_right _ (List.mem_singleton.2 rfl))
    have key := tried (g.votes (k := r.2.ownKey v) (.optimistic _)) (h3.congr (opt A) fun _ h => h) h2
    rw [hacall, h1, List.map_append, ← List.append_assoc]
    exact key
  have plain : (∀ x, ℓ.call ≠ .message x) → (∀ B, ℓ.call ≠ .block B) → A = eraseState e.acPre := fun h1 h2 => by
    rw [hA]
    rcases hcl : ℓ.call with _ | _ | _ | x | B | _
    · rfl
    · rfl
    · rfl
    · exact (h1 x hcl).elim
    · exact (h2 B hcl).elim
    · rfl
  rcases hcl : ℓ.call with _ | _ | _ | x | B | _
  · have hAe := plain (by rw [hcl]; exact nofun) (by rw [hcl]; exact nofun)
    have hCA : Caught s ms A := by rw [hAe]; exact h.erase
    have e1 : e.acPost = (AC.tick (params r) A m.fg.toFrame t (r.2.ownKey v)).1 := by rw [hpost, hA, hcl, ← hΦ]; rfl
    have e2 : ℓ.emits = (AC.tick (params r) A m.fg.toFrame t (r.2.ownKey v)).2 := by rw [hem, hA, hcl, ← hΦ]; rfl
    have hno : t ≠ (params r).ts ((params r).slot t) + 2 * (params r).Δ := by
      rw [hs]
      refine hlt.trans_eq ?_ |>.ne
      change ((4 * s + 6 : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC
      push_cast; ring
    by_cases hj : AC.joined (params r) A t ∧ t = (params r).ts ((params r).slot t) + (params r).Δ
    · have hT : AC.tick (params r) A m.fg.toFrame t (r.2.ownKey v) = AC.tryHead (params r) A m.fg.toFrame t (r.2.ownKey v) := by
        unfold AC.tick
        dsimp only
        rw [ite_eq_right (not_not.2 hj.1), ite_eq_left hj.2]
      rw [hT] at e1 e2
      have key := tried g hCA ⟨e1, e2⟩
      rw [hacall, show (match ℓ.call with | .message _ | .block _ => [m] | _ => []) = ([] : List (Moment r)) from by rw [hcl], List.nil_append]
      exact key
    · have hT : AC.tick (params r) A m.fg.toFrame t (r.2.ownKey v) = (A, []) := by
        unfold AC.tick
        dsimp only
        by_cases h1 : AC.joined (params r) A t
        · rw [ite_eq_right (not_not.2 h1), ite_eq_right fun h => hj ⟨h1, h⟩, ite_eq_right hno]
          rfl
        · rw [ite_eq_left h1]
          rfl
      rw [hT] at e1
      exact still (by rw [e1]; rfl) hCA
  · have hAe := plain (by rw [hcl]; exact nofun) (by rw [hcl]; exact nofun)
    obtain ⟨qs, hq, -⟩ := AC.proposal_eq (params r) (A := A) (Φ := m.fg.toFrame) (t := t)
    have e1 : e.acPost = (AC.proposal (params r) A m.fg.toFrame t).1 := by rw [hpost, hA, hcl, ← hΦ]; rfl
    rw [hq] at e1
    exact still (by rw [e1]; rfl) (by rw [hAe]; exact h.erase)
  · have hAe := plain (by rw [hcl]; exact nofun) (by rw [hcl]; exact nofun)
    have e1 : e.acPost = A := by rw [hpost, hA, hcl]; rfl
    exact still (by rw [e1]; rfl) (by rw [hAe]; exact h.erase)
  · refine checked (by rw [hcl]) ?_
    rw [hpost, hem, hA, hcl, ← hΦ]
    exact ⟨rfl, rfl⟩
  · refine checked (by rw [hcl]) ?_
    rw [hpost, hem, hA, hcl, ← hΦ]
    exact ⟨rfl, rfl⟩
  · exact absurd hcl hr

/-- **An event** that is no restart of the node. -/
theorem event (hc : Faithful r) {v : V} {k : Nat} (hT : ∀ ev, r.2.events[k]? = some ev → ev.node = v → ev.phase ≠ 0 → (params r).slot (evtTime r k) = s + 1 ∧ evtTime r k < time r (4 * s + 6))
    (h : Caught s ms (cutAt r v k).ac) (hnr : ∀ u, r.2.events[k]? ≠ some (.restart v u)) : Caught s (ms ++ (checks r v k).map (evtTime r k, ·)) (cutAt r v (k + 1)).ac := by
  have hv := hc.exec
  have key := (event_keeps hv pool_stays v k).through (fun j z => ∃ A : State (Fintype.card V), poolOf A = z ∧ Caught s (ms ++ ((List.range j).flatMap (atCall r v k)).map (evtTime r k, ·)) A)
    ⟨(cutAt r v k).ac, rfl, by simp only [List.range_zero, List.flatMap_nil, List.map_nil, List.append_nil]; exact h⟩ fun j e he hfg ⟨A, hA, h⟩ => ⟨e.acPost, rfl, ?_⟩
  · obtain ⟨A, hA, h⟩ := key.1
    rw [checks_eq]
    exact h.congr hA.symm fun _ h => h
  · have e4 : ((List.range (j + 1)).flatMap (atCall r v k)).map (evtTime r k, ·) = ((List.range j).flatMap (atCall r v k)).map (evtTime r k, ·) ++ (atCall r v k j).map (evtTime r k, ·) := by
      rw [List.range_succ, List.flatMap_append, List.map_append]
      simp
    rw [e4, ← List.append_assoc]
    have h' : Caught s _ e.acPre := h.congr hA.symm fun _ h => h
    rcases hcut : e.cut with a | ℓ
    · exact h'.congr (hfg fun a h => by rw [hcut] at h; cases h) fun x hx => List.mem_append_left _ hx
    obtain ⟨ev, hev, hy, -⟩ := call_event hv he
    have hp : ev.phase ≠ 0 := by
      cases ev with
      | restart w t => obtain rfl : w = v := hy; exact (hnr t hev).elim
      | _ => nofun
    have hr : ℓ.call ≠ .restart := by
      intro hr
      rcases (event_steps hv v hnr).calls he hcut with h | ⟨B, h⟩
      · exact h hr
      · rw [hr] at h; cases h
    obtain ⟨h3, h4⟩ := hT ev hev hy hp
    exact h'.call hc he hcut hr h3 h4

/-- **From the start of slot `s + 1` until 2 delays into it**, for a node that does not restart. -/
theorem cuts (hc : Faithful r) {v : V} (hnr : ∀ l, cut r (4 * (s + 1)) ≤ l → l < cut r (4 * s + 6) → ∀ u, r.2.events[l]? ≠ some (.restart v u)) {k : Nat} (h1 : cut r (4 * (s + 1)) ≤ k) (h2 : k ≤ cut r (4 * s + 6)) :
    Caught s (checked r v (s + 1) k) (cutAt r v k).ac := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  induction k, h1 using Nat.le_induction with
  | base =>
    -- no vote is from a later slot than its time
    refine .inl fun y hy hs => ?_
    have h3 := (heard_before hv v (4 * (s + 1))).1 y hy
    obtain ⟨-, hslot, -⟩ := Family.poolInv_iff.1 (Family.poolInv hv v (cut r (4 * (s + 1))))
    obtain ⟨h0, h4⟩ := Family.slotOk_iff.1 hslot _ hy
    refine absurd h3 (not_lt.2 (le_of_eq_of_le ?_ ((ProtocolBlocks.ts_le_iff_le_slot (params r) h0 (s + 1 : Nat)).2 (Int.ofNat_le.2 (hs.ge.trans h4)))))
    change ((4 * (s + 1) : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int)
    push_cast; ring
  | succ k h1 ih =>
    have h' := ih (Nat.le_of_succ_le h2)
    have hT : ∀ ev, r.2.events[k]? = some ev → ev.node = v → ev.phase ≠ 0 → (params r).slot (evtTime r k) = s + 1 ∧ evtTime r k < time r (4 * s + 6) := fun ev hev _ hp => by
      have h3 := (event_between (T' := 0) hv hev hp).1 h1
      have h4 := (event_between (T := 0) hv hev hp).2 (Nat.lt_of_succ_le h2)
      exact ⟨slot_at h3 (h4.trans_le (time_mono (by omega))), h4⟩
    have hn := hnr k h1 (Nat.lt_of_succ_le h2)
    have hd : (params r).slot (evtTime r k) = s + 1 ∨ checks r v k = [] := by
      rcases hm : checks r v k with _ | ⟨m, ms⟩
      · exact .inr rfl
      · obtain ⟨j, e, ℓ, he, -⟩ := mem_checks.1 (hm ▸ List.mem_cons_self : m ∈ checks r v k)
        obtain ⟨ev, hev, hy⟩ := log_event he
        refine .inl (hT ev hev hy ?_).1
        cases ev with
        | restart w t => obtain rfl : w = v := hy; exact (hn t hev).elim
        | _ => nofun
    rw [checked_succ _ _ _ hd]
    exact h'.event hc hT hn

end Caught

/-- The root at a check is below that at the end of the event. -/
theorem check_root [Ordered r] (hc : Faithful r) {v : V} {l : Nat} {m : Moment r} (hm : m ∈ checks r v l) : m.root ≤ (cutAt r v (l + 1)).root := by
  obtain ⟨j, e, ℓ, he, -, h⟩ := mem_checks.1 hm
  obtain ⟨ev, hev, -, -, -, hh⟩ := call_event hc.exec he
  have key := (before_end hc (List.getElem?_eq_some_iff.1 hev).1 hh j).2
  rcases h with ⟨-, rfl⟩ | ⟨x, -, y, -, rfl⟩ <;> exact key

variable [Ordered r]

/-- **A block that three quarters back 2 delays into the slot is confirmed early**, or one above it, if no lock is against it. -/
theorem quick_must (hc : Faithful r) (c W η : Time) {v : V} {s : Nat} (hu : v ∈ (run r c W η).awake s) {C : Spot r} (hr : (limits r v (4 * (s + 1) + 2)).root ≤ C)
    (h3 : ThreeQuarters (fun _ A => A.ncard) (committee r c W η) (s + 1) ((run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2)) C)
    (hS : ∀ M ∈ ((quick r).stock (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (uses r c W η) (run r c W η) v s).all, OneChain C M.block)
    (hw : ∀ w ∈ (quick r).all v (s + 1), OneChain C w.block) : ∃ w ∈ (quick r).all v (s + 1), C ≤ w.block := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨⟨hh, haw⟩, -⟩ : v ∈ (epbsToday r c W η).up s 6 ∧ time r (4 * s + 6) ≤ r.2.horizon := hu.resolve_right fun h => absurd h.1 (by omega)
  have haw : ∀ u, time r (4 * s) ≤ u → u ≤ time r (4 * s + 6) → r.1.awake v u = true := haw
  have hh : r.2.point.HonestAt v (time r (4 * s + 6)) := hh
  set m := atTick r v (4 * s + 6) with hm
  have g : Good (time r (4 * s + 6)) m := good_atTick hv hh
  have hat : EpbsRun.at r v (4 * (s + 1) + 2) = m := at_eq (by omega)
  have hlook : ((run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2)).resolved = {x ∈ m.heads (s + 1) | x.2 ∈ m.has ∧ m.root ≤ x.2} := by
    change {x ∈ (EpbsRun.at r v (4 * (s + 1) + 2)).heads (s + 1) | x.2 ∈ (EpbsRun.at r v (4 * (s + 1) + 2)).has ∧ (EpbsRun.at r v (4 * (s + 1) + 2)).root ≤ x.2} = _
    rw [hat]
  have hr : m.root ≤ C := by
    have h : (EpbsRun.at r v (4 * (s + 1) + 2)).root ≤ C := hr
    rwa [hat] at h
  have before_cut : ∀ {l : Nat}, l < cut r (4 * s + 6) → l < r.2.events.length → evtTime r l ≤ time r (4 * s + 6) := fun {l} h hl => by
    have he := List.getElem?_eq_getElem hl
    rw [evtTime_of_getElem he]
    exact ((lt_cut hv he).1 h).elim le_of_lt fun h => h.1.le
  have stay : ∀ l, cut r (4 * s) ≤ l → l < cut r (4 * s + 6) → ∀ u, r.2.events[l]? ≠ some (.restart v u) := fun l a b u h =>
    no_restart hv haw a (before_cut b (List.getElem?_eq_some_iff.1 h).1) u h
  have hcc : cut r (4 * (s + 1)) ≤ cut r (4 * s + 6) := cut_le (time_mono (by omega))
  have key := Caught.cuts hc (v := v) (s := s) (fun l a b => stay l ((cut_le (time_mono (by omega))).trans a) b) hcc le_rfl
  rcases key with h | ⟨x, hx, gx, a1, a2, a3, a4⟩
  · -- without votes nobody backs it
    exfalso
    have h0 : backers ((run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2)) C ∩ committee r c W η (s + 1) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨⟨X, hX, -⟩, -⟩
      rw [hlook] at hX
      obtain ⟨⟨y, u, hy, -, hs, -⟩, -⟩ := hX
      exact h (y, u) hy hs
    unfold ThreeQuarters at h3
    dsimp only at h3
    rw [h0, Set.ncard_empty, committee_card hv] at h3
    have : 0 < (params r).committeeSize := seats_pos
    omega
  have P := (begins hc c W η v s).cuts hc hcc le_rfl
  rw [done_all hc, done_all hc] at P
  have must := P.1.1 x hx
  obtain ⟨l, hl, hsl, m', hm', rfl⟩ := mem_checked.1 hx
  obtain ⟨j, e, ℓ, he, -⟩ := mem_checks.1 hm'
  obtain ⟨ev, hev, hy⟩ := log_event he
  have hp : ev.phase ≠ 0 := by
    cases ev with
    | restart w t => obtain rfl : w = v := hy; exact ((check_in hv hm').2.1 t hev).elim
    | _ => nofun
  have hlt := (event_between (T := 0) hv hev hp).2 hl
  -- the node takes part
  have hj : AC.joined (params r) m'.ac (evtTime r l) := by
    unfold AC.joined
    rw [hsl]
    change m'.ac.restartTime ≤ ((4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) : Time) : WithBot Time)
    rw [show m'.ac.restartTime = _ from a4]
    change (Reads.atCut r v (cut r (4 * s + 6))).node.ac.restartTime ≤ _
    rcases restartTime_atCut (r := r) v (cut r (4 * s + 6)) with h | ⟨i, hi, u, hiu, h⟩ <;> rw [h]
    · exact bot_le
    refine WithBot.coe_le_coe.2 ?_
    have h4 := (lt_cut hv hiu).1 (not_le.1 fun h => stay i h hi u hiu)
    refine (h4.elim le_of_lt fun h => h.1.le : u ≤ time r (4 * s)).trans_eq ?_
    unfold time; push_cast; ring
  have hroot : m'.root ≤ C := ((check_root hc hm').trans (cut_later hc v (Nat.succ_le_of_lt hl)).2).trans hr
  have sub : backers ((run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2)) C ⊆ backers (⟨m'.heads (s + 1), {y ∈ m'.heads (s + 1) | y.2 ∈ m'.has ∧ m'.root ≤ y.2}, 0⟩ : Look V (Spot r)) C := by
    rintro z ⟨X, hX, hCX⟩
    rw [hlook] at hX
    obtain ⟨⟨y, u, hy, hu, hs, e⟩, hh, -⟩ := hX
    refine ⟨X, ⟨⟨y, u, a1 _ hy, hu, hs, e⟩, ?_, hroot.trans hCX⟩, hCX⟩
    change X ∈ m'.has
    rw [← gx.hasBy_top]
    have hh : X ∈ m.has := hh
    rw [← g.hasBy_top] at hh
    obtain ⟨A, u, hA, -, e, hp⟩ := hh
    have hA' : (A, u) ∈ m'.ac.blocks := by
      have h5 := a2 (A, u) hA
      rwa [show eraseBlock A = A from g.fine.plainState (A, u) hA] at h5
    refine ⟨A, u, hA', of_lt_top u, e, fun hX => ?_⟩
    obtain ⟨P, w, hP, -, hb⟩ := hp hX
    exact ⟨P, w, a3 _ hP, of_lt_top w, hb⟩
  obtain ⟨w, hw', hC⟩ := must hj hlt C hroot (h3.trans (Nat.mul_le_mul_left 4 (Set.ncard_le_ncard (Set.inter_subset_inter_left _ sub) (Set.toFinite _)))) hS fun w hw' => hw w (List.mem_append.2 hw')
  exact ⟨w, List.mem_append.2 hw', hC⟩

/-- info: 'Consensus.Layers.Slots.EpbsRun.quick_must' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quick_must

end Consensus.Layers.Slots.EpbsRun
end
