module
public import ConsensusLeanTest.Layers.Slots.EpbsLockChain
public import ConsensusLeanTest.Layers.Slots.EpbsVoting
import ConsensusLeanTest.Layers.Slots.EpbsCounts
import ConsensusLeanTest.Layers.Slots.EpbsSaved
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import Mathlib.Tactic.Ring

public section

/-! # The locks of an ePBS node at its vote

`locks_vote`: in the state in which a voter looks for its head it has the locks of the level, with
all that it confirmed early before its vote. So the walk of a voter starts at the same place as that
of the level (`start_voter`), and likewise for a proposer and a payload committee member. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V] [Ordered r]

/-- After its vote a node lists no early confirmation as one before it. -/
private theorem gives_none {s : Nat} {t : Time} {m : Moment r} (h : m.ac.voted = (s : Int)) : gives r s 1 t m = none :=
  ite_eq_right fun h' => h'.elim (fun h' => h'.2 h) fun h' => absurd h'.1 (by decide)

/-- The check that a call with a message or a block makes with what it takes. -/
@[expose] noncomputable def onTaking (m : Moment r) : (epbsAC (params r)).Call → List (Moment r)
  | .message _ | .block _ => [m]
  | _ => []

/-- **The early confirmations before the vote** are those up to the check in the call that votes. -/
theorem quick_split (hc : Clean r) {v : V} {s k j : Nat} {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) (hr : ℓ.call ≠ .restart)
    (hs : (params r).slot (evtTime r k) = s + 1) (_ : e.acPre.voted ≠ ((s + 1 : Nat) : Int)) (h2 : e.acPost.voted = ((s + 1 : Nat) : Int)) :
    let m : Moment r := { before r v k j with ac := taking (sp := params r) e.acPre (evtTime r k) ℓ.call }
    quick r v (s + 1) 1 = done r v (s + 1) 1 k ++ ((List.range j).flatMap (atCall r v k)).filterMap (gives r (s + 1) 1 (evtTime r k)) ++
      (onTaking m ℓ.call).filterMap (gives r (s + 1) 1 (evtTime r k)) := by
  intro m
  have hv := hc.exec
  obtain ⟨hk, hnr, -⟩ := call_node hv he hl hr
  have h0 := (Family.cutTime_succ_mem hv hk).1
  have hf := fine_atCut hv v k h0 fun _ hi _ => evtTime_mono hv hi.le hk
  have p := event_steps hv v hnr
  have hto := p.call_to h0 hf he hl
  have hpost : e.acPost.voted = ((clock ep (Model.pubOf r.1) (card_pos v)).slot (evtTime r k) : Int) := h2.trans (congrArg Int.ofNat hs.symm)
  have hcut : (Reads.atCut r v (k + 1)).node.ac.voted = ((s + 1 : Nat) : Int) := (hto.2.2.1 hpost).trans (congrArg Int.ofNat hs)
  -- checks with an own vote come after it
  have cast_none : ∀ {j e ℓ}, (eventLog r v k)[j]? = some e → e.cut = .ac ℓ → (casting (before r v k j) (evtTime r k) ℓ.emits).filterMap (gives r (s + 1) 1 (evtTime r k)) = [] := by
    intro j e ℓ he hl
    refine List.filterMap_eq_nil_iff.2 fun x hx => ?_
    obtain ⟨z, hz, h⟩ := List.mem_filterMap.1 hx
    split at h
    · rename_i y hy
      cases h
      refine gives_none ?_
      change (AC.receive (params r) z.readPoint (evtTime r k) z.msg).voted = _
      exact (AC.receive_voted ..).trans (((p.call_to h0 hf he hl).2.2.2 z hz y hy).1.trans (congrArg Int.ofNat hs))
    · cases h
  -- later events
  have late : done r v (s + 1) 1 r.2.events.length = done r v (s + 1) 1 (k + 1) := by
    suffices h : ∀ n, k + 1 ≤ n → n ≤ r.2.events.length → done r v (s + 1) 1 n = done r v (s + 1) 1 (k + 1) from h _ hk le_rfl
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ n hn ih =>
      intro hnl
      rw [← ih (Nat.le_of_succ_le hnl)]
      by_cases hsn : (params r).slot (evtTime r n) = s + 1
      · rw [done_succ _ _ _ _ (.inl hsn), List.filterMap_eq_nil_iff.2 fun x hx => ?_, List.append_nil]
        have h3 := voted_on hv hn hcut fun l a b => slot_between hv (i := k) (by omega) b.le (Nat.lt_of_succ_le hnl) hs hsn
        have h4 := (check_in hv hx).2.2.2.1
        rw [hsn] at h4
        exact gives_none (h4 h3)
      · unfold done
        rw [List.range_succ, List.filter_append, List.flatMap_append]
        simp [hsn]
  -- later calls of the event
  have rest : ∀ n, j + 1 ≤ n → n ≤ (eventLog r v k).length → ((List.range n).flatMap (atCall r v k)).filterMap (gives r (s + 1) 1 (evtTime r k)) = ((List.range (j + 1)).flatMap (atCall r v k)).filterMap (gives r (s + 1) 1 (evtTime r k)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ n hn ih =>
      intro hnl
      rw [← ih (Nat.le_of_succ_le hnl), List.range_succ, List.flatMap_append, List.filterMap_append]
      refine (congrArg (_ ++ ·) ?_).trans (List.append_nil _)
      rw [List.flatMap_singleton]
      have he' := List.getElem?_eq_getElem (Nat.lt_of_succ_le hnl)
      unfold atCall
      rw [he']
      dsimp only
      rcases hl' : ((eventLog r v k)[n]).cut with a | ℓ'
      · rfl
      dsimp only
      rw [List.filterMap_append, cast_none he' hl', List.append_nil]
      refine List.filterMap_eq_nil_iff.2 fun x hx => ?_
      have h3 := (p.call_next h0 hf he hl (Nat.lt_of_succ_le hn) he' hl').2 hpost
      have h4 : x = { before r v k n with ac := taking (sp := params r) ((eventLog r v k)[n]).acPre (evtTime r k) ℓ'.call } := by
        split at hx
        · exact List.mem_singleton.1 hx
        · exact List.mem_singleton.1 hx
        · cases hx
      rw [h4]
      exact gives_none (h3.trans (congrArg Int.ofNat hs))
  change done r v (s + 1) 1 r.2.events.length = _
  rw [late, done_succ _ _ _ _ (.inl hs), checks_eq, rest _ (List.getElem?_eq_some_iff.1 he).1 le_rfl, List.range_succ, List.flatMap_append, List.filterMap_append, List.append_assoc]
  refine congrArg (_ ++ ·) (congrArg (_ ++ ·) ?_)
  rw [List.flatMap_singleton]
  unfold atCall
  rw [he]
  dsimp only
  rw [hl]
  dsimp only
  rw [List.filterMap_append, cast_none he hl, List.append_nil]
  refine congrArg (List.filterMap _) ?_
  unfold onTaking
  cases hcl : ℓ.call <;> first | rfl | simp only [m, hcl]

/-- **At its vote** a node has the locks of the level, with all that it confirmed early before. `A` is the state in which it looks for a head. -/
theorem locks_vote (hc : Clean r) {c W η : Time} {v : V} {s : Nat} {t : Time} {A : State (Fintype.card V)} {x y k} (C : CastAt r v s t A x y k) :
    Tracks { EpbsRun.at r v (4 * s + 5) with ac := A } s (writing r s (first r c W η v s) (quick r v (s + 1) 1)) := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨e, hmem, ℓ, hl, z, hz, hzm⟩ := id C.own
  obtain ⟨j, he⟩ := List.mem_iff_getElem?.1 hmem
  obtain ⟨ev, hev, hy, hte, h0, hh⟩ := call_event hv he
  obtain ⟨-, -, hpost, hem⟩ := good_call hc he hl hh
  have hs : (params r).slot (evtTime r k) = s + 1 := C.time ▸ C.slot
  rw [hem] at hz
  have hr : ℓ.call ≠ .restart := fun h => by rw [h] at hz; cases hz
  obtain ⟨h1, h2⟩ : e.acPre.voted ≠ ((s + 1 : Nat) : Int) ∧ e.acPost.voted = ((s + 1 : Nat) : Int) := by
    rcases (step_casts (sp := params r) (r.2.ownKey v) e.acPre ℓ.frame (evtTime r k) ℓ.call).casts z hz with ⟨w, -, C⟩ | ⟨w, e, -⟩
    · have h1 := C.new; have h2 := C.noted; rw [hs] at h1 h2; exact ⟨h1, by rw [hpost]; exact h2⟩
    · rw [hzm] at e; cases e
  obtain ⟨hk, hnr, hsend⟩ := call_node hv he hl hr
  obtain ⟨hu, -, -, ⟨i, hat⟩, -, hle⟩ := vote_call hc c W η he hl hr h1 h2
  have hp : ev.phase ≠ 0 := by
    cases ev with
    | restart w u => obtain rfl : w = v := hy; exact (hnr u hev).elim
    | _ => nofun
  have hlt : evtTime r k < time r (4 * s + 6) := hle.trans_lt (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * s + 5 < 4 * s + 6)) hΔ)
  have h4 : time r (4 * (s + 1)) ≤ evtTime r k := by
    refine le_of_eq_of_le ?_ ((ProtocolBlocks.ts_le_iff_le_slot (params r) h0 (s + 1 : Nat)).2 (Int.ofNat_le.2 hs.ge))
    change ((4 * (s + 1) : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int)
    push_cast; ring
  have hk1 : cut r (4 * (s + 1)) ≤ k := not_lt.1 fun h => absurd ((event_between (T := 0) hv hev hp).2 h) (not_lt.2 h4)
  have hk2 : k < cut r (4 * s + 6) := (lt_cut hv hev).2 (.inl (by rw [hte]; exact hlt))
  have P := (((begins hc c W η v s).cuts hc hk1 hk2.le).event hc fun _ _ _ _ => ⟨hs, hlt⟩).2 j e he
  obtain ⟨b1, -, b3⟩ := taking_same (sp := params r) e.acPre (evtTime r k) ℓ.call
  have hP' : Prog r c W η v s _ _ _ (EpbsRun.at r v (4 * s + 5)) := P.mono (by rw [hat]; exact b3) (by rw [hat]; exact b1) (by rw [hat]) (by rw [hat]; exact le_rfl)
  have hne : (EpbsRun.at r v (4 * s + 5)).ac.voted ≠ ((s + 1 : Nat) : Int) := by rw [hat]; exact fun h => h1 (b1.symm.trans h)
  have split := quick_split hc he hl hr hs h1 h2
  rcases C.state with ⟨ht, rfl⟩ | ⟨ht, i', rfl⟩
  · -- with a message or a block
    have hseat : Seated c W η (EpbsRun.at r v (4 * s + 5)) := by
      rw [hat]
      exact (seated_atCut hv c W η v (k + 1) (Reads.atCut r v (k + 1)).node.fg).sub ((event_steps hv v hnr).call_to h0 (fine_atCut hv v k h0 fun _ hi _ => evtTime_mono hv hi.le hk) he hl).1
    have key := hP'.optimistic hc C.good hseat C.slot (by rw [← C.time]; exact hlt.trans_le (time_mono (by omega)))
    have K := (key.2.resolve_right fun h => hne ((AC.optimistic_voted ..).symm.trans h.1)).2.2
    have e1 : onTaking ({ before r v k j with ac := taking (sp := params r) e.acPre (evtTime r k) ℓ.call } : Moment r) ℓ.call = [{ before r v k j with ac := taking (sp := params r) e.acPre (evtTime r k) ℓ.call }] := by
      rcases step_head ℓ.call hz hzm with ⟨hnt, -⟩ | ⟨-, h, -⟩
      · rcases hcl : ℓ.call with _ | _ | _ | _ | _ | _
        · exact (hnt hcl).elim
        · rw [hcl] at hz; cases hz
        · rw [hcl] at hz; cases hz
        · rfl
        · rfl
        · exact (hr hcl).elim
      · rw [hs, C.time] at h
        refine absurd (h.trans ?_) ht.ne
        change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + r.1.ΔAC = ((4 * s + 5 : Nat) : Int) * r.1.ΔAC
        push_cast; ring
    have e2 : gives r (s + 1) 1 t (EpbsRun.at r v (4 * s + 5)) = gives r (s + 1) 1 (evtTime r k) { before r v k j with ac := taking (sp := params r) e.acPre (evtTime r k) ℓ.call } := by
      rw [hat, C.time]; rfl
    rw [e2] at K
    have one : ∀ m : Moment r, [m].filterMap (gives r (s + 1) 1 (evtTime r k)) = (gives r (s + 1) 1 (evtTime r k) m).toList := fun m => by
      cases h : gives r (s + 1) 1 (evtTime r k) m <;> simp [h]
    rw [show quick r v (s + 1) 1 = _ from split.trans (congrArg (_ ++ ·) ((congrArg (List.filterMap (gives r (s + 1) 1 (evtTime r k))) e1).trans (one _)))]
    exact K
  · -- in the tick
    have htick : ℓ.call = .tick := by
      by_contra hnt
      obtain ⟨-, -, hv'⟩ := call_votes hc he hl hr
      obtain ⟨-, -, hj, -⟩ := hv'.resolve_left fun h => h1 (h.symm.trans h2)
      have e5 : time r (4 * (s + 1) + 1) = evtTime r k := by rw [C.time, ht, show 4 * (s + 1) + 1 = 4 * s + 5 by ring]
      refine h1 (b1.symm.trans (late_voted hv he hl hr hnt hs e5.le (by unfold AC.joined at hj ⊢; exact (taking_same (sp := params r) e.acPre (evtTime r k) ℓ.call).2.1.symm ▸ hj) ?_))
      rw [e5]
      rcases hsend with h | ⟨o, h⟩
      · exact (show r.2.ExecutionValid from hv).tick_awake _ _ (List.mem_of_getElem? h)
      · exact (show r.2.ExecutionValid from hv).deliver_awake _ _ _ (List.mem_of_getElem? h)
    have K := (hP'.2.resolve_right fun h => hne h.1).2.2
    have e0 : onTaking ({ before r v k j with ac := taking (sp := params r) e.acPre (evtTime r k) ℓ.call } : Moment r) ℓ.call = [] := by rw [htick]; rfl
    rw [show quick r v (s + 1) 1 = _ from split.trans ((congrArg (_ ++ ·) (congrArg (List.filterMap (gives r (s + 1) 1 (evtTime r k))) e0)).trans (List.append_nil _))]
    exact K

/-! ## Where the walks start -/

section
variable (r) (c W η : Time)

/-- The protocol of the run. -/
noncomputable abbrev paper : Parts V (Spot r) := TodayEpbsQuick.protocol slot Slots.Name.root ep.k ep.c (committee r c W η) (limits r) (run r c W η) (mail r) (quick r)
end

/-- **The walk of a voter starts where the level says**: at the highest lock that binds its vote, or at the root. -/
theorem start_voter (hc : Clean r) (c W η : Time) {v : V} {s : Nat} (hu : v ∈ (run r c W η).up s 5) {t : Time} {A : State (Fintype.card V)} {x y k} (C : CastAt r v s t A x y k) :
    let Φ := (EpbsRun.at r v (4 * s + 5)).fg.toFrame
    ∃ X, IsGreatest (insert (limits r v (4 * s + 5)).root ((paper r c W η).binds (run r c W η) v s ((run r c W η).view (paper r c W η).ballot v s))) X ∧
      node Slots.Name.root X = AC.anchor (params r) (AC.unlock (params r) A Φ t (AC.views (params r) A Φ t false) s) Φ t := by
  intro Φ
  have hv := hc.exec
  obtain ⟨K, one⟩ := locks_vote hc (c := c) (W := W) (η := η) C
  obtain ⟨t', h1, -, -, h2⟩ := vote_votes hc c W η hu (b := (paper r c W η).ballot) fun S => rfl
  rw [show AC.views (params r) (EpbsRun.at r v (4 * s + 5)).ac (EpbsRun.at r v (4 * s + 5)).fg.toFrame t' false = AC.views (params r) (EpbsRun.at r v (4 * s + 5)).ac (EpbsRun.at r v (4 * s + 5)).fg.toFrame t false from EpbsRun.views_slot (sp := params r) (h1.trans C.slot.symm) false] at h2
  have h := C.good
  have hT : (paper r c W η).binds (run r c W η) v s ((run r c W η).view (paper r c W η).ballot v s) =
      Chain.Lock.block '' (given (limits r v (4 * s + 5)) (committee r c W η) s ((run r c W η).view (paper r c W η).ballot v s) (writing r s (first r c W η v s) (quick r v (s + 1) 1))).all := by
    change Chain.Lock.block '' ((if ((run r c W η).view (paper r c W η).ballot v s).time = 4 * s + 5 then _ else _ : Stock (Spot r)).voted _ _ v s _).all = _
    rw [ite_eq_left (show ((run r c W η).view (paper r c W η).ballot v s).time = 4 * s + 5 from rfl)]
    rfl
  obtain ⟨lk, lc, q, i, rfl⟩ : ∃ lk lc q i, A = { (EpbsRun.at r v (4 * s + 5)).ac with locks := lk, latestConfirmed := lc, tallies := q, input := i } := by
    rcases C.state with ⟨-, h⟩ | ⟨-, i, h⟩
    · obtain ⟨lk, lc, q, e, -⟩ := AC.optimistic_eq (params r) (EpbsRun.at r v (4 * s + 5)).ac (EpbsRun.at r v (4 * s + 5)).fg.toFrame t
      exact ⟨lk, lc, _, _, h.trans e⟩
    · exact ⟨_, _, _, i, h⟩
  obtain ⟨X, hX, -, e⟩ := Stocked.start (sp := params r) (A := { (EpbsRun.at r v (4 * s + 5)).ac with locks := lk, latestConfirmed := lc, tallies := q, input := i }) (t := t) (n := s) (committee := committee r c W η) (m := s) (h.sees hc) (h.inFrame hc) h2 (view_seated hc c W η v s _) (committee_card hv c W η s) (finite_below hc) (C.slot.symm ▸ K)
    (one.given (Reading.tree (sound hc)) _ _ _ _)
  exact ⟨X, hT ▸ hX, e⟩

/-- **So does the walk of a proposer**, with the locks that it had when its slot began. -/
theorem start_proposer (hc : Clean r) (c W η : Time) {v : V} {s : Nat} (hu : v ∈ (run r c W η).up s 4) :
    let m := atTick r v (4 * (s + 1))
    let Φ := m.fg.toFrame
    let t := time r (4 * (s + 1))
    ∃ X, IsGreatest (insert (limits r v (4 * s + 4)).root ((paper r c W η).binds (run r c W η) v s ((run r c W η).look v s 4 (4 * s + 4)))) X ∧
      node Slots.Name.root X = AC.anchor (params r) (AC.unlock (params r) m.ac Φ t (AC.views (params r) m.ac Φ t true) s) Φ t := by
  intro m Φ t
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨⟨hh, -⟩, -⟩ : v ∈ (epbsToday r c W η).up s 4 ∧ time r (4 * s + 4) ≤ r.2.horizon := hu.resolve_right fun h => absurd h.1 (by omega)
  have hh : r.2.point.HonestAt v (time r (4 * (s + 1))) := hh
  have h : Good t m := good_atTick hv hh
  have hslot : (params r).slot t = s + 1 := slot_at le_rfl (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * (s + 1) < 4 * (s + 1 + 1))) hΔ)
  have hat : EpbsRun.at r v (4 * s + 4) = m := at_eq (by omega)
  have hlim : limits r v (4 * s + 4) = m.known.limits (record r) := congrArg (fun m : Moment r => m.known.limits (record r)) hat
  have hlook : (run r c W η).look v s 4 (4 * s + 4) = ⟨m.heads s, {x ∈ m.heads s | x.2 ∈ m.has ∧ m.root ≤ x.2}, 4 * s + 4⟩ := by
    change (⟨(EpbsRun.at r v (4 * s + 4)).heads s, {x ∈ (EpbsRun.at r v (4 * s + 4)).heads s | x.2 ∈ (EpbsRun.at r v (4 * s + 4)).has ∧ (EpbsRun.at r v (4 * s + 4)).root ≤ x.2}, _⟩ : Look V (Spot r)) = _
    rw [hat]
  have hviews : AC.views (params r) m.ac Φ t true = m.ac.headView Φ s ⊤ := by
    unfold AC.views
    simp only [hslot, Nat.succ_ne_zero, dite_false, dite_true, ite_true, Nat.add_sub_cancel]
    rfl
  have hS := h.sameHeads hc (s := s) (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * (s + 1) < 4 * s + 6)) hΔ) (4 * s + 4)
  rw [← hlook] at hS
  obtain ⟨K, one⟩ := locks_proposal hc c W η v s
  have hcom : heard ((run r c W η).look v s 4 (4 * s + 4)).all ⊆ committee r c W η s := by
    rw [hlook]
    exact fun x ⟨X, hX⟩ => (seated_atCut hv c W η v _ m.fg).heads s x X hX
  have hT : (paper r c W η).binds (run r c W η) v s ((run r c W η).look v s 4 (4 * s + 4)) =
      Chain.Lock.block '' (given (limits r v (4 * s + 4)) (committee r c W η) s ((run r c W η).look v s 4 (4 * s + 4)) (first r c W η v s)).all := by
    change Chain.Lock.block '' ((if ((run r c W η).look v s 4 (4 * s + 4)).time = 4 * s + 5 then _ else _ : Stock (Spot r)).voted _ _ v s _).all = _
    rw [ite_eq_right (by change ¬ 4 * s + 4 = 4 * s + 5; omega)]
    rfl
  obtain ⟨X, hX, -, e⟩ := Stocked.start (sp := params r) (A := m.ac) (t := t) (n := s) (committee := committee r c W η) (m := s) (h.sees hc) (h.inFrame hc) hS hcom (committee_card hv c W η s) (finite_below hc) (hslot.symm ▸ K)
    (one.given (Reading.tree (sound hc)) _ _ _ _)
  exact ⟨X, by rw [hT, hlim]; exact hX, by rw [hviews]; exact e⟩

/-- **Right after the count** an awake node has the locks of the level, and those that the level writes at this count are locks of this slot. -/
theorem count_state (hc : Clean r) (c W η : Time) {v : V} {s : Nat} (hu : v ∈ (run r c W η).awake s) (i) :
    let m := atTick r v (4 * s + 6)
    Counted { m with ac := AC.regular (params r) { m.ac with input := i } m.fg.toFrame (time r (4 * s + 6)) s } s (after r c W η v s) ∧ ∀ X, (run r c W η).result v s = some X →
      ∀ M ∈ newly (params r) (limits r v (4 * s + 6)) (committee r c W η) s (fun i _ => (run r c W η).notes v i) (full r c W η v s), M.kind = "fast" → m.root ≤ M.block →
        ∃ L ∈ (AC.regular (params r) { m.ac with input := i } m.fg.toFrame (time r (4 * s + 6)) s).locks, L.slot = s ∧ L.fast = true ∧ node Slots.Name.root M.block = L.target ∧ M.last = L.expiry ∧ L.expiry = AC.fastExpiry (params r) { m.ac with input := i } m.fg.toFrame (time r (4 * s + 6)) s := by
  intro m
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨⟨hh, haw⟩, -⟩ : v ∈ (epbsToday r c W η).up s 6 ∧ time r (4 * s + 6) ≤ r.2.horizon := hu.resolve_right fun h => absurd h.1 (by omega)
  have haw : ∀ u, time r (4 * s) ≤ u → u ≤ time r (4 * s + 6) → r.1.awake v u = true := haw
  have h : Good (time r (4 * s + 6)) m := good_atTick hv hh
  have hslot := (slot_count (r := r) s).1
  have K : Tracks m s (full r c W η v s) := locks_count hc c W η v s
  have hres : (run r c W η).result v s = (Confirmation.getConfirmation m.fg.toFrame s (EpbsRules.counts (params r) m.ac m.fg.toFrame s)).map (spot r) := result_awake c W η hv hu
  rcases hx : Confirmation.getConfirmation m.fg.toFrame s (EpbsRules.counts (params r) m.ac m.fg.toFrame s) with _ | x
  · rw [hx] at hres
    rw [after_none hres]
    exact ⟨K.skip.mono (regular_none (sp := params r) (A := { m.ac with input := i }) hx) subset_rfl le_rfl, fun X hX => by rw [hres] at hX; cases hX⟩
  rw [hx] at hres
  have hsome : (run r c W η).result v s = some (spot r x) := hres
  rw [after_some hsome]
  have g : Good (time r (4 * s + 6)) ({ m with ac := { m.ac with input := i } } : Moment r) := ⟨h.fine.quiet ⟨_, i, rfl⟩ fun _ h => h, h.honest⟩
  have hlim : limits r v (4 * s + 6) = ({ m with ac := { m.ac with input := i } } : Moment r).known.limits (record r) := by
    change (EpbsRun.at r v (4 * s + 6)).known.limits (record r) = _
    rw [at_eq (by omega)]
    rfl
  have hS := count_votes hc c W η (s := s) hh fun u a b => haw u ((time_mono (by omega)).trans a) b
  rw [hlim]
  refine (fun h => ⟨h.1, fun _ _ => h.2⟩) (g.count hc (c := c) (W := W) (η := η) hslot (S := full r c W η v s) K (L := ⟨(run r c W η).seen v s 6, ((run r c W η).look v s 2 (4 * s + 6)).resolved, 4 * s + 6⟩) hS hx (fun i _ => (run r c W η).notes v i)
    (by unfold Chain.Run.notes; rw [hsome]) (fun j hj => (saved_neg hv v hj _).1) (fun j hj => ?_) fun j w hw => saved_in hv v hw)
  refine result_eq hv c W η List.countP_le_length fun k hk h => ?_
  refine absurd ((lt_cut hv h).2 (.inl ?_)) (not_lt.2 hk)
  exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * j + 6 < 4 * s + 6)) hΔ

/-- **And the walk of a payload committee member** starts there too, right after it has counted. -/
theorem start_member (hc : Clean r) (c W η : Time) {v : V} {s : Nat} (hu : v ∈ (run r c W η).awake s) :
    let m := atTick r v (4 * s + 6)
    let Φ := m.fg.toFrame
    let t := time r (4 * s + 6)
    ∀ i, let U := AC.regular (params r) { m.ac with input := i } Φ t s
      ∃ X, IsGreatest (insert (limits r v (4 * (s + 1) + 2)).root (TodayEpbsQuick.memberLocks ep.k ep.c (committee r c W η) (limits r) (paper r c W η).ballot (run r c W η) (quick r) v (s + 1) ((run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2)))) X ∧
        node Slots.Name.root X = AC.anchor (params r) (AC.unlock (params r) U Φ t (U.headView Φ (s + 1) ⊤) (s + 1)) Φ t := by
  intro m Φ t i U
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨⟨hh, -⟩, -⟩ : v ∈ (epbsToday r c W η).up s 6 ∧ time r (4 * s + 6) ≤ r.2.horizon := hu.resolve_right fun h => absurd h.1 (by omega)
  have h : Good t m := good_atTick hv hh
  have hslot : (params r).slot t = s + 1 := (slot_count (r := r) s).1
  have hat : EpbsRun.at r v (4 * (s + 1) + 2) = m := at_eq (by omega)
  have hlim : limits r v (4 * (s + 1) + 2) = m.known.limits (record r) := congrArg (fun m : Moment r => m.known.limits (record r)) hat
  obtain ⟨⟨K, one⟩, -⟩ := count_state hc c W η hu i
  set S := (run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2) with hSdef
  have hlook : S = ⟨m.heads (s + 1), {x ∈ m.heads (s + 1) | x.2 ∈ m.has ∧ m.root ≤ x.2}, 4 * (s + 1) + 2⟩ := by
    change (⟨(EpbsRun.at r v (4 * (s + 1) + 2)).heads (s + 1), {x ∈ (EpbsRun.at r v (4 * (s + 1) + 2)).heads (s + 1) | x.2 ∈ (EpbsRun.at r v (4 * (s + 1) + 2)).has ∧ (EpbsRun.at r v (4 * (s + 1) + 2)).root ≤ x.2}, _⟩ : Look V (Spot r)) = _
    rw [hat]
  have hS := h.sameHeads hc (s := s + 1) (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 4 * s + 6 < 4 * (s + 1) + 6)) hΔ) (4 * (s + 1) + 2)
  rw [← hlook] at hS
  have hcom : heard S.all ⊆ committee r c W η (s + 1) := by
    rw [hlook]
    exact fun x ⟨X, hX⟩ => (seated_atCut hv c W η v _ m.fg).heads (s + 1) x X hX
  -- all of these locks still bind
  have hT : TodayEpbsQuick.memberLocks ep.k ep.c (committee r c W η) (limits r) (paper r c W η).ballot (run r c W η) (quick r) v (s + 1) S =
      Chain.Lock.block '' (given (limits r v (4 * (s + 1) + 2)) (committee r c W η) (s + 1) S (after r c W η v s)).all := by
    change Chain.Lock.block '' {L ∈ (given (limits r v (4 * (s + 1) + 2)) (committee r c W η) (s + 1) S (after r c W η v s)).all | s + 1 ≤ L.last} = _
    refine congrArg _ (Set.ext fun L => ⟨And.left, fun hL => ⟨hL, ?_⟩⟩)
    rcases hL with (⟨M, hM, rfl⟩ | ⟨M, hM, rfl⟩) | ⟨M, hM, rfl⟩
    · exact K.last .lt M hM
    · exact K.last .eq M hM
    · exact K.last .gt M hM
  obtain ⟨sv, lc, lk, q, hU⟩ : ∃ sv lc lk q, U = { m.ac with input := i, saved := sv, latestConfirmed := lc, locks := lk, tallies := q } :=
    AC.regular_ind (params r) (Q := fun U => ∃ sv lc lk q, U = { m.ac with input := i, saved := sv, latestConfirmed := lc, locks := lk, tallies := q }) fun sv lc lk q _ _ => ⟨sv, lc, lk, _, rfl⟩
  change Stocked Slots.Name.root m.blocks m.root U.locks (s + 1) (s + 1) _ at K
  rw [hU] at K ⊢
  obtain ⟨X, hX, -, e⟩ := Stocked.start (sp := params r) (A := { m.ac with input := i, saved := sv, latestConfirmed := lc, locks := lk, tallies := q }) (t := t) (n := s + 1) (committee := committee r c W η) (m := s + 1) (h.sees hc) (h.inFrame hc) hS hcom (committee_card hv c W η (s + 1)) (finite_below hc) (hslot.symm ▸ K)
    (one.given (Reading.tree (sound hc)) _ _ _ _)
  exact ⟨X, by rw [hT, hlim]; exact hX, e⟩

/-- info: 'Consensus.Layers.Slots.EpbsRun.start_voter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms start_voter
/-- info: 'Consensus.Layers.Slots.EpbsRun.start_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms start_member

end Consensus.Layers.Slots.EpbsRun
end
