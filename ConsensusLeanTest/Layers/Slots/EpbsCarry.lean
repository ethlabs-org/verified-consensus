module
public import ConsensusLeanTest.Layers.Slots.EpbsTimed
public import ConsensusLeanTest.Layers.Slots.EpbsLockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # What an ePBS node keeps from event to event

Between two counts a node changes its record and its last vote in two ways only: by a check and by a
vote. `Carries.cuts` says that what these two keep, a node keeps from one cut to a later one, with
the checks on the way in their order. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

/-- The record of a node, and the last slot in which it voted. -/
@[expose] def keptOf {n : Nat} (A : State n) : Node × Int := (A.latestConfirmed, A.voted)

section
variable {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

theorem receive_kept (A : State sp.n) (t : Time) (m : Message sp.n) : keptOf (AC.receive sp A t m) = keptOf A := by
  obtain ⟨hs, ps, os, es, pl, e, -⟩ := AC.receive_eq sp A t m
  rw [e]; rfl

theorem taking_kept (A : State sp.n) (t : Time) (c : (epbsAC sp).Call) : keptOf (taking A t c) = keptOf A := by
  cases c with
  | message m => exact (receive_kept (eraseState A) t m).trans rfl
  | block B => unfold taking; dsimp only; split <;> rfl
  | _ => rfl

/-- A tick at which the node may not vote casts no vote. -/
theorem quiet_tick {k : Fin sp.n} (h1 : ¬ (AC.joined sp A t ∧ t = sp.ts (sp.slot t) + sp.Δ)) : ∀ x ∈ (AC.tick sp A Φ t k).2, ∀ y, x.msg ≠ .head y := by
  by_cases hj : AC.joined sp A t
  · refine AC.tick_ind sp (Q := fun R => ∀ x ∈ R.2, ∀ y, x.msg ≠ .head y) (fun x hx => absurd hx List.not_mem_nil) (fun h => absurd ⟨hj, h⟩ h1) (fun _ _ _ x hx => absurd hx List.not_mem_nil) fun _ _ _ _ _ _ _ _ _ _ _ x hx y => ?_
    rw [List.mem_singleton.1 hx]
    nofun
  · have e : AC.tick sp A Φ t k = (A, []) := by
      unfold AC.tick
      dsimp only
      rw [ite_eq_left hj]
    rw [e]
    exact fun x hx => absurd hx List.not_mem_nil

/-- And if it does not count a slot either, it keeps its record. -/
theorem tick_kept (k : Fin sp.n) (h1 : ¬ (AC.joined sp A t ∧ t = sp.ts (sp.slot t) + sp.Δ)) (h2 : t = sp.ts (sp.slot t) + 2 * sp.Δ → sp.slot t = 0) : keptOf (AC.tick sp A Φ t k).1 = keptOf A := by
  classical
  unfold AC.tick
  dsimp only
  by_cases hj : AC.joined sp A t
  swap
  · rw [ite_eq_left hj]
  rw [ite_eq_right (not_not.2 hj), ite_eq_right fun h => h1 ⟨hj, h⟩]
  by_cases h3 : t = sp.ts (sp.slot t) + 2 * sp.Δ
  swap
  · rw [ite_eq_right h3]
  rw [ite_eq_left h3, ite_eq_left (h2 h3)]
  split
  · exact (receive_kept _ _ _).trans rfl
  · rfl
end

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V] [Ordered r]

/-- **What a node keeps** between the cuts `i` and `i'`, if it counts no slot there. `I ms m` speaks of the checks `ms` so far, each with its event. -/
structure Carries (v : V) (i i' : Nat) (I : List (Nat × Moment r) → Moment r → Prop) : Prop where
  quiet : ∀ k s, i ≤ k → k < i' → r.2.events[k]? ≠ some (Model.Event.tick v (time r (4 * s + 6)))
  same : ∀ ms m m', keptOf m'.ac = keptOf m.ac → m.fg.tree ⊆ m'.fg.tree → I ms m → I ms m'
  check : ∀ ms k j e ℓ m, i ≤ k → k < i' → CheckAt v k j e ℓ m → m ∈ checks r v k → I ms m → I (ms ++ [(k, m)]) { m with ac := AC.optimistic (params r) m.ac m.fg.toFrame (evtTime r k) }
  vote : ∀ ms k j e ℓ m U, i ≤ k → k < i' → CheckAt v k j e ℓ m → AC.joined (params r) m.ac (evtTime r k) → m.ac.voted ≠ (params r).slot (evtTime r k) → evtTime r k ≤ (params r).ts ((params r).slot (evtTime r k)) + (params r).Δ →
    Settled (params r) m.ac m.fg.toFrame (evtTime r k) U → I ms m → I ms { m with ac := U }

variable {v : V} {i i' : Nat} {I : List (Nat × Moment r) → Moment r → Prop}

omit [Ordered r] in
/-- A try to vote keeps it. -/
private theorem Carries.try (H : Carries v i i' I) {k j : Nat} (h1 : i ≤ k) (h2 : k < i') {e ℓ} {m : Moment r} (C : CheckAt v k j e ℓ m) {ms : List (Nat × Moment r)} (P : I ms m) {R} (hR : R = AC.tryHead (params r) m.ac m.fg.toFrame (evtTime r k) (r.2.ownKey v))
    (inn : ∀ m' ∈ casting m (evtTime r k) R.2, m' ∈ checks r v k) : I (ms ++ (casting m (evtTime r k) R.2).map (k, ·)) { m with ac := R.1 } := by
  rcases tries (sp := params r) (A := m.ac) (Φ := m.fg.toFrame) (t := evtTime r k) (r.2.ownKey v) with h3 | ⟨⟨hj, hne, hlate⟩, U, hU, h3⟩
  · obtain rfl := hR.trans h3
    change I (ms ++ []) m
    rwa [List.append_nil]
  have PU := H.vote ms k j e ℓ _ U h1 h2 C hj hne hlate hU P
  rcases h3 with ⟨-, h3⟩ | ⟨-, x, d, h3⟩ <;> obtain rfl := hR.trans h3
  · change I (ms ++ []) _
    rwa [List.append_nil]
  · have hown : OwnVotes (params r) (r.2.ownKey v) (evtTime r k) m.ac (AC.receive (params r) U (evtTime r k) (.head ⟨r.2.ownKey v, (params r).slot (evtTime r k), x⟩)) := by
      refine (OwnVotes.same (A' := U) ?_).trans (.own (.inl ⟨⟨r.2.ownKey v, (params r).slot (evtTime r k), x⟩, rfl, rfl, rfl⟩))
      obtain ⟨q, eU⟩ := hU
      rw [eU]; rfl
    exact H.check ms k j e ℓ _ h1 h2 ⟨C.entry, C.call, C.move, C.store, C.votes.trans hown, C.good.votes hown⟩ (inn _ (List.mem_singleton.2 rfl)) (H.same ms { m with ac := U } _ (receive_kept U _ _) subset_rfl PU)

omit [Ordered r] in
/-- One call keeps it. -/
private theorem Carries.call (hc : Clean r) (H : Carries v i i' I) {k j : Nat} (h1 : i ≤ k) (h2 : k < i') {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) {ms : List (Nat × Moment r)}
    (P : I ms { before r v k j with ac := e.acPre }) : I (ms ++ (atCall r v k j).map (k, ·)) { before r v k j with ac := e.acPost } := by
  have hv := hc.exec
  obtain ⟨ev, hev, hy, hte, h0, hh⟩ := call_event hv he
  obtain ⟨g, hfr, hpost, hem⟩ := good_call hc he hl hh
  set t := evtTime r k with ht
  set A : State (Fintype.card V) := taking (sp := params r) e.acPre t ℓ.call with hA
  set m : Moment r := { before r v k j with ac := A } with hm
  have hΦ : eraseFrame ℓ.frame = m.fg.toFrame := hfr ▸ g.fine.frame
  have P1 : I ms m := H.same ms { before r v k j with ac := e.acPre } m (taking_kept (sp := params r) e.acPre t ℓ.call) subset_rfl P
  have still : keptOf e.acPost = keptOf A → atCall r v k j = [] → I (ms ++ (atCall r v k j).map (k, ·)) { before r v k j with ac := e.acPost } := fun h h' => by
    rw [h', List.map_nil, List.append_nil]
    exact H.same ms m _ h subset_rfl P1
  have hacall : atCall r v k j = (match ℓ.call with | .message _ | .block _ => [m] | _ => []) ++ casting m t ℓ.emits := by
    unfold atCall
    rw [he]
    dsimp only
    rw [hl]
    rfl
  by_cases hr : ℓ.call = .restart
  · refine still ?_ ?_
    · rw [hpost, hA, hr]; rfl
    · rw [hacall, hem, hr]; rfl
  have C : CheckAt v k j e ℓ m := ⟨he, hl, hr, rfl, .refl, g⟩
  have inn : ∀ {m'}, m' ∈ atCall r v k j → m' ∈ checks r v k := fun hm' => by
    rw [checks_eq]
    exact List.mem_flatMap.2 ⟨j, List.mem_range.2 (List.getElem?_eq_some_iff.1 he).1, hm'⟩
  -- a try to vote
  have tried : ∀ {A' : State (Fintype.card V)} {ms'}, CheckAt v k j e ℓ ({ m with ac := A' } : Moment r) → I ms' { m with ac := A' } → (e.acPost = (AC.tryHead (params r) A' m.fg.toFrame t (r.2.ownKey v)).1 ∧ ℓ.emits = (AC.tryHead (params r) A' m.fg.toFrame t (r.2.ownKey v)).2) →
      I (ms' ++ (casting m t ℓ.emits).map (k, ·)) { m with ac := e.acPost } := by
    rintro A' ms' C' P' ⟨e1, e2⟩
    rw [e1]
    have key := H.try h1 h2 C' P' rfl fun z hz => inn (by rw [hacall, e2]; exact List.mem_append_right _ hz)
    rw [e2]
    exact key
  -- a check, and then a try to vote
  have checked : (match ℓ.call with | .message _ | .block _ => [m] | _ => []) = [m] → (e.acPost = (AC.tryHead (params r) (AC.optimistic (params r) A m.fg.toFrame t) m.fg.toFrame t (r.2.ownKey v)).1 ∧ ℓ.emits = (AC.tryHead (params r) (AC.optimistic (params r) A m.fg.toFrame t) m.fg.toFrame t (r.2.ownKey v)).2) →
      I (ms ++ (atCall r v k j).map (k, ·)) { before r v k j with ac := e.acPost } := by
    intro h3 h4
    have P2 := H.check ms k j e ℓ m h1 h2 C (inn (by rw [hacall, h3]; exact List.mem_append_left _ (List.mem_singleton.2 rfl))) P1
    have hown : OwnVotes (params r) (r.2.ownKey v) t A (AC.optimistic (params r) A m.fg.toFrame t) := .optimistic _
    have key := tried (show CheckAt v k j e ℓ ({ m with ac := AC.optimistic (params r) A m.fg.toFrame t } : Moment r) from ⟨he, hl, hr, rfl, hown, g.votes hown⟩) P2 h4
    rw [hacall, h3, List.map_append, ← List.append_assoc]
    exact key
  rcases hcl : ℓ.call with _ | _ | _ | x | B | _
  · have e1 : e.acPost = (AC.tick (params r) A m.fg.toFrame t (r.2.ownKey v)).1 := by rw [hpost, hA, hcl, ← hΦ]; rfl
    have e2 : ℓ.emits = (AC.tick (params r) A m.fg.toFrame t (r.2.ownKey v)).2 := by rw [hem, hA, hcl, ← hΦ]; rfl
    have empty : (match ℓ.call with | .message _ | .block _ => [m] | _ => []) = ([] : List (Moment r)) := by rw [hcl]
    by_cases hj : AC.joined (params r) A t ∧ t = (params r).ts ((params r).slot t) + (params r).Δ
    · have hT : AC.tick (params r) A m.fg.toFrame t (r.2.ownKey v) = AC.tryHead (params r) A m.fg.toFrame t (r.2.ownKey v) := by
        unfold AC.tick
        dsimp only
        rw [ite_eq_right (not_not.2 hj.1), ite_eq_left hj.2]
      rw [hT] at e1 e2
      rw [hacall, empty, List.nil_append]
      exact tried C P1 ⟨e1, e2⟩
    have hcast : casting m t ℓ.emits = [] := by
      refine List.filterMap_eq_nil_iff.2 fun x hx => ?_
      rw [e2] at hx
      have hq := quiet_tick hj x hx
      split
      · next y hy => exact absurd hy (hq y)
      · rfl
    suffices h3 : t = (params r).ts ((params r).slot t) + 2 * (params r).Δ → (params r).slot t = 0 from still (by rw [e1]; exact tick_kept _ hj h3) (by rw [hacall, empty, hcast]; rfl)
    intro h3
    -- else it would count
    by_contra h4
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h4
    have p := event_path hv v hev hy
    refine H.quiet k s h1 h2 ?_
    have e6 : t = time r (4 * s + 6) := by
      rw [h3, hs]
      change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC = ((4 * s + 6 : Nat) : Int) * r.1.ΔAC
      push_cast; ring
    cases ev with
    | tick w u =>
      obtain rfl : w = v := hy
      rw [hev, ← e6, ← hte]
      rfl
    | deliver w o u => exact ((p.calls he hl).elim (fun h' => (h'.2 hcl).elim) fun ⟨B, h'⟩ => by rw [hcl] at h'; cases h')
    | restart w u =>
      obtain ⟨e0, -⟩ := p
      rw [e0] at he
      rcases j with _ | j
      · obtain rfl := Option.some.inj he; cases hl; exact (hr rfl).elim
      · simp at he
  · obtain ⟨qs, hq, -⟩ := AC.proposal_eq (params r) (A := A) (Φ := m.fg.toFrame) (t := t)
    have e1 : e.acPost = (AC.proposal (params r) A m.fg.toFrame t).1 := by rw [hpost, hA, hcl, ← hΦ]; rfl
    rw [hq] at e1
    exact still (by rw [e1]; rfl) (by rw [hacall, hem, hcl]; rfl)
  · exact still (by rw [hpost, hA, hcl]; rfl) (by rw [hacall, hem, hcl]; rfl)
  · refine checked (by rw [hcl]) ?_
    rw [hpost, hem, hA, hcl, ← hΦ]
    exact ⟨rfl, rfl⟩
  · refine checked (by rw [hcl]) ?_
    rw [hpost, hem, hA, hcl, ← hΦ]
    exact ⟨rfl, rfl⟩
  · exact absurd hcl hr

/-- One event keeps it. -/
private theorem Carries.event (hc : Clean r) (H : Carries v i i' I) {k : Nat} (h1 : i ≤ k) (h2 : k < i') {ms : List (Nat × Moment r)} (P : I ms (cutAt r v k)) : I (ms ++ (checks r v k).map (k, ·)) (cutAt r v (k + 1)) := by
  have hv := hc.exec
  by_cases hy : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = v
  swap
  · have e := event_other (r := r) (y := v) (i := k) fun ev he h => hy ⟨ev, he, h⟩
    have e1 : checks r v k = [] := by rw [checks_eq, e.1]; rfl
    have e2 : cutAt r v (k + 1) = cutAt r v k := by unfold cutAt; rw [e.2]
    rw [e1, e2, List.map_nil, List.append_nil]
    exact P
  obtain ⟨ev, hev, hy⟩ := hy
  have hk := (List.getElem?_eq_some_iff.1 hev).1
  have hh : r.2.point.HonestAt v (evtTime r k) := by rw [evtTime_of_getElem hev, ← hy]; exact (show r.2.ExecutionValid from hv).honest_only ev (List.mem_of_getElem? hev)
  have key := (event_keeps hv (f := keptOf (n := Fintype.card V)) ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ v k).through (fun j z => ∃ A : State (Fintype.card V), keptOf A = z ∧ I (ms ++ ((List.range j).flatMap (atCall r v k)).map (k, ·)) { before r v k j with ac := A })
    ⟨(Reads.atCut r v k).node.ac, rfl, by simp only [List.range_zero, List.flatMap_nil, List.map_nil, List.append_nil]; exact P⟩ fun j e he hfg ⟨A, hA, P⟩ => ⟨e.acPost, rfl, ?_⟩
  · obtain ⟨⟨A, hA, P'⟩, -⟩ := key
    rw [checks_eq]
    exact H.same _ { before r v k (eventLog r v k).length with ac := A } _ hA.symm (before_end hc hk hh (eventLog r v k).length).1 P'
  · have e4 : ((List.range (j + 1)).flatMap (atCall r v k)).map (k, ·) = ((List.range j).flatMap (atCall r v k)).map (k, ·) ++ (atCall r v k j).map (k, ·) := by
      rw [List.range_succ, List.flatMap_append, List.map_append]
      simp
    rw [e4, ← List.append_assoc]
    have P' : I _ { before r v k j with ac := e.acPre } := H.same _ { before r v k j with ac := A } _ hA.symm subset_rfl P
    refine H.same _ { before r v k j with ac := e.acPost } _ rfl (before_later hc hk hh (Nat.le_succ j)).1 ?_
    rcases hcut : e.cut with a | ℓ
    · have e5 : atCall r v k j = [] := by unfold atCall; rw [he]; dsimp only; rw [hcut]
      rw [e5, List.map_nil, List.append_nil]
      exact H.same _ { before r v k j with ac := e.acPre } _ (hfg fun a h => by rw [hcut] at h; cases h) subset_rfl P'
    · exact H.call hc h1 h2 he hcut P'

variable (r) in
/-- The checks from cut `i` on, `n` events long. -/
@[expose] noncomputable def checksFrom (v : V) (i n : Nat) : List (Nat × Moment r) := (List.range n).flatMap fun l => (checks r v (i + l)).map (i + l, ·)

/-- **From cut to cut.** -/
theorem Carries.cuts (hc : Clean r) (H : Carries v i i' I) (P : I [] (cutAt r v i)) {n : Nat} (hn : i + n ≤ i') : I (checksFrom r v i n) (cutAt r v (i + n)) := by
  induction n with
  | zero => exact P
  | succ n ih =>
    have := H.event hc (Nat.le_add_right i n) (by omega) (ih (by omega))
    unfold checksFrom at this ⊢
    rw [List.range_succ, List.flatMap_append, show i + (n + 1) = i + n + 1 from rfl]
    simpa using this

end Consensus.Layers.Slots.EpbsRun
end
