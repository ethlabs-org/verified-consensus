module
public import ConsensusLeanLayers.Slots.EpbsVoteCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The locks of an ePBS node across one call

`Prog.call`: a call of slot `s + 1` before the count of slot `s` carries the node on with the writes
that `quick` lists for this call (`atCall`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} [Nonempty V]

/-! ## The committee -/

/-- The votes of a node are of members of the committee. -/
theorem seated_atCut (hv : (epbsSystem ep V).Valid r) (c W η : Time) (v : V) (i : Nat) (fg) : Seated c W η (r := r) ⟨(Reads.atCut r v i).node.ac, fg⟩ :=
  fun y u hy => mem_committee c W η (held_seat hv (z := v) (i := i) (m := .head y) (.inl ⟨y, u, rfl, hy⟩) rfl)

theorem Seated.sub {c W η : Time} {m m' : Moment r} (h : Seated c W η m') (hs : m.ac.heads ⊆ m'.ac.heads) : Seated c W η m := fun y u hy => h y u (hs hy)

/-- So are the votes that a voter uses. -/
theorem view_seated (hc : Faithful r) (c W η : Time) [Ordered r] (v : V) (s : Nat) (b : Chain.Ballot V (Spot r)) : heard ((run r c W η).view b v s).all ⊆ committee r c W η s := by
  have hv := hc.exec
  have look : ∀ d x X, (x, X) ∈ (run r c W η).seen v s d → x ∈ committee r c W η s := by
    intro d
    refine Seated.heads (m := EpbsRun.at r v (4 * s + d)) ?_ s
    rcases at_cases (r := r) v (4 * s + d) with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨k, j, e, ℓ, E⟩ := early_of hv h
      rw [E.is]
      exact (seated_atCut hv c W η v (k + 1) (Reads.atCut r v (k + 1)).node.fg).sub (call_kept hv E.entry E.call E.move).2.1.1
    · rw [h]; exact seated_atCut hv c W η v _ _
  rintro x ⟨X, hX | ⟨⟨Q, y, Y⟩, ⟨-, -, h⟩, e⟩⟩
  · exact look 3 x X hX
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact h.elim (look 5 _ _) fun ⟨X, _, hX, _⟩ => look 5 _ X hX

/-! ## The checks of a call -/

variable (r) in
/-- The moments at which a node checks in one call. -/
@[expose] noncomputable def atCall (v : V) (k j : Nat) : List (Moment r) :=
  match (eventLog r v k)[j]? with
  | some e => match e.cut with
    | .ac ℓ => (match ℓ.call with
        | .message _ | .block _ => [{ before r v k j with ac := taking e.acPre (evtTime r k) ℓ.call }]
        | _ => []) ++ casting (before r v k j) (evtTime r k) ℓ.emits
    | .fg _ => []
  | none => []

theorem checks_eq (v : V) (k : Nat) : checks r v k = (List.range (eventLog r v k).length).flatMap (atCall r v k) := by
  unfold checks atCall
  refine congrArg (fun f => List.flatMap f _) (funext fun j => ?_)
  rcases (eventLog r v k)[j]? with _ | e
  · rfl
  dsimp only
  cases e.cut with
  | fg => rfl
  | ac ℓ =>
    refine congrArg₂ (· ++ ·) (by cases ℓ.call <;> rfl) ?_
    unfold casting
    exact congrArg (fun f => List.filterMap f _) (funext fun x => by cases x.msg <;> rfl)

variable [Ordered r]

/-- **A call** of slot `s + 1` before the count of slot `s` carries the node on. -/
theorem Prog.call (hc : Faithful r) {c W η : Time} {v : V} {s k j : Nat} {ms : List (Time × Moment r)} {w₁ w₂ : List (Write V (Spot r))} {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) (hr : ℓ.call ≠ .restart)
    (hs : (params r).slot (evtTime r k) = s + 1) (hlt : evtTime r k < time r (4 * s + 6)) (P : Prog r c W η v s ms w₁ w₂ { before r v k j with ac := e.acPre }) :
    Prog r c W η v s (ms ++ (atCall r v k j).map (evtTime r k, ·)) (w₁ ++ (atCall r v k j).filterMap (gives r (s + 1) 1 (evtTime r k))) (w₂ ++ (atCall r v k j).filterMap (gives r (s + 1) 2 (evtTime r k))) { before r v k j with ac := e.acPost } := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hk, hnr, -⟩ := call_node hv he hl hr
  obtain ⟨-, -, -, -, h0, hh⟩ := call_event hv he
  obtain ⟨g, hfr, hpost, hem⟩ := good_call hc he hl hh
  set t := evtTime r k with ht
  set A : State (Fintype.card V) := taking (sp := params r) e.acPre t ℓ.call with hA
  set m : Moment r := { before r v k j with ac := A } with hm
  have hΦ : eraseFrame ℓ.frame = m.fg.toFrame := hfr ▸ g.fine.frame
  have hlt' : t < time r (4 * (s + 1) + 6) := hlt.trans_le (time_mono (by omega))
  obtain ⟨b1, -, b3⟩ := taking_same (sp := params r) e.acPre t ℓ.call
  have P1 : Prog r c W η v s ms w₁ w₂ m := P.mono b3 b1 subset_rfl le_rfl
  have hto := (event_steps hv v hnr).call_to h0 (fine_atCut hv v k h0 fun _ hi _ => evtTime_mono hv hi.le hk) he hl
  have seat := seated_atCut hv c W η v (k + 1) (Reads.atCut r v (k + 1)).node.fg
  have hE : ∀ x ∈ casting m t ℓ.emits, Seated c W η x := by
    intro x hx
    obtain ⟨y, hy, h⟩ := List.mem_filterMap.1 hx
    split at h
    · rename_i z hz
      cases h
      refine seat.sub ?_
      rw [hz]
      exact (hto.2.2.2 y hy z hz).2
    · cases h
  have hat : ∀ d, (casting (before r v k j) t ℓ.emits).filterMap (gives r (s + 1) d t) = (casting m t ℓ.emits).filterMap (gives r (s + 1) d t) := fun _ => rfl
  have hacall : atCall r v k j = (match ℓ.call with | .message _ | .block _ => [m] | _ => []) ++ casting m t ℓ.emits := by
    unfold atCall
    rw [he]
    dsimp only
    rw [hl]
    rfl
  -- a try to vote from the same pools
  have tried : ∀ {A' : State (Fintype.card V)} {ms' : List (Time × Moment r)} {w₁' w₂' : List (Write V (Spot r))}, Good t ({ m with ac := A' } : Moment r) → A'.voted = A.voted → AC.views (params r) A' m.fg.toFrame t false = AC.views (params r) A m.fg.toFrame t false ∧ ({ m with ac := A' } : Moment r).known.limits (record r) = m.known.limits (record r) →
      Prog r c W η v s ms' w₁' w₂' { m with ac := A' } → (e.acPost = (AC.tryHead (params r) A' m.fg.toFrame t (r.2.ownKey v)).1 ∧ ℓ.emits = (AC.tryHead (params r) A' m.fg.toFrame t (r.2.ownKey v)).2) →
        Prog r c W η v s (ms' ++ (casting m t ℓ.emits).map (t, ·)) (w₁' ++ (casting m t ℓ.emits).filterMap (gives r (s + 1) 1 t)) (w₂' ++ (casting m t ℓ.emits).filterMap (gives r (s + 1) 2 t)) { m with ac := e.acPost } := by
    rintro A' ms' w₁' w₂' g' hv' ⟨hview, hlim⟩ P' ⟨e1, e2⟩
    have key := P'.try hc g' hs hlt' (k := r.2.ownKey v) (by rw [e2] at hE; exact hE) (view_seated hc c W η v s _) fun h1 h2 => by
      have h3 := vote_call hc c W η he hl hr (fun h => h1 (hv'.trans (b1.trans h))) (by rw [e1]; exact h2)
      refine ⟨h3.1, h3.2.1.trans hlim.symm, ?_⟩
      change EpbsRules.SameVotes _ _ _ _ (AC.views (params r) A' m.fg.toFrame t false) _
      rw [hview]
      exact h3.2.2.1
    rw [e1, e2]
    exact key
  have still : e.acPost.locks = A.locks → e.acPost.voted = A.voted → ℓ.emits = [] → (match ℓ.call with | .message _ | .block _ => [m] | _ => []) = ([] : List (Moment r)) → Prog r c W η v s (ms ++ (atCall r v k j).map (t, ·)) (w₁ ++ (atCall r v k j).filterMap (gives r (s + 1) 1 t)) (w₂ ++ (atCall r v k j).filterMap (gives r (s + 1) 2 t)) { m with ac := e.acPost } := by
    intro h1 h2 h3 h4
    rw [hacall, h3, h4]
    change Prog r c W η v s (ms ++ []) (w₁ ++ []) (w₂ ++ []) _
    rw [List.append_nil, List.append_nil, List.append_nil]
    exact P1.mono h1 h2 subset_rfl le_rfl
  -- a check, and then a try to vote
  have checked : (match ℓ.call with | .message _ | .block _ => [m] | _ => []) = [m] → (e.acPost = (AC.tryHead (params r) (AC.optimistic (params r) A m.fg.toFrame t) m.fg.toFrame t (r.2.ownKey v)).1 ∧ ℓ.emits = (AC.tryHead (params r) (AC.optimistic (params r) A m.fg.toFrame t) m.fg.toFrame t (r.2.ownKey v)).2) →
      Prog r c W η v s (ms ++ (atCall r v k j).map (t, ·)) (w₁ ++ (atCall r v k j).filterMap (gives r (s + 1) 1 t)) (w₂ ++ (atCall r v k j).filterMap (gives r (s + 1) 2 t)) { m with ac := e.acPost } := by
    intro h1 h2
    have P2 := P1.optimistic hc g (seat.sub hto.1) hs hlt'
    have key := tried (g.votes (k := r.2.ownKey v) (.optimistic _)) (AC.optimistic_voted ..) (by
      obtain ⟨lk, lc, qs, e, -⟩ := AC.optimistic_eq (params r) A m.fg.toFrame t
      rw [e]; exact ⟨rfl, rfl⟩) P2 h2
    rw [hacall, h1]
    have e : ∀ d, ([m] ++ casting m t ℓ.emits).filterMap (gives r (s + 1) d t) = (gives r (s + 1) d t m).toList ++ (casting m t ℓ.emits).filterMap (gives r (s + 1) d t) := fun d => by
      rw [List.filterMap_append]
      refine congrArg (· ++ _) ?_
      cases h : gives r (s + 1) d t m <;> simp [h]
    rw [e, e, ← List.append_assoc, ← List.append_assoc, List.map_append, ← List.append_assoc]
    exact key
  change Prog r c W η v s _ _ _ { m with ac := e.acPost }
  rcases hcl : ℓ.call with _ | _ | _ | x | B | _
  · have e1 : e.acPost = (AC.tick (params r) A m.fg.toFrame t (r.2.ownKey v)).1 := by rw [hpost, hA, hcl, ← hΦ]; rfl
    have e2 : ℓ.emits = (AC.tick (params r) A m.fg.toFrame t (r.2.ownKey v)).2 := by rw [hem, hA, hcl, ← hΦ]; rfl
    have hno : t ≠ (params r).ts ((params r).slot t) + 2 * (params r).Δ := by
      rw [hs]
      refine hlt.trans_eq ?_ |>.ne
      change ((4 * s + 6 : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC
      push_cast; ring
    have empty : (match ℓ.call with | .message _ | .block _ => [m] | _ => []) = ([] : List (Moment r)) := by rw [hcl]
    by_cases hj : AC.joined (params r) A t ∧ t = (params r).ts ((params r).slot t) + (params r).Δ
    · have hT : AC.tick (params r) A m.fg.toFrame t (r.2.ownKey v) = AC.tryHead (params r) A m.fg.toFrame t (r.2.ownKey v) := by
        unfold AC.tick
        dsimp only
        rw [ite_eq_right (not_not.2 hj.1), ite_eq_left hj.2]
      rw [hT] at e1 e2
      have key := tried g rfl ⟨rfl, rfl⟩ P1 ⟨e1, e2⟩
      rw [hacall, empty, List.nil_append]
      exact key
    · have hT : AC.tick (params r) A m.fg.toFrame t (r.2.ownKey v) = (A, []) := by
        unfold AC.tick
        dsimp only
        by_cases h1 : AC.joined (params r) A t
        · rw [ite_eq_right (not_not.2 h1), ite_eq_right fun h => hj ⟨h1, h⟩, ite_eq_right hno]
          rfl
        · rw [ite_eq_left h1]
          rfl
      rw [hT] at e1 e2
      exact still (by rw [e1]) (by rw [e1]) e2 empty
  · obtain ⟨qs, hq, -⟩ := AC.proposal_eq (params r) (A := A) (Φ := m.fg.toFrame) (t := t)
    have e1 : e.acPost = (AC.proposal (params r) A m.fg.toFrame t).1 := by rw [hpost, hA, hcl, ← hΦ]; rfl
    rw [hq] at e1
    exact still (by rw [e1]) (by rw [e1]) (by rw [hem, hcl]; rfl) (by rw [hcl])
  · have e1 : e.acPost = A := by rw [hpost, hA, hcl]; rfl
    exact still (by rw [e1]) (by rw [e1]) (by rw [hem, hcl]; rfl) (by rw [hcl])
  · refine checked (by rw [hcl]) ?_
    rw [hpost, hem, hA, hcl, ← hΦ]
    exact ⟨rfl, rfl⟩
  · refine checked (by rw [hcl]) ?_
    rw [hpost, hem, hA, hcl, ← hΦ]
    exact ⟨rfl, rfl⟩
  · exact absurd hcl hr

end Consensus.Layers.Slots.EpbsRun
end
