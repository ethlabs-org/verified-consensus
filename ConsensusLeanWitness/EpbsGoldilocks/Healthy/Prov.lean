module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Sim
import ConsensusLean.Lemmas.Model.Credentials

@[expose] public section

/-! # Healthy kit: provenance of a simulated run

`relOf w es` lists what the events of `es` release from the world `w`, each with its sender and
time; `ChkDel` checks, decidably and along the simulation, that every delivery is an earlier
release or an unsigned object carrying nothing. Under `SimOk`, a member of `relOf` is a
release of the run (`mem_relOf_releases`) and every delivery has a provenance (`deliveries`), so
nodes accept every event (`accepted_of`). -/

namespace Consensus.EpbsGoldilocks.Healthy

variable {hz : Nat}

open Goldilocks Model

/-- Released objects with sender and time. -/
abbrev Rel := List (VH × Time × PH.Object)

/-- The tagged releases of event `e`. -/
def evRel (e : Ev) (out : List PH.Object) : Rel := out.map fun o => (e.node, e.time, o)

/-- What `es` releases from `w`, in order. -/
noncomputable def relOf : Wd → List Ev → Rel
  | _, [] => []
  | w, e :: es => evRel e (stepE w e).2 ++ relOf (stepE w e).1 es

/-- An unsigned object that carries nothing and is not an item. -/
def Leaf (o : PH.Object) : Prop := o.auth = .none ∧ o.carried = [] ∧ o.item? = none

noncomputable instance (o : PH.Object) : Decidable (Leaf o) := by unfold Leaf; infer_instance

/-- A delivery is of a released object or of a leaf. -/
def DelOk (R : Rel) : Ev → Prop
  | .deliver _ o _ => Leaf o ∨ o ∈ R.map fun x => x.2.2
  | _ => True

noncomputable instance (R : Rel) (e : Ev) : Decidable (DelOk R e) := by
  cases e <;> unfold DelOk <;> infer_instance

/-- Every delivery of `es` from `w` has a provenance in `R` or earlier in `es`. -/
def ChkDel : Wd → Rel → List Ev → Prop
  | _, _, [] => True
  | w, R, e :: es => DelOk R e ∧ ChkDel (stepE w e).1 (R ++ evRel e (stepE w e).2) es

noncomputable instance decChkDel : ∀ (w : Wd) (R : Rel) (es : List Ev), Decidable (ChkDel w R es)
  | _, _, [] => isTrue trivial
  | w, R, e :: es => by
    unfold ChkDel
    haveI := decChkDel (stepE w e).1 (R ++ evRel e (stepE w e).2) es
    infer_instance

theorem simW_cons (w : Wd) (e : Ev) (l : List Ev) : simW w (e :: l) = simW (stepE w e).1 l := rfl

theorem mem_relOf : ∀ (l : List Ev) (w : Wd) (x : VH × Time × PH.Object),
    x ∈ relOf w l ↔ ∃ k e, l[k]? = some e ∧ x ∈ evRel e (stepE (simW w (l.take k)) e).2
  | [], w, x => by simp [relOf]
  | e :: l, w, x => by
    rw [relOf, List.mem_append, mem_relOf l]
    constructor
    · rintro (h | ⟨k, e', hk, hx⟩)
      · exact ⟨0, e, rfl, h⟩
      · exact ⟨k + 1, e', hk, hx⟩
    · rintro ⟨k, e', hk, hx⟩
      cases k with
      | zero => cases hk; exact Or.inl hx
      | succ k => exact Or.inr ⟨k, e', hk, hx⟩

theorem chkDel_at : ∀ (l : List Ev) (w : Wd) (R : Rel), ChkDel w R l →
    ∀ k e, l[k]? = some e → DelOk (R ++ relOf w (l.take k)) e
  | [], _, _, _, k, e, hk => by simp at hk
  | e' :: l, w, R, h, 0, e, hk => by
    cases hk; simpa [relOf] using h.1
  | e' :: l, w, R, h, k + 1, e, hk => by
    have := chkDel_at l _ _ h.2 k e hk
    simpa [relOf, List.append_assoc] using this

theorem take_take_of_le {α : Type} (l : List α) {j k : Nat} (h : j ≤ k) :
    (l.take k).take j = l.take j := by
  rw [List.take_take, Nat.min_eq_left h]

variable {es : List Ev}

/-- A tagged release of the simulation is a release of the run. -/
theorem mem_relOf_releases (h : SimOk w0 es) (ha : Accepted es) {k : Nat}
    {x : VH × Time × PH.Object}
    (hx : x ∈ relOf w0 (es.take k)) :
    ∃ j < k, (runH es hz).SendsAt x.1 j x.2.1 ∧ x.2.2 ∈ (runH es hz).releasesAt j := by
  obtain ⟨j, e, hj, hm⟩ := (mem_relOf _ w0 x).1 hx
  have hjk : j < k := by
    have := (List.getElem?_eq_some_iff.1 hj).1
    simp only [List.length_take] at this; omega
  have hje : es[j]? = some e := by
    rw [← hj, List.getElem?_take]; simp [hjk]
  rw [take_take_of_le _ hjk.le] at hm
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hm
  have hev : (runH es hz).events[j]? = some e := by rw [ha.events]; exact hje
  refine ⟨j, hjk, ?_, ?_⟩
  · cases e with
    | tick v t => exact Or.inl hev
    | deliver v p t => exact Or.inr ⟨p, hev⟩
    | restart v t => exact absurd (simOk_at es w0 j _ h hje) id
  · rw [releasesAt_sim h ha hje]; exact ho

theorem contains_leaf {o d : PH.Object} (h : o.carried = []) (hc : Obj.Contains o d) : d = o := by
  rcases hc.cases with rfl | ⟨x, hx, -⟩
  · rfl
  · rw [h] at hx; cases hx

/-- **Nodes accept every event of `es`**: a leaf has no signature, and what the run up to an event
releases is signed by selected keys. -/
theorem accepted_of (h : SimOk w0 es) (hc : ChkDel w0 [] es) : Accepted es := by
  have key : ∀ (i : Nat) (e : Ev), es[i]? = some e → baseH.accepts e = true := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro e he
      cases e with
      | tick v t => exact baseH.accepts_tick v t
      | restart v t => exact baseH.accepts_restart v t
      | deliver w o t =>
        refine baseH.accepts_deliver_iff.mpr ?_
        have hd := chkDel_at es w0 [] hc i _ he
        simp only [DelOk, List.nil_append] at hd
        rcases hd with hl | hm
        · refine baseH.authorized_iff.mpr fun d hd k r hk => ?_
          rw [contains_leaf hl.2.1 hd, hl.1] at hk
          cases hk
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
          have ha : Accepted (es.take i) := fun e' he' => by
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he'
            have hji : j < i := by
              have := (List.getElem?_eq_some_iff.1 hj).1
              simp only [List.length_take] at this; omega
            exact ih j hji e' (by rwa [List.getElem?_take_of_lt hji] at hj)
          obtain ⟨j, -, -, hr⟩ := mem_relOf_releases (hz := 18) (k := i) (x := x)
            (simOk_take es w0 i h) ha (by rwa [take_take_of_le _ le_rfl])
          exact baseH.authorized_iff.mpr ((runH (es.take i)).authorized_iff.mp
            ((runH (es.take i)).releasesAt_authorized j _ hr))
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
  exact key i e hi

/-- Every delivery of the run is an earlier release or an unsigned leaf. -/
theorem deliveries (h : SimOk w0 es) (hc : ChkDel w0 [] es) {i : Nat} {w : VH} {o : PH.Object}
    {t : Time} (hd : (runH es hz).events[i]? = some (.deliver w o t)) :
    Leaf o ∨ ∃ j < i, o ∈ (runH es hz).releasesAt j := by
  have ha := accepted_of h hc
  rw [ha.events] at hd
  have := chkDel_at es w0 [] hc i _ hd
  simp only [DelOk, List.nil_append] at this
  rcases this with hl | hm
  · exact Or.inl hl
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    obtain ⟨j, hj, -, hr⟩ := mem_relOf_releases h ha hx
    exact Or.inr ⟨j, hj, hr⟩

end Consensus.EpbsGoldilocks.Healthy

end
