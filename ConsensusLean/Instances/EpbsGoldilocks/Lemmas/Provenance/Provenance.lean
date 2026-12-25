module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Held
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Accepted

public section

/-! # Where the objects a node holds come from

Before event `e`, every part of every object node `v` holds is a part of an object delivered to
`v`, or an object `v` released, at an earlier event (`held_stateBefore`); so is every part of
what `v` releases at `e` (`releasesAt_parts`). A delivered part signed by an honest key was
released by that key (`Unforgeable`), and `v` releases only objects signed by its own key, so
every signed part of a communicated object whose signer is honest at that time was released by
the signer, at that event or earlier (`signed_part_released`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E)

/-! ## Event times -/

section Times

/-- The time of event `e`; past the last event, the horizon. -/
noncomputable def evTime (e : Nat) : Time :=
  match rho.events[e]? with
  | some ev => ev.time
  | none => rho.horizon

variable {rho} in
omit [DecidableEq V] in
theorem evTime_of {e : Nat} {ev : Event V (Pr ep E).Object} (he : rho.events[e]? = some ev) :
    evTime rho e = ev.time := by
  simp [evTime, he]

variable {rho} in
omit [DecidableEq V] in
theorem evTime_none {e : Nat} (he : rho.events[e]? = none) : evTime rho e = rho.horizon := by
  simp [evTime, he]

theorem evTime_le_horizon (hv : rho.ExecutionValid) (e : Nat) : evTime rho e ≤ rho.horizon := by
  rcases he : rho.events[e]? with _ | ev
  · rw [evTime_none he]
  · rw [evTime_of he]
    exact (hv.in_horizon ev (List.mem_of_getElem? he)).2

theorem evTime_nonneg (hv : rho.ExecutionValid) (e : Nat) : 0 ≤ evTime rho e := by
  rcases he : rho.events[e]? with _ | ev
  · rw [evTime_none he]; exact hv.horizon_nonneg
  · rw [evTime_of he]
    exact (hv.in_horizon ev (List.mem_of_getElem? he)).1

theorem evTime_mono (hv : rho.ExecutionValid) {e e' : Nat} (h : e ≤ e') :
    evTime rho e ≤ evTime rho e' := by
  rcases he' : rho.events[e']? with _ | ev'
  · rw [evTime_none he']; exact evTime_le_horizon rho hv e
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · have hl' := (List.getElem?_eq_some_iff.mp he').1
    obtain ⟨ev, he⟩ : ∃ ev, rho.events[e]? = some ev :=
      ⟨rho.events[e], List.getElem?_eq_getElem (by omega)⟩
    rw [evTime_of he, evTime_of he']
    have hk := List.pairwise_iff_getElem.mp hv.sorted e e' (by omega) hl' h
    rw [(List.getElem?_eq_some_iff.mp he).2, (List.getElem?_eq_some_iff.mp he').2] at hk
    exact hk.elim le_of_lt fun hk => hk.1.le
  · exact le_rfl

end Times

/-! ## Held objects -/

/-- `w` is a part of an object delivered to `v`, or an object `v` released, before event `e`. -/
def Src (v : V) (e : Nat) (w : Wire.Object (pubOf E).n) : Prop :=
  (∃ j < e, ∃ O τ, rho.events[j]? = some (.deliver v O τ) ∧ w ∈ O.parts) ∨
    ∃ j < e, ∃ τ, rho.SendsAt v j τ ∧ w ∈ rho.releasesAt j

theorem src_iff {v : V} {e : Nat} {w : Wire.Object (pubOf E).n} : Src rho v e w ↔
    (∃ j < e, ∃ O τ, rho.events[j]? = some (.deliver v O τ) ∧ w ∈ O.parts) ∨
      ∃ j < e, ∃ τ, rho.SendsAt v j τ ∧ w ∈ rho.releasesAt j := Iff.rfl

theorem Src.mono {v : V} {e e' : Nat} (h : e ≤ e') {w : Wire.Object (pubOf E).n}
    (hw : Src rho v e w) : Src rho v e' w := by
  rcases hw with ⟨j, hj, hw⟩ | ⟨j, hj, hw⟩
  · exact Or.inl ⟨j, by omega, hw⟩
  · exact Or.inr ⟨j, by omega, hw⟩

/-- What node `v` held before event `e` has `Src` parts after it. -/
private theorem held_src_succ {e : Nat} {v : V} (h : Held (Src rho v e) (rho.stateBefore e v).st ∧
      ∀ x ∈ (rho.stateBefore e v).seen, AllParts (Src rho v e) x) :
    Held (Src rho v (e + 1)) (rho.stateBefore e v).st ∧
      ∀ x ∈ (rho.stateBefore e v).seen, AllParts (Src rho v (e + 1)) x :=
  ⟨h.1.mono fun _ => Src.mono rho (Nat.le_succ e),
    fun x hx => (h.2 x hx).mono fun _ => Src.mono rho (Nat.le_succ e)⟩

/-- Event `e` of node `ev.node`: the node keeps `Held` and `Src` parts for its engine `seen`, and
what it releases has `Src` parts. -/
private theorem held_event {e : Nat} {ev : Event V (Pr ep E).Object}
    (he : rho.events[e]? = some ev)
    (h : Held (Src rho ev.node e) (rho.stateBefore e ev.node).st ∧
      ∀ x ∈ (rho.stateBefore e ev.node).seen, AllParts (Src rho ev.node e) x) :
    Held (Src rho ev.node (e + 1)) (rho.stateBefore (e + 1) ev.node).st ∧
      (∀ x ∈ (rho.stateBefore (e + 1) ev.node).seen, AllParts (Src rho ev.node (e + 1)) x) ∧
      ∀ c ∈ rho.releasesAt e, AllParts (Src rho ev.node (e + 1)) c := by
  obtain ⟨h, hs⟩ := held_src_succ rho h
  have rel {v : V} {t : Time} (hv : rho.SendsAt v e t) :
      ∀ c ∈ rho.releasesAt e, Src rho v (e + 1) c := fun c hc =>
    Or.inr ⟨e, Nat.lt_succ_self e, t, hv, hc⟩
  rw [Run.stateBefore_succ rho he]
  cases ev with
  | tick u t =>
    have hr := rel (Or.inl he)
    simp only [Event.node, Run.step, Function.update_self, Run.releasesAt, he] at hr ⊢
    exact held_tick rho _ u t h hs hr
  | deliver u o t =>
    have hr := rel (Or.inr ⟨o, he⟩)
    simp only [Event.node, Run.step, Function.update_self, Run.releasesAt, he] at hr ⊢
    exact held_deliver rho _ u o t h hs
      (allParts_iff.mpr fun w hw => Or.inl ⟨e, Nat.lt_succ_self e, o, t, he, hw⟩) hr
  | restart u t =>
    simp only [Event.node, Run.step, Function.update_self, Run.releasesAt, he]
    exact ⟨held_restore _ _ _ h, hs, List.forall_mem_nil _⟩

/-- **What a node holds**, with `Src` parts for every object of its engine `seen`. -/
theorem held_seen_stateBefore (e : Nat) (v : V) :
    Held (Src rho v e) (rho.stateBefore e v).st ∧
      ∀ x ∈ (rho.stateBefore e v).seen, AllParts (Src rho v e) x := by
  induction e generalizing v with
  | zero =>
    exact ⟨held_iff.mpr ⟨List.forall_mem_nil _, List.forall_mem_nil _, List.forall_mem_nil _,
      List.forall_mem_nil _⟩, List.forall_mem_nil _⟩
  | succ e ih =>
    cases he : rho.events[e]? with
    | none =>
      rw [show rho.stateBefore (e + 1) = rho.stateBefore e by
        simp [Run.stateBefore, List.take_add_one, he]]
      exact held_src_succ rho (ih v)
    | some ev =>
      by_cases hv : v = ev.node
      · subst hv
        obtain ⟨h1, h2, -⟩ := held_event rho he (ih _)
        exact ⟨h1, h2⟩
      · rw [Run.stateBefore_succ rho he, step_other rho (rho.stateBefore e) ev hv]
        exact held_src_succ rho (ih v)

/-- **What a node holds.** -/
theorem held_stateBefore (e : Nat) (v : V) : Held (Src rho v e) (rho.stateBefore e v).st :=
  (held_seen_stateBefore rho e v).1

/-- **What a node releases.** Every part of an object `v` releases at event `e` is a part of an
object delivered to `v`, or an object `v` released, at `e` or earlier. -/
theorem releasesAt_parts {e : Nat} {v : V} {τ : Time} (hs : rho.SendsAt v e τ)
    {O : Wire.Object (pubOf E).n} (hO : O ∈ rho.releasesAt e) :
    AllParts (Src rho v (e + 1)) O := by
  have hev : ∃ ev, rho.events[e]? = some ev ∧ ev.node = v := by
    rcases hs with h | ⟨o, h⟩
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  obtain ⟨ev, he, rfl⟩ := hev
  exact (held_event rho he (held_seen_stateBefore rho e ev.node)).2.2 O hO

/-- What `v` releases is unsigned or signed by `v`'s own key. -/
theorem releasesAt_signed {j : Nat} {v : V} {τ : Time} (hs : rho.SendsAt v j τ)
    {o : Wire.Object (pubOf E).n} (ho : o ∈ rho.releasesAt j) {k : Fin (Fintype.card V)}
    {r : Role} (ha : o.auth = .signed k r) : rho.key k = v := by
  have hsig : o.signer? = some k := by
    obtain ⟨a, m, cs⟩ := o
    change a = _ at ha
    subst ha
    rfl
  have hk : o.signer? = none ∨ o.signer? = some (rho.ownKey v) := by
    rcases hs with h | ⟨p, h⟩ <;> simp only [Run.releasesAt, h] at ho
    · exact rho.tick_signer _ v τ ho
    · exact rho.deliver_signer _ v p τ ho
  rcases hk with h | h
  · cases h.symm.trans hsig
  · rw [← Option.some.inj (h.symm.trans hsig)]
    exact rho.key.apply_symm_apply v

omit [DecidableEq V] in
theorem sendsAt_time {j : Nat} {v : V} {τ : Time} (hs : rho.SendsAt v j τ) :
    evTime rho j = τ := by
  rcases hs with h | ⟨p, h⟩
  · exact evTime_of h
  · exact evTime_of h

/-- **Signed parts of communicated objects.** A part, signed by a key honest at the time of the
event that released or received the object, was released by that key, at that event or
earlier. -/
theorem signed_part_released (hv : rho.ExecutionValid) {j : Nat} {w : V} {τ : Time}
    {O : Wire.Object (pubOf E).n}
    (hc : (rho.SendsAt w j τ ∧ O ∈ rho.releasesAt j) ∨
      rho.events[j]? = some (.deliver w O τ))
    {x : Wire.Object (pubOf E).n} (hx : x ∈ O.parts) {k : Fin (Fintype.card V)} {r : Role}
    (ha : x.auth = .signed k r) (hk : rho.key k ∉ rho.faultyAt τ) :
    ∃ j' ≤ j, ∃ τ', rho.SendsAt (rho.key k) j' τ' ∧ x ∈ rho.releasesAt j' := by
  have hsig : rho.signerOf x = some (rho.key k) := by
    obtain ⟨a, m, cs⟩ := x
    change a = _ at ha
    subst ha
    rfl
  -- a part of an object delivered at `j'' ≤ j`
  have deliv : ∀ j'' ≤ j, ∀ O'' τ'', rho.events[j'']? = some (.deliver w O'' τ'') →
      x ∈ O''.parts → ∃ j' ≤ j, ∃ τ', rho.SendsAt (rho.key k) j' τ' ∧ x ∈ rho.releasesAt j' := by
    intro j'' hj'' O'' τ'' he hx''
    have ht : τ'' ≤ τ := by
      have h1 := evTime_mono rho hv hj''
      rw [evTime_of he] at h1
      rcases hc with ⟨hs, -⟩ | h
      · rwa [sendsAt_time rho hs] at h1
      · rwa [evTime_of h] at h1
    obtain ⟨j', t', hj', hs', hr'⟩ := hv.unforgeable j'' w O'' τ'' he x hx'' _ hsig
      (fun hf => hk (rho.faultyAt_mono ht hf))
    exact ⟨j', by omega, t', hs', hr'⟩
  rcases hc with ⟨hs, hO⟩ | hd
  · rcases allParts_iff.mp (releasesAt_parts rho hs hO) x hx with ⟨j'', hj'', O'', τ'', he, hx''⟩ |
      ⟨j'', hj'', τ'', hs'', hr''⟩
    · exact deliv j'' (by omega) O'' τ'' he hx''
    · refine ⟨j'', by omega, τ'', ?_, hr''⟩
      rw [releasesAt_signed rho hs'' hr'' ha]
      exact hs''
  · exact deliv j le_rfl O τ hd hx

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end
