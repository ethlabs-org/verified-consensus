module
public import ConsensusLeanTest.Layers.Slots.EpbsSent
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RoleRun
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.View

public section

/-! # Votes in an ePBS run: cast, sent and held

* An honest node that casts a vote sends it in the same event, as an object of its own
  (`cast_released`). It sends one vote per slot and role (`released_head`, `released_ptc`).
* A vote that a node holds is of a member of the committee (`held_seat`). If its signer is still
  honest, it cast this vote before (`held_cast`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Family Wire

/-! ## Where held votes come from -/

/-- All votes in the pools satisfy `Q`. -/
@[expose] def Pooled {n : Nat} (A : State n) (Q : Message n → Prop) : Prop := (∀ a ∈ A.heads, Q (.head a.1)) ∧ ∀ a ∈ A.ptc, Q (.ptc a.1)

section Step
variable {sp : Goldilocks.AC.ACParams}

/-- **A call pools only the vote that it brings and the one that it casts.** -/
theorem step_pools {A : State sp.n} {Q : Message sp.n → Prop} (h : Pooled A Q) (k : Fin sp.n) (Ψ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call)
    (hm : ∀ m, c = .message m → Q m) (ho : ∀ e ∈ ((epbsAC sp).step k A Ψ t c).2, Q e.msg) : Pooled ((epbsAC sp).step k A Ψ t c).1 Q := by
  classical
  have call {U : State sp.n} (hU : Pooled U Q) (ho : ∀ e ∈ (AC.tryHead sp (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t k).2, Q e.msg) :
      Pooled (AC.tryHead sp (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t k).1 Q := by
    refine poolBacked_iff.1 (PoolBacked.tryHead sp (poolBacked_iff.2 ?_) ho)
    obtain ⟨lk, lc, qs, e, -⟩ := AC.optimistic_eq sp U (eraseFrame Ψ) t
    rw [e]; exact hU
  cases c with
  | tick => exact poolBacked_iff.1 (PoolBacked.tick sp (poolBacked_iff.2 h) ho)
  | message m => exact call (poolBacked_iff.1 (PoolBacked.receive sp (A := eraseState A) (poolBacked_iff.2 h) (hm m rfl))) ho
  | block B => exact call (by split <;> exact h) ho
  | proposal =>
    obtain ⟨qs, e, -⟩ := AC.proposal_eq sp (A := eraseState A) (Φ := eraseFrame Ψ) (t := t)
    change Pooled (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1 Q
    rw [e]; exact h
  | toFG => exact h
  | restart => exact ⟨List.forall_mem_nil _, List.forall_mem_nil _⟩
end Step

section Local
variable {ep : EpbsParams} {p : Model.Public}

/-- Since `L₀` the node has pooled only votes that it saw or cast. -/
private def Known (Q : Message p.n → Prop) (L₀ : Local ep p) (L : Local ep p) (ℓ : List (LogEntry (Family.params L₀))) : Prop :=
  Pooled L.node.ac fun m => Q m ∨ Wire.backed L.seen m ∨ CastIn (sp := Family.params L₀) ℓ m

private theorem mono {n : Nat} {A : State n} {Q Q' : Message n → Prop} (h : Pooled A Q) (hQ : ∀ m, Q m → Q' m) : Pooled A Q' :=
  ⟨fun a ha => hQ _ (h.1 a ha), fun a ha => hQ _ (h.2 a ha)⟩

private theorem Known.call {Q : Message p.n → Prop} {L₀ L U : Local ep p} {ℓ : List (LogEntry (Family.params L₀))} (N : Goldilocks.NodeState (epbsAC (Family.params L))) (hN : Pooled N.ac fun m => Q m ∨ Wire.backed L.seen m ∨ CastIn (sp := Family.params L₀) ℓ m)
    (g) (t : Time) (c : (epbsAC (Family.params L)).Call) (hm : ∀ m, c = .message m → Wire.backed L.seen m) (ℓ' : List (LogEntry (Family.params L))) (hs : U.seen = L.seen)
    (hℓ : acEntry g L.key N t c ∈ ℓ') (hU : U.node.ac = (Goldilocks.Node.acCall L.key N t c).1.ac) : Known Q L₀ U (ℓ ++ ℓ') := by
  unfold Known
  rw [hs, hU]
  refine step_pools (sp := Family.params L) (mono hN fun m => .imp_right (.imp_right fun h => h.mono (List.subset_append_left _ _))) L.key _ t c (fun m e => .inr (.inl (hm m e))) fun e he => ?_
  exact .inr (.inr ⟨_, List.mem_append_right _ hℓ, _, rfl, e, he, rfl⟩)

private theorem known_inv (Q : Message p.n → Prop) (L₀ : Local ep p) (D : Duty → Prop) : LogDutyInv L₀ D AnyObj (Known Q L₀) where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h
  start _ _ h := h
  step {L _ ℓ _} s h := by
    have more : ∀ (ℓ' : List (LogEntry (Family.params L))), Known Q L₀ L (ℓ ++ ℓ') := fun ℓ' => mono h fun m => .imp_right (.imp_right fun h => h.mono (List.subset_append_left _ _))
    cases s with
    | message o m hs g =>
      obtain ⟨x, -, hx, hm, ha, -⟩ := hs.object
      exact Known.call L.node h g L.time (.message m) (fun _ e => by cases e; exact ⟨x, hs.seen x hx, hm, ha⟩) _ rfl (List.mem_singleton_self _) rfl
    | block o ds B d _ _ _ _ hs g =>
      rcases onBlock_cases (S := declared L d) hs with ⟨-, e⟩ | ⟨fg, -, e⟩ <;> rw [e]
      · exact more _
      · exact Known.call (L := L) { (declared L d).node with fg := fg } h g L.time (.block B) nofun _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    | take o ds pd =>
      rw [List.append_nil]
      exact mono h fun m => .imp_right (.imp_left fun ⟨x, hx, y⟩ => ⟨x, List.mem_cons_of_mem _ hx, y⟩)
    | attestation => exact more _
    | _ => rw [List.append_nil]; exact h
  own {L _ _ ℓ _} s _ h := by
    cases s with
    | tick t => exact Known.call L.node h (.duty (.tick t)) t .tick nofun _ rfl (List.mem_singleton_self _) rfl
    | proposal => exact Known.call L.node h (.duty (.propose _)) L.time .proposal nofun _ rfl (List.mem_singleton_self _) rfl
    | toFG => exact Known.call L.node h (.duty .attest) L.time .toFG nofun _ rfl (List.mem_singleton_self _) rfl
    | _ => exact mono h fun m => .imp_right (.imp_right fun h => h.mono (List.subset_append_left _ _))
end Local

section Run
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The node holds this vote. -/
@[expose] def Holds {n : Nat} (A : State n) (m : Message n) : Prop := (∃ v t, m = .head v ∧ (v, t) ∈ A.heads) ∨ ∃ v t, m = .ptc v ∧ (v, t) ∈ A.ptc

theorem Holds.ballot {n : Nat} {A : State n} {m : Message n} (h : Holds A m) : Ballot m := h.imp (fun ⟨v, _, e, _⟩ => ⟨v, e⟩) fun ⟨v, _, e, _⟩ => ⟨v, e⟩

private theorem Holds.of {n : Nat} {A : State n} {Q : Message n → Prop} (h : Pooled A Q) {m} (hm : Holds A m) : Q m := by
  rcases hm with ⟨v, t, rfl, hv⟩ | ⟨v, t, rfl, hv⟩
  exacts [h.1 _ hv, h.2 _ hv]

/-- **A held vote was seen or cast by the node before.** -/
theorem held_source (hv : (epbsSystem ep V).Valid r) (z : V) (i : Nat) {m : Message (Fintype.card V)} (h : Holds (Reads.atCut r z i).node.ac m) :
    (∃ o ∈ (r.2.stateBefore i z).seen, ∃ x, Model.Obj.Contains o x ∧ x.msg = .data (.ac m) ∧ authentic x m) ∨ ∃ k < i, CastIn (sp := paramsOf r z) (eventLog r z k) m := by
  have seen : ∀ i, Wire.backed (Reads.atCut r z i).seen m → ∃ o ∈ (r.2.stateBefore i z).seen, ∃ x, Model.Obj.Contains o x ∧ x.msg = .data (.ac m) ∧ authentic x m := by
    rintro i ⟨x, hx, y⟩
    obtain ⟨o, ho, hc⟩ := inCl_iff.1 ((wCut_iff.1 (wcut_atCut r hv z i)).1 x hx)
    exact ⟨o, ho, x, hc, y⟩
  induction i with
  | zero => rcases h with ⟨_, _, -, h⟩ | ⟨_, _, -, h⟩ <;> cases h
  | succ i ih =>
    let Q : Message (Model.pubOf r.1).n → Prop := Holds (n := Fintype.card V) (Reads.atCut r z i).node.ac
    have start : Known Q (Reads.atCut r z i) (Reads.atCut r z i) [] := ⟨fun a ha => .inl (.inl ⟨a.1, a.2, rfl, ha⟩), fun a ha => .inl (.inr ⟨a.1, a.2, rfl, ha⟩)⟩
    have key := (known_inv Q (Reads.atCut r z i) (DutyAt (evtTime r i))).next_cut_valid hv ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)
      (Q := Known Q (Reads.atCut r z i)) (fun h => h) start (fun _ => start) (fun _ => start) (fun _ _ _ _ _ => trivial)
      ⟨List.forall_mem_nil _, List.forall_mem_nil _⟩
    rcases Holds.of key h with h | h | h
    · rcases ih h with ⟨o, ho, y⟩ | ⟨k, hk, y⟩
      · exact .inl ⟨o, r.2.seen_mono (Nat.le_succ i) z ho, y⟩
      · exact .inr ⟨k, hk.trans (Nat.lt_succ_self i), y⟩
    · exact .inl (seen _ h)
    · exact .inr ⟨i, Nat.lt_succ_self i, h⟩

/-- The signer of a vote. -/
@[expose] def signer {n : Nat} : Message n → Option (Fin n)
  | .head v => some v.signer
  | .ptc v => some v.signer
  | _ => none

omit [DecidableEq V] in
private theorem signer_of {m : Message (Fintype.card V)} (hm : Ballot m) {o : Wire.Object (Fintype.card V)} (ha : authentic o m) {k} (hk : signer m = some k) : o.auth = .signed k (msgRole m) := by
  rcases hm with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> (cases hk; exact ha)

/-- **A held vote is of a member** of the committee that it is for. -/
theorem held_seat (hv : (epbsSystem ep V).Valid r) {z : V} {i : Nat} {m : Message (Fintype.card V)} (h : Holds (Reads.atCut r z i).node.ac m) {k} (hk : signer m = some k) : k ∈ r.2.sel (msgRole m) := by
  rcases held_source hv z i h with ⟨o, ho, x, hc, hm, ha⟩ | ⟨j, -, hj⟩
  · obtain ⟨j, o', -, h1, h2⟩ := r.2.mem_viewIdx_iff.1 ((Model.mem_closure_iff _ _).2 ⟨o, ho, hc⟩ : x ∈ r.2.ViewIdx z i)
    have hO : x ∈ r.2.Observed := Family.observed_of_communicated r hv (h1.elim (fun ⟨t, a, b⟩ => ⟨z, t, o', .inl ⟨j, a, b⟩, h2⟩) fun ⟨t, a⟩ => ⟨z, t, o', .inr ⟨j, a⟩, h2⟩)
    exact r.2.selected_of_observed hO (Model.Obj.Contains.refl _) (signer_of h.ballot ha hk)
  · have hc := (event_casts hv z j).own m hj
    obtain ⟨h1, h2⟩ := roles_atCut r z j
    rcases h.ballot with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases hk
    · have := hc.2.2.1
      rw [h1] at this
      rw [hc.1]; exact of_decide_eq_true this
    · have := hc.2.2.1
      rw [h2] at this
      rw [hc.1]; exact of_decide_eq_true this

/-- **A held vote of a validator that is still honest was cast by it before.** -/
theorem held_cast (hv : (epbsSystem ep V).Valid r) {z x : V} {i : Nat} (hi : i ≤ r.2.events.length) {m : Message (Fintype.card V)} (h : Holds (Reads.atCut r z i).node.ac m)
    (hk : signer m = some (r.2.ownKey x)) (hx : r.2.point.HonestAt x (r.2.cutTime i)) : ∃ k < i, CastIn (sp := paramsOf r x) (eventLog r x k) m := by
  rcases held_source hv z i h with ⟨o, ho, y, hc, hm, ha⟩ | ⟨j, hj, hcast⟩
  · obtain ⟨j, hj, t, hs, hr⟩ := Model.Run.signed_seen_released (rho := r.2) hv hi (o := y) ((Model.mem_closure_iff _ _).2 ⟨o, ho, hc⟩) hx (by
      have := signer_of h.ballot ha hk
      obtain ⟨a, _, _⟩ := y
      change a = _ at this
      subst this
      exact congrArg some (r.2.key.apply_symm_apply x))
    exact ⟨j, hj, released_cast hv hs hr h.ballot hm⟩
  · have hc := (event_casts hv z j).own m hcast
    have e : r.2.ownKey x = r.2.ownKey z := by
      rcases h.ballot with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> exact (Option.some.inj hk).symm.trans hc.1
    obtain rfl := r.2.key.symm.injective e
    exact ⟨j, hj, hcast⟩

/-- An event in which a node casts is an event of this node, and it is honest and awake then. -/
theorem cast_event (hv : (epbsSystem ep V).Valid r) {x : V} {k : Nat} {m : Message (Fintype.card V)} (h : CastIn (sp := paramsOf r x) (eventLog r x k) m) :
    k < r.2.events.length ∧ r.2.SendsAt x k (evtTime r k) ∧ r.2.point.HonestAt x (evtTime r k) := by
  have hk := castIn_lt h
  by_cases hy : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = x
  · obtain ⟨ev, he, hy⟩ := hy
    have ht := evtTime_of_getElem he
    have hh : r.2.point.HonestAt x (evtTime r k) := by
      rw [ht, ← hy]
      exact (show r.2.ExecutionValid from hv).honest_only ev (List.mem_of_getElem? he)
    refine ⟨hk, ?_, hh⟩
    cases ev with
    | tick w t => obtain rfl : w = x := hy; exact .inl (ht ▸ he)
    | deliver w o t => obtain rfl : w = x := hy; exact .inr ⟨o, ht ▸ he⟩
    | restart w t =>
      obtain rfl : w = x := hy
      have p := (event_path hv w he rfl).1
      rw [p] at h
      obtain ⟨e, he, a, ha, y, hy, -⟩ := h
      obtain rfl := List.mem_singleton.1 he
      cases ha; cases hy
  · rw [(event_other (r := r) (y := x) (i := k) fun ev he h => hy ⟨ev, he, h⟩).1] at h
    exact (Once.not_nil h).elim

/-- **A cast vote is sent in its event**, as an object of its own. -/
theorem cast_released (hv : (epbsSystem ep V).Valid r) {x : V} {k : Nat} {m : Message (Fintype.card V)} (hm : Ballot m) (h : CastIn (sp := paramsOf r x) (eventLog r x k) m) :
    r.2.SendsAt x k (evtTime r k) ∧ Wire.acObj (r.2.ownKey x) m ∈ r.2.releasesAt k := by
  obtain ⟨hk, hs, hh⟩ := cast_event hv h
  refine ⟨hs, ?_⟩
  have hsig : signer m = some (r.2.ownKey x) := by
    have := (event_casts hv x k).own m h
    rcases hm with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> exact congrArg some this.1
  -- the node publishes it
  obtain ⟨e, he, a, ha, y, hy, hym⟩ := id h
  have hpub := event_pub hv (x := x) (i := k) (m := m) ⟨by rcases hm with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> trivial, hk, e, he, a, ha, .inl ⟨y, hy, hym⟩⟩
  obtain ⟨O, hO, -, -, o, ho, hom, hau, hc⟩ := (pub_iff _ _ _ _).1 hpub
  have ho : Model.Obj.Contains O o := by
    rcases ho with ho | rfl
    · exact Model.Obj.Contains.step ho (Model.Obj.Contains.refl o)
    · exact Model.Obj.Contains.refl o
  have e : o = Wire.acObj (r.2.ownKey x) m := by
    have := signer_of hm hau hsig
    obtain ⟨a, b, c⟩ := o
    change a = _ at this
    change b = _ at hom
    change c = _ at hc
    subst this hom hc
    rfl
  subst e
  -- it sent the vote on its own, and this can only have been now
  have hseen : O ∈ (r.2.stateBefore (k + 1) x).seen := r.2.releasesAt_seen hs hO
  obtain ⟨j, hj, t, hs', hr⟩ := Model.Run.signed_seen_released (rho := r.2) hv (i := k + 1) hk (v := x) (u := x) ((Model.mem_closure_iff _ _).2 ⟨O, hseen, ho⟩) hh (congrArg some (r.2.key.apply_symm_apply x))
  have h' := released_cast hv hs' hr hm rfl
  have : j = k := by
    rcases hm with ⟨v, rfl⟩ | ⟨v, rfl⟩
    exacts [(one_head hv h' h rfl).1, (one_ptc hv h' h rfl).1]
  exact this ▸ hr

/-- **A sent vote was cast** at this time. -/
theorem released_iff (hv : (epbsSystem ep V).Valid r) {x : V} {t : Time} {m : Message (Fintype.card V)} (hm : Ballot m) :
    r.2.releases x (Wire.acObj (r.2.ownKey x) m) t ↔ ∃ k, evtTime r k = t ∧ CastIn (sp := paramsOf r x) (eventLog r x k) m := by
  constructor
  · rintro ⟨k, hs, ho⟩
    exact ⟨k, hs.elim evtTime_of_getElem fun ⟨_, h⟩ => evtTime_of_getElem h, released_cast hv hs ho hm rfl⟩
  · rintro ⟨k, rfl, h⟩
    exact ⟨k, cast_released hv hm h⟩

/-- **The HEAD vote of a slot** is the one that the node cast. -/
theorem released_head (hv : (epbsSystem ep V).Valid r) {x : V} {k : Nat} {v : HeadVote (Fintype.card V)} (h : CastIn (sp := paramsOf r x) (eventLog r x k) (.head v)) :
    EpbsToday.released r x (EpbsToday.ballot r v.slot x) = v.target := by
  have hs : v.signer = r.2.ownKey x := ((event_casts hv x k).own _ h).1
  have e : EpbsToday.ballot r v.slot x v.target = .head v := by unfold EpbsToday.ballot; rw [← hs]
  have ex : ∃ X, ∃ t, r.2.releases x (Wire.acObj (r.2.ownKey x) (EpbsToday.ballot r v.slot x X)) t := ⟨v.target, _, (released_iff hv (.inl ⟨v, e⟩)).2 ⟨k, rfl, by rw [e]; exact h⟩⟩
  obtain ⟨t, ht⟩ := Classical.epsilon_spec ex
  obtain ⟨j, -, hj⟩ := (released_iff hv (.inl ⟨_, rfl⟩)).1 ht
  exact congrArg (fun v : HeadVote (Fintype.card V) => v.target) (one_head hv hj h rfl).2

/-- **The payload committee vote of a slot** is the one that the node cast. -/
theorem released_ptc (hv : (epbsSystem ep V).Valid r) {x : V} {k : Nat} {v : PtcVote (Fintype.card V)} (h : CastIn (sp := paramsOf r x) (eventLog r x k) (.ptc v)) [Nonempty Sample] :
    EpbsToday.released r x (fun y => (.ptc ⟨r.2.ownKey x, v.slot, y⟩ : Message (Fintype.card V))) = v.target := by
  have hs : v.signer = r.2.ownKey x := ((event_casts hv x k).own _ h).1
  have e : (.ptc ⟨r.2.ownKey x, v.slot, v.target⟩ : Message (Fintype.card V)) = .ptc v := by rw [← hs]
  have ex : ∃ X : Sample, ∃ t, r.2.releases x (Wire.acObj (r.2.ownKey x) (.ptc ⟨r.2.ownKey x, v.slot, X⟩ : Message (Fintype.card V))) t := ⟨v.target, _, (released_iff hv (.inr ⟨v, e⟩)).2 ⟨k, rfl, by rw [e]; exact h⟩⟩
  obtain ⟨t, ht⟩ := Classical.epsilon_spec ex
  obtain ⟨j, -, hj⟩ := (released_iff hv (.inr ⟨_, rfl⟩)).1 ht
  exact congrArg (fun v : PtcVote (Fintype.card V) => v.target) (one_ptc hv hj h rfl).2
end Run

end Consensus.Layers.Slots.EpbsRun
end
