module
public import ConsensusLeanTest.Layers.Slots.EpbsAdds
public import ConsensusLeanTest.Layers.Slots.EpbsWrites
import ConsensusLeanTest.Layers.Slots.EpbsCheck
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The calls of an ePBS event, one after the other

`event_steps` is an event of a node, without the case of a tick. Then for a call of the chain in the
event: what it finds from before (`Path.call_from`), what it leaves to the rest (`Path.call_to`),
and what a later call finds (`Path.call_next`). This is about the last slot voted in and the pool of
HEAD votes. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog

section
variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n} {k : Fin p.n} {t : Time} {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))}

/-- Any call but a restart. -/
@[expose] def NoRestart (c : (epbsAC (clock ep p hn)).Call) : Prop := c ≠ .restart

private theorem not_restart : ¬ NoRestart (ep := ep) (p := p) (hn := hn) .restart := fun h => h rfl

/-- The last slot voted in is as before, or the slot of the event. -/
theorem Path.voted (s : Path NoRestart k t N ℓ N') : N'.ac.voted = N.ac.voted ∨ N'.ac.voted = ((clock ep p hn).slot t : Int) := (s.casts not_restart).head.grows

theorem Path.voted_stays (s : Path NoRestart k t N ℓ N') (h : N.ac.voted = ((clock ep p hn).slot t : Int)) : N'.ac.voted = ((clock ep p hn).slot t : Int) := s.voted.elim (·.trans h) id

private theorem taking_voted {sp : Goldilocks.AC.ACParams} (A : State sp.n) (t : Time) (c : (epbsAC sp).Call) : (taking A t c).voted = A.voted := by
  cases c with
  | message m => exact (receive_guards (eraseState A) m).1
  | block B => unfold taking; dsimp only; split <;> rfl
  | _ => rfl

/-- **A call in an event**: what comes before it, and what comes after it. -/
theorem Path.at_call (s : Path NoRestart k t N ℓ N') {j : Nat} {e : LogEntry (clock ep p hn)} {a} (he : ℓ[j]? = some e) (hc : e.cut = .ac a) :
    ∃ g ℓ₁ M₀ M ℓ₂ M', Path NoRestart k t N ℓ₁ M₀ ∧ (M₀.ac.voted = M.ac.voted ∧ M₀.ac.restartTime = M.ac.restartTime) ∧ e = acEntry g k M t a.call ∧ M'.ac = e.acPost ∧ Path NoRestart k t M' ℓ₂ N' ∧ a.call ≠ .restart ∧ (∃ ℓ', Path NoRestart k t N ℓ' M') ∧ ∀ i, ℓ[j + 1 + i]? = ℓ₂[i]? := by
  obtain ⟨ℓ₁, N₁, m, N₂, ℓ₂, i, p1, mv, p2, rfl, rfl, hi⟩ := s.split he
  have one : ∀ {x e : LogEntry (clock ep p hn)} {i : Nat}, [x][i]? = some e → i = 0 ∧ e = x := fun {x e i} h => by
    rcases i with _ | i
    · exact ⟨rfl, (Option.some.inj h).symm⟩
    · simp at h
  have after : ∀ {m : List (LogEntry (clock ep p hn))} {i : Nat}, m.length = i + 1 → ∀ i', (ℓ₁ ++ m ++ ℓ₂)[ℓ₁.length + i + 1 + i']? = ℓ₂[i']? := by
    intro m i hm i'
    rw [List.getElem?_append_right (by rw [List.length_append]; omega)]
    congr 1
    rw [List.length_append]; omega
  have full : ∃ ℓ', Path NoRestart k t N ℓ' N₂ := ⟨_, p1.tail mv⟩
  cases mv with
  | quiet A hA => cases i <;> cases hi
  | record | attestation | refused => obtain ⟨-, rfl⟩ := one hi; cases hc
  | block g B fg hB hs hf _ =>
    rcases i with _ | _ | i
    · cases Option.some.inj hi; cases hc
    · cases Option.some.inj hi; cases hc
      exact ⟨g, ℓ₁, N₁, { N₁ with ac := listed N₁.ac B, fg := fg }, ℓ₂, _, p1, ⟨rfl, rfl⟩, rfl, rfl, p2, nofun, full, after rfl⟩
    · simp at hi
  | call g c hb hm =>
    obtain ⟨rfl, rfl⟩ := one hi
    cases hc
    exact ⟨g, ℓ₁, N₁, N₁, ℓ₂, _, p1, ⟨rfl, rfl⟩, rfl, rfl, p2, hm, full, after (i := 0) rfl⟩

private theorem taking_since {sp : Goldilocks.AC.ACParams} (A : State sp.n) (t : Time) (c : (epbsAC sp).Call) : (taking A t c).restartTime = A.restartTime := by
  cases c with
  | message m =>
    obtain ⟨hs, ps, os, es, pl, e, -⟩ := AC.receive_eq sp (eraseState A) t m
    exact (congrArg State.restartTime e).trans rfl
  | block B => unfold taking; dsimp only; split <;> rfl
  | _ => rfl

/-- **At the deadline a node votes**, or it has done so. -/
theorem tick_votes {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} {t : Time} (A : State sp.n) (Φ : Frame sp.n) (hj : AC.joined sp A t) (ht : t = sp.ts (sp.slot t) + sp.Δ) : ((epbsAC sp).step k A Φ t .tick).1.voted = (sp.slot t : Int) := by
  classical
  change (AC.tick sp (eraseState A) (eraseFrame Φ) t k).1.voted = _
  have hj' : ¬ ¬ AC.joined sp (eraseState A) t := not_not.2 hj
  unfold AC.tick
  dsimp only
  rw [ite_eq_right hj', ite_eq_left ht]
  unfold AC.tryHead
  dsimp only
  split
  · rename_i h
    exact h.elim (absurd · hj') fun h => h.elim id fun h => absurd ht h.ne'
  split
  · rename_i h
    exact absurd ht h.1.ne
  split
  · rfl
  · exact ((optimistic_guards _ _).1.trans (receive_guards _ _).1)

private theorem step_heads {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} (A : State sp.n) (Φ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call) :
    ∀ x ∈ ((epbsAC sp).step k A Φ t c).2, ∀ y, x.msg = .head y → x.readPoint.voted = (sp.slot t : Int) ∧ (AC.receive sp x.readPoint t (.head y)).heads ⊆ ((epbsAC sp).step k A Φ t c).1.heads := by
  classical
  have try' : ∀ (A : State sp.n) (Φ : Frame sp.n), ∀ x ∈ (AC.tryHead sp A Φ t k).2, ∀ y, x.msg = .head y → x.readPoint.voted = (sp.slot t : Int) ∧ (AC.receive sp x.readPoint t (.head y)).heads ⊆ (AC.tryHead sp A Φ t k).1.heads := by
    intro A Φ x hx y hy
    rcases EpbsRules.tries (A := A) (Φ := Φ) (t := t) k with h | ⟨-, U, hU, ⟨-, h⟩ | ⟨-, z, d, h⟩⟩ <;> rw [h] at hx ⊢
    · cases hx
    · cases hx
    · obtain rfl := List.mem_singleton.1 hx
      injection hy with hy
      subst hy
      obtain ⟨q, rfl⟩ := hU
      refine ⟨rfl, ?_⟩
      rw [(optimistic_guards _ Φ).2.2]
  cases c with
  | message m => exact try' _ _
  | block B => exact try' _ _
  | tick =>
    change ∀ x ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t k).2, ∀ y, x.msg = .head y → _ ∧ _ ⊆ (AC.tick sp (eraseState A) (eraseFrame Φ) t k).1.heads
    have ne : ∀ (v : PtcVote sp.n) y, (.ptc v : Message sp.n) ≠ .head y := nofun
    refine AC.tick_ind sp (Q := fun R => ∀ x ∈ R.2, ∀ y, x.msg = .head y → x.readPoint.voted = (sp.slot t : Int) ∧ (AC.receive sp x.readPoint t (.head y)).heads ⊆ R.1.heads) (fun x hx => absurd hx List.not_mem_nil)
      (fun _ => try' _ _) (fun _ U _ x hx => absurd hx List.not_mem_nil) fun _ U _ _ _ v _ _ _ _ _ x hx y hy => ?_
    rw [List.mem_singleton.1 hx] at hy
    exact absurd hy (ne _ _)
  | proposal => exact fun x hx => absurd hx List.not_mem_nil
  | toFG | restart => exact fun x hx => absurd hx List.not_mem_nil

variable (h0 : 0 ≤ t) (s : Path NoRestart k t N ℓ N') (hf : Fine (sp := clock ep p hn) t N.ac N.fg) {j : Nat} {e : LogEntry (clock ep p hn)} {a : Goldilocks.ACLabel (epbsAC (clock ep p hn))} (he : ℓ[j]? = some e) (hc : e.cut = .ac a)

include s he hc in
/-- **What a call finds from before.** -/
theorem Path.call_from : ((taking (sp := clock ep p hn) e.acPre t a.call).voted = N.ac.voted ∨ (taking (sp := clock ep p hn) e.acPre t a.call).voted = ((clock ep p hn).slot t : Int)) ∧
    (taking (sp := clock ep p hn) e.acPre t a.call).restartTime = N.ac.restartTime ∧ (e.acPost.voted = e.acPre.voted ∨ e.acPost.voted = ((clock ep p hn).slot t : Int)) := by
  obtain ⟨g, ℓ₁, M₀, M, ℓ₂, M', p1, ⟨h1, h1'⟩, rfl, h2, -⟩ := s.at_call he hc
  rw [taking_voted (sp := clock ep p hn), taking_since (sp := clock ep p hn)]
  have h3 := p1.voted
  have h4 := congrArg (fun x => x.2.2) (p1.casts not_restart).same
  rw [h1] at h3
  exact ⟨h3, h1'.symm.trans h4, (step_casts (sp := clock ep p hn) k M.ac (Goldilocks.Node.frame M) t a.call).voted⟩

include h0 s hf he hc in
/-- **What a call leaves to the rest of the event.** -/
theorem Path.call_to : (taking (sp := clock ep p hn) e.acPre t a.call).heads ⊆ N'.ac.heads ∧ ((taking (sp := clock ep p hn) e.acPre t a.call).voted = ((clock ep p hn).slot t : Int) → N'.ac.voted = ((clock ep p hn).slot t : Int)) ∧
    (e.acPost.voted = ((clock ep p hn).slot t : Int) → N'.ac.voted = ((clock ep p hn).slot t : Int)) ∧
      ∀ x ∈ a.emits, ∀ y, x.msg = .head y → x.readPoint.voted = ((clock ep p hn).slot t : Int) ∧ (AC.receive (clock ep p hn) x.readPoint t (.head y)).heads ⊆ N'.ac.heads := by
  obtain ⟨g, ℓ₁, M₀, M, ℓ₂, M', p1, h1, rfl, h2, p2, hr, ⟨_, full⟩, -⟩ := s.at_call he hc
  have mono : M'.ac.heads ⊆ N'.ac.heads := fun x hx => (p2.adds h0 not_restart (full.fine h0 hf)).2.1.1 x hx
  have hP : M'.ac = ((epbsAC (clock ep p hn)).step k M.ac (Goldilocks.Node.frame M) t a.call).1 := h2
  have own := step_votes (sp := clock ep p hn) k (A := M.ac) (Goldilocks.Node.frame M) t a.call hr
  have hstep := step_heads (sp := clock ep p hn) (k := k) M.ac (Goldilocks.Node.frame M) t a.call
  have grow := (step_casts (sp := clock ep p hn) k M.ac (Goldilocks.Node.frame M) t a.call).voted
  rw [← hP] at own hstep grow
  have ha : a.emits = ((epbsAC (clock ep p hn)).step k M.ac (Goldilocks.Node.frame M) t a.call).2 := (congrArg Goldilocks.ACLabel.emits (Goldilocks.Cut.ac.inj hc)).symm
  refine ⟨fun x hx => mono (own.heads.1 hx), fun hv => p2.voted_stays ?_, fun hv => p2.voted_stays (h2 ▸ hv), fun x hx y hy => ?_⟩
  · rw [taking_voted (sp := clock ep p hn)] at hv
    exact grow.elim (·.trans hv) id
  · rw [ha] at hx
    obtain ⟨h3, h4⟩ := hstep x hx y hy
    exact ⟨h3, fun _ h => mono (h4 h)⟩

include h0 s hf he hc in
/-- **What a later call of the event finds.** -/
theorem Path.call_next {j' : Nat} (hj : j < j') {e' : LogEntry (clock ep p hn)} {a' : Goldilocks.ACLabel (epbsAC (clock ep p hn))} (he' : ℓ[j']? = some e') (hc' : e'.cut = .ac a') :
    (taking (sp := clock ep p hn) e.acPre t a.call).heads ⊆ (taking (sp := clock ep p hn) e'.acPre t a'.call).heads ∧
      (e.acPost.voted = ((clock ep p hn).slot t : Int) → (taking (sp := clock ep p hn) e'.acPre t a'.call).voted = ((clock ep p hn).slot t : Int)) := by
  obtain ⟨g, ℓ₁, M₀, M, ℓ₂, M', p1, h1, rfl, h2, p2, hr, ⟨_, full⟩, h3⟩ := s.at_call he hc
  have hi : ℓ₂[j' - (j + 1)]? = some e' := by rw [← h3, ← he']; congr 1; omega
  have own := step_votes (sp := clock ep p hn) k (A := M.ac) (Goldilocks.Node.frame M) t a.call hr
  have hP : M'.ac = ((epbsAC (clock ep p hn)).step k M.ac (Goldilocks.Node.frame M) t a.call).1 := h2
  rw [← hP] at own
  refine ⟨fun x hx => (p2.adds_call h0 not_restart (full.fine h0 hf) hi hc').2.1.1 x (own.heads.1 hx), fun hv => ?_⟩
  exact (p2.call_from hi hc').1.elim (·.trans ((congrArg State.voted h2).trans hv)) id
end

section Run
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **What node `y` does in an event** that is no restart. -/
theorem event_steps (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat} (h : ∀ t, r.2.events[i]? ≠ some (.restart y t)) :
    Path (ep := ep) (p := Model.pubOf r.1) (hn := card_pos y) NoRestart (r.2.ownKey y) (evtTime r i) (Reads.atCut r y i).node (eventLog r y i) (Reads.atCut r y (i + 1)).node := by
  by_cases hy : ∃ ev, r.2.events[i]? = some ev ∧ ev.node = y
  · obtain ⟨ev, he, hy⟩ := hy
    have ht := evtTime_of_getElem he
    have p := event_path hv y he hy
    cases ev with
    | tick w t =>
      obtain rfl : evtTime r i = t := ht
      obtain ⟨x, ℓ, e, p⟩ := p
      rw [e]
      have q : Path (ep := ep) (p := Model.pubOf r.1) (hn := card_pos y) NoRestart (r.2.ownKey y) (evtTime r i) (Reads.atCut r y i).node [] (withInput (Reads.atCut r y i).node x) := .one (.quiet _ _ ⟨(Reads.atCut r y i).node.ac.proposalReceipts, x, rfl⟩ fun _ h => h)
      exact (q.tail (.call _ (.duty (.tick (evtTime r i))) .tick nofun nofun)).trans (p.mono fun c hc => hc.1)
    | deliver w o t =>
      obtain rfl : evtTime r i = t := ht
      exact p.mono fun c hc => hc.1
    | restart w t =>
      obtain rfl : w = y := hy
      exact absurd he (h t)
  · have e := event_other (r := r) (y := y) (i := i) fun ev he h => hy ⟨ev, he, h⟩
    rw [e.1, e.2]
    exact .refl

/-- Without a restart the time since when a node is up stays. -/
theorem event_since (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat} (h : ∀ t, r.2.events[i]? ≠ some (.restart y t)) : (Reads.atCut r y (i + 1)).node.ac.restartTime = (Reads.atCut r y i).node.ac.restartTime :=
  congrArg (fun x => x.2.2) ((event_steps hv y h).casts not_restart).same

/-- A restart sets it. -/
theorem restart_since (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {t : Time} (h : r.2.events[i]? = some (.restart y t)) : (Reads.atCut r y (i + 1)).node.ac.restartTime = ((t : Time) : WithBot Time) :=
  (congrArg (fun N : NodeSt ep (Model.pubOf r.1) (card_pos y) => N.ac.restartTime) (event_path hv y h rfl).2).trans rfl

/-- **In the tick at the deadline the later calls find that the node has voted.** -/
theorem deadline_call (hv : (epbsSystem ep V).Valid r) {y : V} {i j : Nat} {t : Time} (h : r.2.events[i]? = some (.tick y t)) (ht : t = (paramsOf r y).ts ((paramsOf r y).slot t) + (paramsOf r y).Δ)
    (hj : AC.joined (paramsOf r y) (Reads.atCut r y i).node.ac t) {e ℓ} (he : (eventLog r y i)[j]? = some e) (hl : e.cut = .ac ℓ) (hc : ℓ.call ≠ .tick) :
    (taking (sp := paramsOf r y) e.acPre (evtTime r i) ℓ.call).voted = ((paramsOf r y).slot t : Int) := by
  obtain rfl : evtTime r i = t := evtTime_of_getElem h
  have hk := (List.getElem?_eq_some_iff.1 h).1
  have h0 := (Family.cutTime_succ_mem hv hk).1
  obtain ⟨x, ℓ', e0, -⟩ := event_path hv y h rfl
  have h1 : (eventLog r y i)[0]? = some (acEntry (.duty (.tick (evtTime r i))) (r.2.ownKey y) (withInput (Reads.atCut r y i).node x : NodeSt ep (Model.pubOf r.1) (card_pos y)) (evtTime r i) .tick) := by rw [e0]; rfl
  rcases j with _ | j
  · obtain rfl := Option.some.inj (h1.symm.trans he)
    cases hl
    exact absurd rfl hc
  · refine ((event_steps hv y fun u hu => ?_).call_next h0 (fine_atCut hv y i h0 fun _ hi _ => evtTime_mono hv hi.le hk) h1 rfl (Nat.succ_pos j) he hl).2 ?_
    · rw [h] at hu; cases hu
    · exact tick_votes (sp := paramsOf r y) (withInput (Reads.atCut r y i).node x : NodeSt ep (Model.pubOf r.1) (card_pos y)).ac _ hj ht
end Run

end Consensus.Layers.Slots.EpbsRun
end
