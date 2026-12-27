module
public import ConsensusLeanTest.Layers.Slots.EpbsMoments
public import ConsensusLeanTest.Layers.Slots.EpbsProposals
public import ConsensusLeanTest.Layers.Slots.EpbsStock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The results that an ePBS node saves in a run

A node saves the result of slot `n` when it counts this slot: at the tick 2 delays into slot
`n + 1`, if it was up since the start of slot `n`. No other call writes a result. So before this
tick there is none (`saved_early`), and after it the result stays (`saved_late`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog

section Step
variable {sp : Goldilocks.AC.ACParams} {t : Time} {k : Fin sp.n}

private theorem receive_saved (A : State sp.n) (m : Message sp.n) : (AC.receive sp A t m).saved = A.saved := by
  obtain ⟨hs, ps, os, es, pl, e, -⟩ := AC.receive_eq sp A t m
  rw [e]

private theorem tryHead_saved (A : State sp.n) (Φ : Frame sp.n) : (AC.tryHead sp A Φ t k).1.saved = A.saved := by
  refine AC.tryHead_ind sp (Q := fun R => R.1.saved = A.saved) rfl (fun _ _ _ _ => rfl) fun _ lk q b _ _ _ _ _ => ?_
  obtain ⟨l1, l2, qs, e, -⟩ := AC.optimistic_eq sp (AC.receive sp { A with locks := lk, voted := sp.slot t, tallies := { q with emittedHead := some b } :: A.tallies } t (.head b)) Φ t
  obtain ⟨hs, ps, os, es, pl, e', -⟩ := AC.receive_eq sp { A with locks := lk, voted := sp.slot t, tallies := { q with emittedHead := some b } :: A.tallies } t (.head b)
  rw [e, e']

/-- **Only a tick writes a result.** -/
theorem step_saved (A : State sp.n) (Φ : Frame sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .tick) : ((epbsAC sp).step k A Φ t c).1.saved = A.saved := by
  classical
  have call : ∀ (U : State sp.n) Φ, (AC.tryHead sp (AC.optimistic sp U Φ t) Φ t k).1.saved = U.saved := fun U Φ => by
    obtain ⟨l1, l2, qs, e, -⟩ := AC.optimistic_eq sp U Φ t
    exact (tryHead_saved _ Φ).trans (by rw [e])
  cases c with
  | tick => exact absurd rfl hc
  | proposal =>
    obtain ⟨qs, e, -⟩ := AC.proposal_eq sp (A := eraseState A) (Φ := eraseFrame Φ) (t := t)
    change (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.saved = _
    rw [e]; rfl
  | toFG | restart => rfl
  | message m =>
    obtain ⟨hs, ps, os, es, pl, e, -⟩ := AC.receive_eq sp (eraseState A) t m
    refine (call (AC.receive sp (eraseState A) t m) _).trans ?_
    rw [e]; rfl
  | block B => exact (call _ _).trans (by split <;> rfl)

theorem regular_saved (A : State sp.n) (Φ : Frame sp.n) (n : Nat) : (AC.regular sp A Φ t n).saved = Function.update A.saved (n : Int) (Confirmation.getConfirmation Φ n (EpbsRules.counts sp A Φ n)) := by
  classical
  unfold AC.regular AC.record
  dsimp only
  split
  · rfl
  · split_ifs <;> rfl

open Classical in
/-- **What the tick writes.** -/
theorem tick_saved (A : State sp.n) (Φ : Frame sp.n) : (AC.tick sp A Φ t k).1.saved =
    if AC.joined sp A t ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ ∧ sp.slot t ≠ 0 then
      Function.update A.saved ((sp.slot t - 1 : Nat) : Int) (Confirmation.getConfirmation Φ (sp.slot t - 1) (EpbsRules.counts sp A Φ (sp.slot t - 1))) else A.saved := by
  unfold AC.tick
  dsimp only
  by_cases hj : AC.joined sp A t
  swap
  · rw [ite_eq_left hj, ite_eq_right fun h => hj h.1]
  rw [ite_eq_right (not_not.2 hj)]
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  by_cases h1 : t = sp.ts (sp.slot t) + sp.Δ
  · rw [ite_eq_left h1, ite_eq_right fun h => absurd (h1.symm.trans h.2.1) (by linarith)]
    exact tryHead_saved A Φ
  rw [ite_eq_right h1]
  by_cases h2 : t = sp.ts (sp.slot t) + 2 * sp.Δ
  swap
  · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2.1]
  rw [ite_eq_left h2]
  have hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).saved = if AC.joined sp A t ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ ∧ sp.slot t ≠ 0 then
      Function.update A.saved ((sp.slot t - 1 : Nat) : Int) (Confirmation.getConfirmation Φ (sp.slot t - 1) (EpbsRules.counts sp A Φ (sp.slot t - 1))) else A.saved := by
    by_cases h3 : sp.slot t = 0
    · rw [ite_eq_left h3, ite_eq_right fun h => h.2.2 h3]
    · rw [ite_eq_right h3, ite_eq_left ⟨hj, h2, h3⟩, regular_saved]
  rw [← hU]
  generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
  split
  · exact receive_saved _ _
  · rfl
end Step

section
variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n} {k : Fin p.n} {t : Time} {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))} {may : (epbsAC (clock ep p hn)).Call → Prop}

/-- What a node saved, read as numbers of slots to nodes. -/
@[expose] def savedOf (N : NodeSt ep p hn) : Int → Option Node := (N.ac : State p.n).saved

theorem Move.saved (hm : ¬ may .tick) (s : Move may k t N ℓ N') : savedOf N' = savedOf N ∧ ∀ (i : Nat) (e : LogEntry (clock ep p hn)), ℓ[i]? = some e → (e.acPre : State p.n).saved = savedOf N := by
  have one : ∀ {x e : LogEntry (clock ep p hn)} {i : Nat}, [x][i]? = some e → e = x := fun h => List.mem_singleton.1 (List.mem_of_getElem? h)
  cases s with
  | quiet A hA =>
    obtain ⟨i, x, rfl⟩ := hA
    exact ⟨rfl, fun i e hi => by cases i <;> cases hi⟩
  | record | attestation | refused => exact ⟨rfl, fun i e hi => by rw [one hi]; rfl⟩
  | block g B fg hB hs hf =>
    refine ⟨step_saved (sp := clock ep p hn) (listed N.ac B) _ (.block B) nofun, fun i e hi => ?_⟩
    rcases (by simpa using List.mem_of_getElem? hi : e = _ ∨ e = _) with rfl | rfl <;> rfl
  | call g c hb hc => exact ⟨step_saved (sp := clock ep p hn) N.ac _ c fun e => hm (e ▸ hc), fun i e hi => by rw [one hi]; rfl⟩

theorem Path.saved (hm : ¬ may .tick) (s : Path may k t N ℓ N') : savedOf N' = savedOf N := by
  induction s with
  | refl => rfl
  | tail _ m ih => exact (m.saved hm).1.trans ih

theorem Path.saved_call (hm : ¬ may .tick) (s : Path may k t N ℓ N') {j : Nat} {e : LogEntry (clock ep p hn)} (he : ℓ[j]? = some e) : (e.acPre : State p.n).saved = savedOf N := by
  obtain ⟨ℓ₁, N₁, m, N₂, ℓ₂, i, p1, mv, p2, rfl, rfl, hi⟩ := s.split he
  exact ((mv.saved hm).2 i e hi).trans (p1.saved hm)
end

/-! ## In a run -/

section Run
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- What node `y` has saved at a cut. -/
@[expose] noncomputable def savedAt (r : (epbsSystem ep V).Run) (y : V) (i : Nat) : Int → Option Node := ((Reads.atCut r y i).node.ac : State (Fintype.card V)).saved

/-- In an event that is no tick of the node, no result is written. -/
theorem event_saved (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} (h : ∀ t, r.2.events[k]? ≠ some (.tick y t)) :
    savedAt r y (k + 1) = savedAt r y k ∧ ∀ (j : Nat) e, (eventLog r y k)[j]? = some e → (e.acPre : State (Fintype.card V)).saved = savedAt r y k := by
  by_cases hy : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = y
  swap
  · have e := event_other (r := r) (y := y) (i := k) fun ev he h => hy ⟨ev, he, h⟩
    refine ⟨congrArg (fun L : Family.Local ep (Model.pubOf r.1) => (L.node.ac : State (Fintype.card V)).saved) e.2, fun j x hx => ?_⟩
    rw [e.1] at hx; cases hx
  obtain ⟨ev, he, hy⟩ := hy
  have p := event_path hv y he hy
  cases ev with
  | tick w t => obtain rfl : w = y := hy; exact (h t he).elim
  | deliver w o t => exact ⟨p.saved fun h => h.2 rfl, fun j e hj => p.saved_call (fun h => h.2 rfl) hj⟩
  | restart w t =>
    obtain ⟨e0, e1⟩ := p
    refine ⟨(congrArg (fun M : NodeSt ep (Model.pubOf r.1) (card_pos y) => (M.ac : State (Fintype.card V)).saved) e1).trans rfl, fun j e hj => ?_⟩
    rw [e0] at hj
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hj)
    rfl

open Classical in
/-- **In a tick of the node** the first call writes the result, and later calls find it. -/
theorem tick_event_saved (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} {t : Time} (he : r.2.events[k]? = some (.tick y t)) :
    let sp := paramsOf r y
    let N : NodeSt ep (Model.pubOf r.1) (card_pos y) := (Reads.atCut r y k).node
    let S : Int → Option Node := if AC.joined sp N.ac t ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ ∧ sp.slot t ≠ 0 then
      Function.update (savedAt r y k) ((sp.slot t - 1 : Nat) : Int) (Confirmation.getConfirmation N.fg.toFrame (sp.slot t - 1) (EpbsRules.counts sp N.ac N.fg.toFrame (sp.slot t - 1))) else savedAt r y k
    savedAt r y (k + 1) = S ∧ ∀ (j : Nat) e, (eventLog r y k)[j]? = some e → (e.acPre : State (Fintype.card V)).saved = if j = 0 then savedAt r y k else S := by
  intro sp N S
  have hk := (List.getElem?_eq_some_iff.1 he).1
  obtain rfl : evtTime r k = t := evtTime_of_getElem he
  have h0 := (Family.cutTime_succ_mem hv hk).1
  have hf := fine_atCut hv y k h0 fun _ hi _ => evtTime_mono hv hi.le hk
  obtain ⟨x, ℓ, e0, p⟩ := event_path hv y he rfl
  have hf' : Fine (sp := sp) (evtTime r k) (withInput N x).ac N.fg := hf.quiet ⟨_, x, rfl⟩ fun _ h => h
  have first : savedOf (Goldilocks.Node.acCall (r.2.ownKey y) (withInput N x) (evtTime r k) .tick).1 = S := by
    have h := tick_saved (sp := sp) (t := evtTime r k) (k := r.2.ownKey y) (eraseState (withInput N x).ac) (eraseFrame N.fg.toFrame)
    refine Eq.trans h ?_
    rw [show eraseState (n := sp.n) (withInput N x).ac = (withInput N x).ac from hf'.erased, show eraseFrame N.fg.toFrame = N.fg.toFrame from hf.frame]
    rfl
  refine ⟨(p.saved fun h => h.2 rfl).trans first, fun j e hj => ?_⟩
  rw [e0] at hj
  rcases j with _ | j
  · obtain rfl := Option.some.inj hj
    exact (ite_eq_left rfl).symm
  · exact ((p.saved_call (fun h => h.2 rfl) (j := j) hj).trans first).trans (ite_eq_right (Nat.succ_ne_zero j)).symm
/-- The time at which slot `j` is counted, `6` delays after its start. -/
private theorem count_time {y : V} {t : Time} {j : Nat} (h1 : t = (paramsOf r y).ts ((paramsOf r y).slot t) + 2 * (paramsOf r y).Δ) (h2 : (paramsOf r y).slot t = j + 1) : t = time r (4 * j + 6) := by
  rw [h2] at h1
  rw [h1]
  change 4 * r.1.ΔAC * ((j + 1 : Nat) : Int) + 2 * r.1.ΔAC = ((4 * j + 6 : Nat) : Int) * r.1.ΔAC
  push_cast; ring

/-- **Only the count of slot `j` writes its result.** -/
theorem saved_step (hv : (epbsSystem ep V).Valid r) {y : V} {k j : Nat} (h : r.2.events[k]? ≠ some (.tick y (time r (4 * j + 6)))) :
    savedAt r y (k + 1) j = savedAt r y k j ∧ ∀ (l : Nat) e, (eventLog r y k)[l]? = some e → (e.acPre : State (Fintype.card V)).saved j = savedAt r y k j := by
  classical
  by_cases ht : ∃ t, r.2.events[k]? = some (.tick y t)
  swap
  · obtain ⟨h1, h2⟩ := event_saved hv fun t e => ht ⟨t, e⟩
    exact ⟨congrFun h1 j, fun l e he => congrFun (h2 l e he) j⟩
  obtain ⟨t, he⟩ := ht
  obtain ⟨h1, h2⟩ := tick_event_saved hv he
  have key : (if AC.joined (paramsOf r y) (Reads.atCut r y k).node.ac t ∧ t = (paramsOf r y).ts ((paramsOf r y).slot t) + 2 * (paramsOf r y).Δ ∧ (paramsOf r y).slot t ≠ 0 then
      Function.update (savedAt r y k) (((paramsOf r y).slot t - 1 : Nat) : Int) (Confirmation.getConfirmation (Reads.atCut r y k).node.fg.toFrame ((paramsOf r y).slot t - 1) (EpbsRules.counts (paramsOf r y) (Reads.atCut r y k).node.ac (Reads.atCut r y k).node.fg.toFrame ((paramsOf r y).slot t - 1))) else savedAt r y k) (j : Int) = savedAt r y k j := by
    split
    · rename_i hc
      refine Function.update_of_ne (fun e => h ?_) ..
      have e : (paramsOf r y).slot t = j + 1 := by have := hc.2.2; omega
      rw [he, count_time hc.2.1 e]
    · rfl
  refine ⟨(congrFun h1 j).trans key, fun l e hl => (congrFun (h2 l e hl) j).trans ?_⟩
  by_cases hl0 : l = 0
  · rw [ite_eq_left hl0]
  · rw [ite_eq_right hl0]; exact key

/-- **The result stays** once the slot is counted, and there is none before. -/
theorem saved_late (hv : (epbsSystem ep V).Valid r) {y : V} {i i' j : Nat} (hi : i ≤ i') (h : ∀ k, i ≤ k → k < i' → r.2.events[k]? ≠ some (.tick y (time r (4 * j + 6)))) : savedAt r y i' j = savedAt r y i j := by
  induction i', hi using Nat.le_induction with
  | base => rfl
  | succ i' hi ih => exact (saved_step hv (h i' hi (Nat.lt_succ_self i'))).1.trans (ih fun k a b => h k a (b.trans (Nat.lt_succ_self i')))

theorem saved_early (hv : (epbsSystem ep V).Valid r) {y : V} {i j : Nat} (h : ∀ k < i, r.2.events[k]? ≠ some (.tick y (time r (4 * j + 6)))) : savedAt r y i j = none :=
  (saved_late hv (Nat.zero_le i) fun k _ => h k).trans rfl

/-- There is no result for a time before slot 0. -/
theorem saved_neg (hv : (epbsSystem ep V).Valid r) (y : V) {z : Int} (hz : z < 0) : ∀ i, savedAt r y i z = none ∧ ∀ (l : Nat) e, (eventLog r y i)[l]? = some e → (e.acPre : State (Fintype.card V)).saved z = none := by
  classical
  have step : ∀ i, savedAt r y (i + 1) z = savedAt r y i z ∧ ∀ (l : Nat) e, (eventLog r y i)[l]? = some e → (e.acPre : State (Fintype.card V)).saved z = savedAt r y i z := by
    intro i
    by_cases ht : ∃ t, r.2.events[i]? = some (.tick y t)
    swap
    · obtain ⟨h1, h2⟩ := event_saved hv fun t e => ht ⟨t, e⟩
      exact ⟨congrFun h1 z, fun l e he => congrFun (h2 l e he) z⟩
    obtain ⟨t, he⟩ := ht
    obtain ⟨h1, h2⟩ := tick_event_saved hv he
    have key : ∀ (c : Prop) [Decidable c] (n : Nat) (x : Option Node), (if c then Function.update (savedAt r y i) (n : Int) x else savedAt r y i) z = savedAt r y i z := by
      intro c _ n x
      split
      · exact Function.update_of_ne (by omega) ..
      · rfl
    refine ⟨(congrFun h1 z).trans (key ..), fun l e hl => (congrFun (h2 l e hl) z).trans ?_⟩
    by_cases hl0 : l = 0
    · rw [ite_eq_left hl0]
    · rw [ite_eq_right hl0]; exact key ..
  have all : ∀ i, savedAt r y i z = none := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => exact (step i).1.trans ih
  exact fun i => ⟨all i, fun l e hl => ((step i).2 l e hl).trans (all i)⟩

/-- **A saved result is on a block that the node has.** -/
theorem saved_in (hv : (epbsSystem ep V).Valid r) (y : V) {i j : Nat} {x : Node} (h : savedAt r y i j = some x) : ∃ A ∈ (Reads.atCut r y i).node.fg.tree, A.root = x.root := by
  classical
  induction i with
  | zero => cases h
  | succ i ih =>
    by_cases hi : i < r.2.events.length
    swap
    · rw [(saved_step hv (y := y) (k := i) (j := j) fun e => hi (List.getElem?_eq_some_iff.1 e).1).1] at h
      obtain ⟨A, hA, e⟩ := ih h
      rw [(event_other (r := r) (y := y) (i := i) fun ev he => absurd (List.getElem?_eq_some_iff.1 he).1 hi).2]
      exact ⟨A, hA, e⟩
    have grow := store_tree_mono_atCut r y hi
    by_cases he : r.2.events[i]? = some (.tick y (time r (4 * j + 6)))
    · rw [(tick_event_saved hv he).1] at h
      split at h
      · by_cases e : ((((paramsOf r y).slot (time r (4 * j + 6)) - 1 : Nat) : Int) = j)
        · rw [← e, Function.update_self] at h
          obtain ⟨⟨⟨B, hB, -, e, -⟩, -⟩, -⟩ := Confirmation.deepest_spec h
          exact ⟨B, grow hB.1, e⟩
        · rw [Function.update_of_ne (Ne.symm e)] at h
          obtain ⟨A, hA, e⟩ := ih h
          exact ⟨A, grow hA, e⟩
      · obtain ⟨A, hA, e⟩ := ih h
        exact ⟨A, grow hA, e⟩
    · rw [(saved_step hv he).1] at h
      obtain ⟨A, hA, e⟩ := ih h
      exact ⟨A, grow hA, e⟩

/-- **The results of the level** are those that the node has, once it has counted the slot. -/
theorem result_eq (hv : (epbsSystem ep V).Valid r) [Nonempty V] [Ordered r] (c W η : Time) {v : V} {i j : Nat} (hi : i ≤ r.2.events.length)
    (h : ∀ k, i ≤ k → r.2.events[k]? ≠ some (.tick v (time r (4 * j + 6)))) : (run r c W η).result v j = (savedAt r v i j).map (spot r) :=
  congrArg (Option.map (spot r)) (saved_late hv hi fun k a _ => h k a)
end Run

end Consensus.Layers.Slots.EpbsRun
end
