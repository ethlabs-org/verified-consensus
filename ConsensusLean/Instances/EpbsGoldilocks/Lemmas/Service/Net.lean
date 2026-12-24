module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnCarriedRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Accepted
import Mathlib.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

/-! # Sends, releases and their times

What a run's events say of the network service: an honest send or admission is at a tick or
delivery (`released_of_sendOrAdmit`), a release is signed by its releaser or unsigned
(`release_signer`), and no delivery of an honestly released signed object has a carried part of a
future slot (`not_futureSlot_of_released`), so the recipient processes it. -/

namespace Consensus.EpbsGoldilocks

open Family Wire

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

theorem honestAt_of_le {r : (epbsSystem ep V).Run} {y : V} {t u : Time} (hu : u ≤ t)
    (h : r.2.point.HonestAt y t) : r.2.point.HonestAt y u :=
  fun hf => h (r.2.faultyAt_mono hu hf)

section Times

variable {r : (epbsSystem ep V).Run}

theorem evtTime_nonneg (hv : (epbsSystem ep V).Valid r) (k : Nat) : 0 ≤ evtTime r k := by
  unfold evtTime
  simp only [Model.Run.cutTime]
  split
  · rename_i e he
    exact (hv.in_horizon e (List.mem_of_getElem? he)).1
  · exact le_refl 0

theorem lt_of_evtTime_lt (hv : (epbsSystem ep V).Valid r) {k k' : Nat}
    (hk' : k' < r.2.events.length) (h : evtTime r k' < evtTime r k) : k' < k := by
  by_contra hc
  exact absurd (evtTime_mono hv (Nat.le_of_not_lt hc) hk') (not_le.mpr h)

end Times

/-- Partial synchrony of a Healthy run, on the run's own log. -/
theorem psync_of_healthy {r : (epbsSystem ep V).Run} {g : Time} (hh : HealthyFor r g) :
    r.2.log.PSync r.2.point g :=
  (Model.sysOf_delivers_iff (O := epbsSchema) (F := epbsFamily ep) r.2 _ _).mp hh.sync

/-- An honest send or admission is at a tick or delivery of the node: a restart's only call is
the restart call, which emits nothing. -/
theorem released_of_sendOrAdmit {r : (epbsSystem ep V).Run} {x : V} {i : Nat}
    {m : Message (Fintype.card V)} (hs : SendOrAdmitAt r x i m) :
    r.2.SendsAt x i (evtTime r i) := by
  obtain ⟨-, -, e, he, ℓ, hc, hcase⟩ := hs
  unfold eventLog at he
  cases hev : r.2.events[i]? with
  | none => rw [hev] at he; cases he
  | some ev =>
    rw [hev] at he
    have ht : evtTime r i = ev.time := evtTime_of_getElem hev
    cases ev with
    | tick v t =>
      dsimp only at he
      split_ifs at he with hxv
      · subst hxv; rw [ht]; exact Or.inl hev
      · cases he
    | deliver v o t =>
      dsimp only at he
      split_ifs at he with hxv
      · subst hxv; rw [ht]; exact Or.inr ⟨o, hev⟩
      · cases he
    | restart v t =>
      dsimp only at he
      split_ifs at he with hxv
      · exfalso
        simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart, List.map_cons,
          List.map_nil, List.mem_singleton] at he
        subst he
        cases hc
        rcases hcase with ⟨em, hem, -⟩ | ⟨hne, -⟩
        · simp only [Goldilocks.ACInterface.step, epbsAC] at hem
          exact List.not_mem_nil hem
        · exact hne rfl
      · cases he

/-- A released object is signed by its releaser or unsigned (gossip). -/
theorem release_signer {r : (epbsSystem ep V).Run} {y : V} {k : Nat} {t : Time}
    (hs : r.2.SendsAt y k t) {O : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hO : O ∈ r.2.releasesAt k) : O.signer? = none ∨ O.signer? = some (r.2.ownKey y) := by
  rcases hs with he | ⟨o, he⟩ <;> simp only [Model.Run.releasesAt, he] at hO
  · exact r.2.tick_signer _ y t hO
  · exact r.2.deliver_signer _ y o t hO

theorem sendsAt_time {r : (epbsSystem ep V).Run} {y : V} {k : Nat} {t : Time}
    (hs : r.2.SendsAt y k t) : evtTime r k = t ∧ k < r.2.events.length := by
  rcases hs with he | ⟨o, he⟩ <;>
    exact ⟨by rw [evtTime_of_getElem he]; rfl, (List.getElem?_eq_some_iff.mp he).1⟩

/-- A node's key at every cut is its own key. -/
theorem atCut_key (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    (Reads.atCut r y k).key = r.2.ownKey y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold Reads.atCut at ih ⊢
    cases he : r.2.events[k]? with
    | none =>
      have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
        simp [Model.Run.stateBefore, List.take_add_one, he]
      rw [hw]; exact ih
    | some e =>
      rw [r.2.stateBefore_succ he]
      cases e with
      | tick v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          cases hw : r.1.awake y t
          · rw [r.2.tick_of_asleep _ y t hw]; exact ih
          · rw [r.2.tick_of_awake _ y t hw]
            exact ((releaseAll_key r.2 _ _ _).trans (runDuties_key r.2 y _ _)).trans ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | deliver v o t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          rw [r.2.deliver_eq _ y o t]
          exact ((releaseAll_key r.2 _ _ _).trans (runDuties_key r.2 y _ _)).trans ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | restart v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih

/-- A carried part, or the object itself, of a release by honest `x` at event `j` is not of a
future slot at the release: it is in `x`'s `seen` after the event or signed by `x`. -/
theorem not_futureSlot_at_release {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {x : V} {j : Nat} {t : Time}
    (hx : r.2.point.HonestAt x t) (hs : r.2.SendsAt x j t)
    {O : (Model.protoOf (epbsFamily ep) r.1).Object} (hO : O ∈ r.2.releasesAt j)
    (hsig : O.signer? = some (r.2.ownKey x)) {o : Object (Fintype.card V)}
    (ho : o ∈ O.carried ∨ o = O) :
    ¬ futureSlot {Reads.atCut r x j with time := t} o := by
  have hkx : r.2.key (r.2.ownKey x) = x := r.2.key.apply_symm_apply x
  have hxk : r.2.key (r.2.ownKey x) ∉ r.2.faultyAt t := by
    rw [hkx]; exact hx
  have own : ∀ o' ∈ O.parts, o'.signer? = some (r.2.ownKey x) →
      ¬ futureSlot {Reads.atCut r x j with time := t} o' := by
    intro o' ho' hs'
    rcases ha : o'.auth with ⟨k, ro⟩ | _
    · have hk : k = r.2.ownKey x := by
        simp only [Model.Obj.signer?, ha, Option.some.injEq] at hs'; exact hs'
      subst hk
      exact Family.released_signed_parts_now hv x j t O hx hs hO _ ho' _ ro ha hxk
    · simp [Model.Obj.signer?, ha] at hs'
  rcases ho with ho | ho
  · rcases (owned_iff _ _).mp (carried_seen_of_release hv hs hO o ho) with h | h
    · have := Family.seen_not_future hv x (j + 1) o h
      refine Family.not_future_mono this ?_
      rw [atCut_time_of_sends hv hs]
    · exact own o (Model.Obj.Contains.step ho (Model.Obj.Contains.refl o))
        (h.trans (congrArg some (atCut_key r x (j + 1))))
  · subst ho
    exact own o (Model.Obj.Contains.refl o) hsig

/-- **A carried part, or the object itself, of an honestly released signed object is not of a
future slot at any delivery.** Before the honest release, `Valid.unforgeable` gives an earlier
honest release by the signer (honest at every earlier time); at or after it, the release itself;
either is not of a later slot than the delivery (`not_futureSlot_at_release`). -/
theorem not_futureSlot_of_released {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {x : V} {i : Nat} {τ : Time}
    (hx : r.2.point.HonestAt x τ) (hsend : r.2.SendsAt x i τ)
    {O : (Model.protoOf (epbsFamily ep) r.1).Object} (hO : O ∈ r.2.releasesAt i)
    (hsig : O.signer? = some (r.2.ownKey x)) {o : Object (Fintype.card V)}
    (ho : o ∈ O.carried ∨ o = O)
    {y : V} {k : Nat} {t : Time} (he : r.2.events[k]? = some (.deliver y O t)) :
    ¬ futureSlot {Reads.atCut r y k with time := t} o := by
  by_cases hτt : τ ≤ t
  · exact Family.not_future_mono (not_futureSlot_at_release hv hx hsend hO hsig ho) hτt
  · have hxt : r.2.point.HonestAt x t := honestAt_of_le (le_of_lt (not_le.mp hτt)) hx
    have hsg : r.2.signerOf O = some x := by
      simp only [Model.Run.signerOf, hsig, Option.map_some]
      exact congrArg some (r.2.key.apply_symm_apply x)
    obtain ⟨j, t', hjk, hs', hO'⟩ :=
      hv.unforgeable k y O t he O (Model.Obj.Contains.refl O) x hsg hxt
    have ht' : t' ≤ t := by
      have h1 := (sendsAt_time hs').1
      have h2 : evtTime r k = t := evtTime_of_getElem he
      rw [← h1, ← h2]
      exact evtTime_mono hv hjk.le (List.getElem?_eq_some_iff.mp he).1
    exact Family.not_future_mono (not_futureSlot_at_release hv
      (honestAt_of_le ht' hxt) hs' hO' hsig ho) ht'

end Consensus.EpbsGoldilocks

end
