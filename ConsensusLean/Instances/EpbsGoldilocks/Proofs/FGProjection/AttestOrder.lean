module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # The tick order of the ePBS run trace before an `attest` call

Before every event, a node's output queue holds only AC messages, and its delivery queue is empty
when its `.receive` duty runs (every delivery processes the queue at once) (`runQueues`). So the
FG calls of a tick before its `attest` call are the admissions of the node's own proposal of the
tick's slot (`Calls.tickCalls_split`). Events at the same time come restarts first, then ticks,
then deliveries, and a node ticks once at a time, so every call of the node before its `attest`
call at the same time is such an admission (`fg_attest_order`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)

/-- An event occurs at one index of a valid run. -/
theorem event_index_unique (hv : rho.ExecutionValid) {a b : Nat} {ev : Event V (Pr ep E).Object}
    (ha : rho.events[a]? = some ev) (hb : rho.events[b]? = some ev) : a = b := by
  obtain ⟨hal, ha⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hbl, hb⟩ := List.getElem?_eq_some_iff.mp hb
  exact (List.Nodup.getElem_inj_iff hv.nodup).mp (ha.trans hb.symm)

/-- **The event call behind a projected FG call**: call `i` of the projected trace is call `k` of
an event of its node, at the event's time. -/
theorem projected_call {y : Fin (Fintype.card V)} {i : Nat}
    {ℓ : FGLabel (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload}
    (h : (runTrace rho hn).projFG.CallAt y i ℓ) :
    ∃ e k ev, (cuts rho hn)[i]? = some (e, k, ℓ) ∧ rho.events[e]? = some ev ∧
      rho.ownKey ev.node = y ∧ i = offs rho hn e + k ∧ (calls rho hn e)[k]? = some ℓ ∧
      (runTrace rho hn).projFG.time i = ev.time := by
  obtain ⟨hy, hl⟩ := h
  rcases hc : (cuts rho hn)[i]? with _ | ⟨e, k, ℓ'⟩
  · simp [RunTrace.projFG, label_none hc] at hl
  obtain ⟨he, hk, hi, hℓ⟩ := cuts_inv rho hn hc
  simp only [RunTrace.projFG, label_of hc, Option.bind_some, RunTrace.fgLabel] at hl
  obtain rfl : ℓ' = ℓ := Option.some.inj hl
  have hev := List.getElem?_eq_getElem he
  exact ⟨e, k, _, rfl, hev, by rw [← evNode_of rho hn hev, ← node_of hc]; exact hy, hi,
    List.getElem?_eq_some_iff.mpr ⟨hk, hℓ.symm⟩, (time_of hc).trans (evTime_of hev)⟩

/-- **A node's tick makes its first calls of that time**: an earlier event of the node at the same
time is a restart, which makes none. -/
theorem no_call_before_tick (hv : rho.ExecutionValid) {e e' : Nat} {u : V} {t : Time}
    {ev : Event V (Pr ep E).Object} (he : rho.events[e]? = some (.tick u t))
    (he' : rho.events[e']? = some ev) (hlt : e' < e) (hu : ev.node = u) (ht : ev.time = t) :
    calls rho hn e' = [] := by
  obtain ⟨hl, hge⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hl', hge'⟩ := List.getElem?_eq_some_iff.mp he'
  have hk := List.pairwise_iff_getElem.mp hv.sorted e' e hl' hl hlt
  rw [hge, hge'] at hk
  cases ev with
  | deliver w o t' =>
    rcases hk with h | ⟨-, h⟩
    · exact absurd ht (ne_of_lt h)
    · simp [Event.phase] at h
  | restart w t' => rw [calls_of rho hn he', eventCalls_restart]
  | tick w t' =>
    change w = u at hu
    change t' = t at ht
    subst hu ht
    exact absurd (event_index_unique rho hv he' he) hlt.ne

/-- **The tick order before `attest`.** Every call of a node before its `attest` call at the
same time accepts or rejects the node's own proposal of that time's slot. -/
theorem fg_attest_order (hv : rho.ExecutionValid) (y : Fin (Fintype.card V)) (j : Nat)
    (src : NodeBlock (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload)
    (signed : Option (FG.Att (sp ep E hn).toParams.n))
    (hj : (runTrace rho hn).projFG.CallAt y j (.attest src signed)) (i : Nat)
    (ℓ : FGLabel (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload) (hij : i < j)
    (hi : (runTrace rho hn).projFG.CallAt y i ℓ)
    (ht : (runTrace rho hn).projFG.time i = (runTrace rho hn).projFG.time j) :
    ∃ B acc, ℓ = .block B acc ∧ B.proposer = y ∧
      (sp ep E hn).toParams.slotTime B.slot = (runTrace rho hn).projFG.time j := by
  obtain ⟨e, k, ev, hc, hev, hnode, hjc, hq, htime⟩ := projected_call rho hn hj
  obtain ⟨e', k', ev', hc', hev', hnode', hic, hq', htime'⟩ := projected_call rho hn hi
  have hsame : ev'.node = ev.node := rho.key.symm.injective (hnode'.trans hnode.symm)
  rw [htime]
  rw [htime', htime] at ht
  have hee : e' ≤ e := cut_event_mono rho hn hij.le hc' hc
  -- the `attest` call is a call of a tick
  have hmem : FGLabel.attest src signed ∈ calls rho hn e := List.mem_of_getElem? hq
  rw [calls_of rho hn hev] at hmem hq
  cases ev with
  | deliver u o t =>
    exfalso
    rw [eventCalls_deliver] at hmem
    exact noAttest_iff.mp (deliverCalls_noAttest rho hn _ u o t) src signed hmem
  | restart u t =>
    exfalso
    rw [eventCalls_restart] at hmem
    cases hmem
  | tick u t =>
    simp only [Event.node, Event.time] at hnode hsame htime ht ⊢
    obtain ⟨hO, hI⟩ := (queues_iff rho).mp (runQueues rho e u)
    obtain ⟨X, Z, W, hXZW, hX, hZ, hW⟩ := tickCalls_split rho hn (rho.stateBefore e u) u t hO
      (fun t' hs => hI hs)
    rw [eventCalls_tick, hXZW, List.append_assoc] at hq
    -- the position of the `attest` call is at least `X.length`
    have hkX : X.length ≤ k := by
      by_contra hlt
      push Not at hlt
      rw [List.getElem?_append_left hlt] at hq
      obtain ⟨B, acc, hB, -⟩ := (ownBlocks_iff hn).mp hX _ (List.mem_of_getElem? hq)
      cases hB
    have hkZ : k < X.length + Z.length := by
      by_contra hge
      push Not at hge
      rw [← List.append_assoc, List.getElem?_append_right (by simp; omega)] at hq
      exact noAttest_iff.mp hW src signed (List.mem_of_getElem? hq)
    rcases Nat.lt_or_eq_of_le hee with hlt | rfl
    · rw [no_call_before_tick rho hn hv hev hev' hlt hsame ht] at hq'
      cases hq'
    · -- the same tick: a call before the `attest` call is one of `X`
      have hk'X : k' < X.length := by omega
      rw [calls_of rho hn hev, eventCalls_tick, hXZW, List.append_assoc,
        List.getElem?_append_left hk'X] at hq'
      obtain ⟨B, acc, hB, hp, hs⟩ := (ownBlocks_iff hn).mp hX _ (List.mem_of_getElem? hq')
      subst hB
      exact ⟨B, acc, rfl, hp.trans hnode, hs⟩

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end
