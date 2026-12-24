module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Regular
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Tick
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # The regular update tick in the run

A node's tick at `t_m + 6Δ = t_{m+1} + 2Δ` logs, as its first call, the AC tick that runs the
regular update of slot `m`; no later call of the event writes the record. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- The time of the regular update of slot `m`: `t_m + 6Δ = t_{m+1} + 2Δ`. -/
abbrev updateTime (r : (epbsSystem ep V).Run) (m : Nat) : Time := 4 * r.1.ΔAC * m + 6 * r.1.ΔAC

variable {r : (epbsSystem ep V).Run}

/-- The slot of an update time. -/
theorem slot_updateTime (L : Family.Local ep (Model.pubOf r.1)) (m : Nat) :
    (Family.params L).slot (updateTime r m) = m + 1 := by
  have hΔ := r.1.ΔAC_pos
  have h0 : 0 ≤ updateTime r m := by unfold updateTime; positivity
  have h := ProtocolBlocks.slot_eq (Family.params L) h0
  have hq : updateTime r m / (4 * (Family.params L).Δ) = (m + 1 : Nat) := by
    change (4 * r.1.ΔAC * m + 6 * r.1.ΔAC) / (4 * r.1.ΔAC) = _
    rw [show 4 * r.1.ΔAC * m + 6 * r.1.ΔAC = 2 * r.1.ΔAC + 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) by
      push_cast; ring]
    rw [Int.add_mul_ediv_left _ _ (by positivity : (4 * r.1.ΔAC) ≠ 0)]
    rw [Int.ediv_eq_zero_of_lt (by positivity) (by linarith), zero_add]
  rw [hq] at h
  exact_mod_cast h

/-- The time of a tick event. -/
theorem time_of_tick {k : Nat} {y : V} {d : Time} (hk : r.2.events[k]? = some (.tick y d)) :
    evtTime r k = d := by
  simp only [evtTime, Model.Run.cutTime, hk]
  rfl

/-- The duties at an update time: the tick first, then duties that neither tick nor receive at
another time. -/
private theorem duties_update (m : Nat) :
    ∃ rest, (protoOf (epbsFamily ep) r.1).duties (updateTime r m) = .tick (updateTime r m) :: rest ∧
      ∀ d ∈ rest, (∀ t, d ≠ .tick t) ∧ ∀ t, d = .receive t → t = updateTime r m := by
  classical
  let d := updateTime r m
  change ∃ rest, [Duty.tick d] ++
      (if d > 0 ∧ d % (4 * r.1.ΔAC) = 0 then [Duty.propose (d / (4 * r.1.ΔAC)).toNat] else []) ++
      (if d % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [Duty.offer ((d / (4 * r.1.ΔAC)).toNat + 1)]
        else []) ++ [.receive d, .release, .attest, .retry] = .tick d :: rest ∧ _
  refine ⟨_, rfl, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he <;> split at he <;>
      first | (obtain rfl := List.mem_singleton.mp he; exact ⟨nofun, nofun⟩) | cases he
  · rcases List.mem_cons.mp he with rfl | he
    · exact ⟨nofun, fun _ h => (Duty.receive.inj h).symm⟩
    repeat
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨nofun, nofun⟩
    cases he

/-- A node's own duties run under its key. -/
private theorem update_role (hv : (epbsSystem ep V).Valid r) (y : V) (d : Time) :
    r.2.ownKey y ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role (.tick d)) := by
  change r.2.ownKey y ∈ r.2.sel .localDuty
  rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
  exact Finset.mem_univ _

/-- The AC tick at the update time runs the regular update of slot `m`: it appends that update's
tally first and keeps its record. -/
private theorem regular_at_update (L : Family.Local ep (pubOf r.1)) {m : Nat}
    (A : State (Fintype.card V)) (Φ : Frame (Fintype.card V))
    (hj : AC.joined (Family.params L) A (updateTime r m)) :
    (∃ pre, (AC.tick (Family.params L) A Φ (updateTime r m) L.key).1.tallies =
        pre ++ AC.regularTally Φ A (updateTime r m) m :: A.tallies) ∧
      (AC.tick (Family.params L) A Φ (updateTime r m) L.key).1.latestConfirmed =
        (AC.regular (Family.params L) A Φ (updateTime r m) m).latestConfirmed := by
  have hslot := slot_updateTime L m
  have h := AC.tick_update (Φ := Φ) L.key hj r.1.ΔAC_pos (by
    rw [hslot]
    change 4 * r.1.ΔAC * m + 6 * r.1.ΔAC = 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC
    push_cast; ring) (by rw [hslot]; omega)
  rwa [hslot, Nat.add_sub_cancel] at h

/-- **The update tick's AC call is the first logged call of its event.** Its pre-state has the
node's pools at the cut, and it appends the regular tally of slot `m` of the node's votes. -/
private theorem update_first_call (hv : (epbsSystem ep V).Valid r) {y : V} {k m : Nat}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m)))
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m)) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    ∃ e ℓ, (eventLog r y k)[0]? = some e ∧ e.cut = .ac ℓ ∧ ℓ.frame.tree = Φ.tree ∧
      e.acPre.heads = L.node.ac.heads ∧ e.acPre.envelopes = L.node.ac.envelopes ∧
      AC.joined (Family.params L) e.acPre (evtTime r k) ∧
      ∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
        q.kind = .regular ∧ q.slot = m ∧ Confirmation.getConfirmation q.frame q.slot q.heads =
          Confirmation.getConfirmation (eraseFrame Φ) m
            (AC.regularView (eraseState L.node.ac) (eraseFrame Φ) m) := by
  classical
  let P := protoOf (epbsFamily ep) r.1
  let d := updateTime r m
  let nd := r.2.stateBefore k y
  let start : Model.Node P := ⟨P.clock nd.st d (mempool r.2.inbox y d), nd.seen⟩
  let L : Family.Local ep (pubOf r.1) := start.st
  have hawake : r.1.awake y d = true := hv.tick_awake y d (List.mem_of_getElem? hk)
  obtain ⟨rest, hds, -⟩ := duties_update (r := r) m
  let A' := eraseState L.node.ac
  let Φ' := eraseFrame (Goldilocks.Node.frame L.node)
  obtain ⟨⟨pre, htal⟩, -⟩ := regular_at_update L A' Φ' hjoin
  let r0 := Goldilocks.Node.acCall L.key L.node d .tick
  let e0 : LogEntry (Family.params L) := ⟨.duty (.tick d), r0.2, L.node.ac, r0.1.ac⟩
  obtain ⟨tail, htail⟩ : ∃ tail, eventLog r y k = e0 :: tail := by
    have h1 : eventLog r y k = (CallLog.tickLog r.2 nd y d).2 := by
      unfold eventLog
      rw [hk]
      simp
      rfl
    rw [h1]
    unfold CallLog.tickLog
    simp only [hawake, ↓reduceIte]
    unfold CallLog.runDutiesLog
    rw (config := {transparency := .default}) [hds, CallLog.foldLog_cons_log]
    unfold CallLog.dutyStepLog
    rw [ite_eq_left (update_role hv y d)]
    exact ⟨_, rfl⟩
  rw [htail]
  refine ⟨e0, _, rfl, rfl, by rfl, by rfl, by rfl, by rw [evtTime_of_getElem hk]; exact hjoin,
    AC.regularTally Φ' A' d m, ?_, AC.regularTally_kind _, AC.regularTally_slot _, ?_⟩
  swap
  · rw [AC.regularTally_frame, AC.regularTally_slot, AC.regularTally_heads, AC.regularView_eq,
      AC.regularView_eq]
    rfl
  change AC.regularTally Φ' A' d m ∈ (AC.tick (Family.params L) A' Φ' d L.key).1.tallies.take
    ((AC.tick (Family.params L) A' Φ' d L.key).1.tallies.length - A'.tallies.length)
  rw [htal, List.length_append, List.length_cons,
    show pre.length + (A'.tallies.length + 1) - A'.tallies.length = pre.length + 1 by omega]
  exact List.mem_iff_getElem.mpr ⟨pre.length, by simp, by simp [d]⟩

variable (r) in
/-- **The update tick's first logged call reads the slot-`m` HEADs of the pre-tick pool.** Its
pre-state is the node's AC state at the cut, and it consumes every HEAD of slot `m`. -/
theorem tick_consumes (hv : (epbsSystem ep V).Valid r) {y : V} {k m : Nat}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m)))
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m)) :
    ∃ e, (eventLog r y k)[0]? = some e ∧ e.acPre.heads = (Reads.atCut r y k).node.ac.heads ∧
      e.acPre.envelopes = (Reads.atCut r y k).node.ac.envelopes ∧
      (∀ a : HeadVote (Fintype.card V), a.slot = m → Consumes e (evtTime r k) (.head a)) ∧
      ∀ P : Envelope (Fintype.card V),
        (∃ B ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, P.Binds B id) →
        Consumes e (evtTime r k) (.envelope P) := by
  obtain ⟨e, ℓ, he, hℓ, hf, hh, henv, hj, q, hq, -, hs, -⟩ := update_first_call hv hk hjoin
  exact ⟨e, he, hh, henv, fun a ha => ⟨ℓ, hℓ, hj, .inl ⟨q, hq, hs.trans ha.symm⟩⟩,
    fun P hP => ⟨ℓ, hℓ, hj, .inl (List.ne_nil_of_mem hq), hf ▸ hP⟩⟩

variable (r) in
/-- **The update tick runs the regular update of slot `m` on the pre-tick state.** Its result
is a slotted confirmation of `y` at the tick, and if not vetoed it is below the record after
the tick. -/
theorem tick_regular (hv : (epbsSystem ep V).Valid r) {y : V} {k m : Nat}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m)))
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m)) {c : Node}
    (hc : Confirmation.getConfirmation (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node))
      m (AC.regularView (eraseState (Reads.atCut r y k).node.ac)
        (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) m) = some c) :
    (∃ p, SlottedConfirmation r y k p m c) ∧
      (¬ AC.veto (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
          (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) (updateTime r m) c →
        RunExtends r c (Reads.atCut r y (k + 1)).node.ac.latestConfirmed) := by
  classical
  refine ⟨?_, fun hveto => ?_⟩
  · obtain ⟨e, ℓ, he, hℓ, -, -, -, -, q, hq, hkq, hs, hx⟩ := update_first_call hv hk hjoin
    exact ⟨0, .of_regular he hℓ hq hkq hs (hx.trans hc)⟩
  -- the record after the event is the regular update's record
  let P := protoOf (epbsFamily ep) r.1
  let d := updateTime r m
  let nd := r.2.stateBefore k y
  let start : Model.Node P := ⟨P.clock nd.st d (mempool r.2.inbox y d), nd.seen⟩
  let L : Family.Local ep (Model.pubOf r.1) := start.st
  have hmem : Event.tick y d ∈ r.2.events := List.mem_of_getElem? hk
  obtain ⟨rest, hds, hrest⟩ := duties_update (r := r) m
  let A' := eraseState L.node.ac
  let Φ' := eraseFrame (Goldilocks.Node.frame L.node)
  let X := (AC.regular (Family.params L) A' Φ' d m).latestConfirmed
  let Q : Family.Local ep (pubOf r.1) → Prop := fun st => Family.stamp st = (X, d)
  have hlate : ∀ st, Q st → Family.LateAt st := by
    intro st hst
    have htime : st.time = d := congrArg Prod.snd ((Family.stamp_def st).symm.trans hst)
    refine (Family.lateAt_iff st).mpr ?_
    rw [htime, slot_updateTime st m]
    change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ 4 * r.1.ΔAC * m + 6 * r.1.ΔAC
    push_cast; linarith
  have hrec : ∀ (s : Family.Local ep (pubOf r.1)) o hs, Q s → Q (P.recordOwn s o hs) :=
    fun s o hs h => (Family.stamp_recordOwn s (hlate s h) o hs).trans h
  have hmid : Q (r.2.dutyStep y start (.tick d)).1.st := by
    rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_left (update_role hv y d)]
    apply releaseAll_invariant Q _ _ _ _ (fun s o hs _ h => hrec s o hs h)
    change Family.stamp (Family.act L (.tick d)).1 = (X, d)
    rw [Family.stamp_def]
    exact Prod.ext (regular_at_update L A' Φ' hjoin).2 rfl
  have hfin : Q (r.2.tick nd y d).1.st := by
    rw (config := {transparency := .default}) [r.2.tick_of_awake nd y d (hv.tick_awake y d hmem)]
    apply releaseAll_invariant Q _ _ _ _ (fun s o hs _ h => hrec s o hs h)
    rw (config := {transparency := .default}) [hds, r.2.runDuties_cons]
    refine r.2.runDuties_invariant Q y rest _ ?_ (fun s o hs _ h => hrec s o hs h) hmid
    intro s e he h
    have ht' : s.time = d := congrArg Prod.snd ((Family.stamp_def s).symm.trans h)
    exact (Family.stamp_act s (hlate s h) e (hrest e he).1
      (fun t he' => ((hrest e he).2 t he').trans ht'.symm)).trans h
  have hX : (Reads.atCut r y (k + 1)).node.ac.latestConfirmed = X := by
    have hstate : Reads.atCut r y (k + 1) = (r.2.tick nd y d).1.st := by
      change (r.2.stateBefore (k + 1) y).st = _
      rw [r.2.stateBefore_succ hk]
      simp only [Run.step, Function.update_self]
      rfl
    rw [hstate]
    exact congrArg Prod.fst ((Family.stamp_def _).symm.trans hfin)
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have hcut : HonestCut r y k := honestCut_of_le hv (Nat.le_succ k) ⟨hkl, by
    rw [show r.2.cutTime (k + 1) = d from evtTime_of_getElem hk]
    exact hv.honest_only _ hmem⟩
  have hc' : Confirmation.getConfirmation Φ' m (AC.regularView A' Φ' m) = some c := by
    rw [AC.regularView_eq] at hc ⊢
    exact hc
  exact hX ▸ runExtends_of_honestCut hv hcut
    (extends_of_eraseFrame (AC.regular_records hc' hveto))

end Consensus.EpbsGoldilocks

end
