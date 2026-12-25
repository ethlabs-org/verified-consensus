module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Blocked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.EventInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

public section

/-! # Run invariants behind the head relay

`HeadFrame` lifted to event cuts: event times and deadlines, pool, tally, envelope and store
provenance at each event, restarts, and the reader's tick before a read. Part of
`Lemmas/Healing/HeadRelay.lean`'s proof. -/

namespace Consensus.EpbsGoldilocks
namespace Family

open AC Model Wire

variable {ep : EpbsParams} {p : Public}

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Node `y`'s event `e` is one of its ticks or deliveries. -/
def Sends (r : (epbsSystem ep V).Run) (y : V) (e : Nat) : Prop :=
  ∃ t, r.2.events[e]? = some (.tick y t) ∨ ∃ o, r.2.events[e]? = some (.deliver y o t)

theorem sends_iff {r : (epbsSystem ep V).Run} {y : V} {e : Nat} :
    Sends r y e ↔
      ∃ t, r.2.events[e]? = some (.tick y t) ∨ ∃ o, r.2.events[e]? = some (.deliver y o t) :=
  Iff.rfl

/-- The pool invariant of node `y` at cut `i`: distinct ballots, stamps from `0` within their
slot windows, each stamp at most the time of a tick or delivery of `y` before the cut. -/
def PoolInv (r : (epbsSystem ep V).Run) (y : V) (i : Nat) : Prop :=
  HeadsNodup (Reads.atCut r y i).node.ac ∧ SlotOk (Reads.atCut r y i) ∧
    ∀ x ∈ (Reads.atCut r y i).node.ac.heads, ∃ e < i, Sends r y e ∧ x.2 ≤ evtTime r e

theorem poolInv_iff {r : (epbsSystem ep V).Run} {y : V} {i : Nat} :
    PoolInv r y i ↔ HeadsNodup (Reads.atCut r y i).node.ac ∧ SlotOk (Reads.atCut r y i) ∧
    ∀ x ∈ (Reads.atCut r y i).node.ac.heads, ∃ e < i, Sends r y e ∧ x.2 ≤ evtTime r e := Iff.rfl

/-- A tick or delivery of `y` is a logged fragment at its time. -/
theorem HeadFrame.event (y : V) {i : Nat} {t : Time} (ht : 0 ≤ t)
    (he : r.2.events[i]? = some (.tick y t) ∨ ∃ o, r.2.events[i]? = some (.deliver y o t)) :
    HeadFrame t (Reads.atCut r y i) (Reads.atCut r y (i + 1)) (eventLog r y i) := by
  unfold Reads.atCut eventLog
  rcases he with he | ⟨o, he⟩
  · rw [r.2.stateBefore_succ he]
    simp only [he, Model.Run.step, Function.update_self, ite_true]
    rw [← CallLog.tickLog_state]
    exact HeadFrame.tick r.2 ht y _
  · rw [r.2.stateBefore_succ he]
    simp only [he, Model.Run.step, Function.update_self, ite_true]
    rw [← CallLog.deliverLog_state]
    exact HeadFrame.deliver r.2 ht y _ o

/-- Another node's event, or none, leaves `y`'s state and logs nothing for `y`. -/
theorem atCut_succ_other (y : V) {i : Nat}
    (h : ∀ ev, r.2.events[i]? = some ev → ev.node ≠ y) :
    Reads.atCut r y (i + 1) = Reads.atCut r y i ∧ eventLog r y i = [] :=
  CallLog.next_cut_cases (r := r) (I := fun U ℓ => U = Reads.atCut r y i ∧ ℓ = []) ⟨rfl, rfl⟩
    (fun _ he => (h _ he rfl).elim) (fun _ _ he => (h _ he rfl).elim)
    fun _ he => (h _ he rfl).elim

/-- What a restart of `y` leaves and logs. -/
private theorem atCut_restart {y : V} {i : Nat} {w : Time}
    (he : r.2.events[i]? = some (.restart y w)) :
    Reads.atCut r y (i + 1) = (CallLog.restartLog r.2 (r.2.stateBefore i y) y w).1.st ∧
      eventLog r y i = (CallLog.restartLog r.2 (r.2.stateBefore i y) y w).2 := by
  unfold Reads.atCut
  rw [r.2.stateBefore_succ he]
  simp only [Model.Run.step]
  rw [Function.update_self]
  exact ⟨rfl, by simp [eventLog, he]⟩

/-- A restart of `y` keeps its pool and logs only the silent restart call. -/
theorem atCut_succ_restart (y : V) {i : Nat} {w : Time}
    (he : r.2.events[i]? = some (.restart y w)) :
    (Reads.atCut r y (i + 1)).node.ac.heads = (Reads.atCut r y i).node.ac.heads ∧ RestartAt r y i ∧
      ∀ e ∈ eventLog r y i, Silent e := by
  obtain ⟨hst, hlog⟩ := atCut_restart he
  refine ⟨by rw [hst]; rfl, ⟨⟨.restart, Goldilocks.Node.frame (r.2.stateBefore i y).st.node, []⟩,
    ⟨(List.getElem?_eq_some_iff.mp he).1, ?_⟩, rfl⟩, ?_⟩ <;> rw [hlog]
  · exact ⟨_, List.mem_singleton_self _, rfl⟩
  · exact List.forall_mem_singleton.mpr (silent_ac rfl nofun rfl)

/-- An event leaves `y` alone, is a tick or delivery of `y`, or restarts it. -/
theorem event_cases (r : (epbsSystem ep V).Run) (y : V) (i : Nat) :
    (Reads.atCut r y (i + 1) = Reads.atCut r y i ∧ eventLog r y i = []) ∨ Sends r y i ∨
      ∃ w, r.2.events[i]? = some (.restart y w) := by
  by_cases h : ∃ ev, r.2.events[i]? = some ev ∧ ev.node = y
  · obtain ⟨ev, hev, hn⟩ := h
    cases ev <;> obtain rfl := hn
    exacts [.inr (.inl ⟨_, .inl hev⟩), .inr (.inl ⟨_, .inr ⟨_, hev⟩⟩), .inr (.inr ⟨_, hev⟩)]
  · exact .inl (atCut_succ_other y fun ev hev hn => h ⟨ev, hev, hn⟩)

theorem Sends.lt_length {y : V} {i : Nat} (h : Sends r y i) : i < r.2.events.length := by
  obtain ⟨t, h | ⟨o, h⟩⟩ := h <;> exact (List.getElem?_eq_some_iff.mp h).1

/-- A tick or delivery is a logged fragment at its time. -/
theorem Sends.frame (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} (h : Sends r y i) :
    HeadFrame (evtTime r i) (Reads.atCut r y i) (Reads.atCut r y (i + 1)) (eventLog r y i) := by
  have h0 := (cutTime_succ_mem hv h.lt_length).1
  obtain ⟨t, h⟩ := h
  have ht : evtTime r i = t := h.elim evtTime_of_getElem fun ⟨_, h⟩ => evtTime_of_getElem h
  exact HeadFrame.event y h0 (ht ▸ h)

theorem Sends.not_restart {y : V} {i : Nat} (h : Sends r y i) (w : Time) :
    r.2.events[i]? ≠ some (.restart y w) := by
  obtain ⟨t, h | ⟨o, h⟩⟩ := h <;> rw [h] <;> nofun

/-- A restart after a tick or delivery has a later time: at one time, restarts come first. -/
theorem Sends.lt_restart (hv : (epbsSystem ep V).Valid r) {y : V} {i j : Nat} {w : Time}
    (h : Sends r y i) (hij : i < j) (hj : r.2.events[j]? = some (.restart y w)) :
    evtTime r i < w := by
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hk := List.pairwise_iff_getElem.mp hv.sorted i j (hij.trans hjl) hjl hij
  rw [(List.getElem?_eq_some_iff.mp hj).2] at hk
  obtain ⟨t, h | ⟨o, h⟩⟩ := h <;> rw [(List.getElem?_eq_some_iff.mp h).2] at hk <;>
    rw [evtTime_of_getElem h] <;> exact hk.resolve_right (by simp [Event.phase])

/-- Without a restart after `S`, a node does not restart between an event of it at or after `S`
and `k`. -/
theorem Sends.no_restart (hv : (epbsSystem ep V).Valid r) {y : V} {e k : Nat} {S : Time}
    (h : Sends r y e) (hS : S ≤ evtTime r e)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ S) {j : Nat} (hej : e < j) (hjk : j < k)
    (w : Time) : r.2.events[j]? ≠ some (.restart y w) := fun hj => by
  have hw : evtTime r j = w := evtTime_of_getElem hj
  exact ((hrs j hjk.le (atCut_succ_restart y hj).2.1).trans hS).not_gt
    (hw ▸ h.lt_restart hv hej hj)

/-- The node's clock and pool before event `i` are bounded by any time not before the cut. -/
theorem poolBound_atCut (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    (hi : i < r.2.events.length) (hP : PoolInv r y i) :
    PoolBound (evtTime r i) (Reads.atCut r y i) := by
  obtain ⟨-, h0, hle, -, -⟩ := key_time_queuedHeads r hv y hi.le
  refine poolBound_iff.mpr ⟨h0, hle.trans ?_, fun x hx => ?_⟩
  · cases i with
    | zero =>
      have h0' := (hv.in_horizon _ (List.getElem_mem hi)).1
      rw [← evtTime_of_getElem (List.getElem?_eq_getElem hi)] at h0'
      exact h0'
    | succ i => exact evtTime_mono hv (Nat.le_succ i) hi
  · obtain ⟨e, he, -, hx⟩ := hP.2.2 x hx
    exact hx.trans (evtTime_mono hv he.le hi)

/-- **The pool invariant at every cut.** -/
theorem poolInv (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) : PoolInv r y i := by
  induction i with
  | zero => exact ⟨headsNodup_iff.mpr List.nodup_nil, slotOk_iff.mpr nofun, nofun⟩
  | succ i ih =>
    unfold PoolInv
    rcases event_cases r y i with ⟨h, -⟩ | hs | ⟨w, he⟩
    · rw [h]
      exact ⟨ih.1, ih.2.1, fun x hx => (ih.2.2 x hx).imp fun e h => ⟨by omega, h.2⟩⟩
    · have hF := hs.frame hv
      have hb := poolBound_atCut hv y hs.lt_length ih
      exact ⟨hF.nodup ih.1, hF.slot hb ih.2.1,
        fun x hx => ⟨i, Nat.lt_succ_self i, hs, (poolBound_iff.mp (hF.bound hb)).2.2 x hx⟩⟩
    · have h := (atCut_succ_restart y he).1
      refine ⟨headsNodup_iff.mpr ?_, slotOk_iff.mpr ?_, ?_⟩ <;> rw [h]
      exacts [headsNodup_iff.mp ih.1, slotOk_iff.mp ih.2.1,
        fun x hx => (ih.2.2 x hx).imp fun e h => ⟨by omega, h.2⟩]

/-- With no restart of `y` in `[j₀, k)`, `y`'s pool only grows from cut `j₀` to cut `k`. -/
theorem heads_persist (hv : (epbsSystem ep V).Valid r) (y : V) {j₀ k : Nat}
    (hjk : j₀ ≤ k) (hno : ∀ j, j₀ ≤ j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w)) :
    ∀ x ∈ (Reads.atCut r y j₀).node.ac.heads, x ∈ (Reads.atCut r y k).node.ac.heads := by
  induction k, hjk using Nat.le_induction with
  | base => exact fun x hx => hx
  | succ j hj ih =>
    have ih := ih fun j' h1 h2 => hno j' h1 (by omega)
    rcases event_cases r y j with ⟨h, -⟩ | hs | ⟨w, he⟩
    · rwa [h]
    · exact fun x hx => (hs.frame hv).grow x (ih x hx)
    · exact absurd he (hno j hj (Nat.lt_succ_self j) w)

/-- A deadline from `τ` is at most `max τ S + δ` when every restart up to the cut is at or
before `S`. -/
theorem deadline_le {y : V} {k : Nat} {τ δ S : Time}
    (h : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ S) : deadline r y k τ δ ≤ max τ S + δ := by
  unfold deadline
  cases hl : lastRestart r y k with
  | none =>
    have : τ ≤ max τ S := le_max_left τ S
    simp only [Option.elim_none]
    linarith
  | some w =>
    obtain ⟨j, hj, hR, rfl⟩ := lastRestart_some hl
    have : max τ (evtTime r j) ≤ max τ S := max_le_max le_rfl (h j hj hR)
    simp only [Option.elim_some]
    linarith

/-- A restart up to the cut `k` is not after the last one. -/
private theorem lastRestart_of_restartAt {y : V} {j k : Nat} (hR : RestartAt r y j) (hk : j ≤ k) :
    ∃ l, j ≤ l ∧ l < r.2.events.length ∧ lastRestart r y k = some (evtTime r l) := by
  classical
  by_cases h : RestartAt r y k
  · exact ⟨k, hk, h.choose_spec.1.1, by simp [lastRestart, List.range_succ, h]⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 => h (by rwa [h0, ← Nat.le_zero.mp (h0 ▸ hk)])
    obtain ⟨l, hl, hlt, he⟩ := lastRestart_of_restartAt hR
      (Nat.le_of_lt_succ (lt_of_le_of_ne hk (by rintro rfl; exact h hR)))
    refine ⟨l, hl, hlt, he ▸ ?_⟩
    unfold lastRestart
    rw [List.range_succ, List.filter_append, List.filter_singleton]
    simp [h]

/-- A later cut's deadline is not earlier: its last restart is not earlier. -/
theorem deadline_mono (hv : (epbsSystem ep V).Valid r) {y : V} {k' k : Nat}
    (hk : k' ≤ k) (τ δ : Time) : deadline r y k' τ δ ≤ deadline r y k τ δ := by
  unfold deadline
  cases hl' : lastRestart r y k' with
  | none =>
    cases lastRestart r y k with
    | none => exact le_rfl
    | some w => exact add_le_add_left (le_max_left τ w) δ
  | some w' =>
    obtain ⟨j', hj', hR', rfl⟩ := lastRestart_some hl'
    obtain ⟨l, hjl, hl, he⟩ := lastRestart_of_restartAt hR' (hj'.trans hk)
    rw [he]
    exact add_le_add_left (max_le_max_left τ (evtTime_mono hv hjl hl)) δ

/-- A logged AC entry of `y` at event `e` that is not silent comes from a tick or delivery
of `y`. -/
theorem sends_of_entry {y : V} {e : Nat} {c : LogEntry _} (hc : c ∈ eventLog r y e)
    (hs : ¬ Silent c) : Sends r y e := by
  by_contra h
  refine hs ?_
  revert hc
  refine CallLog.next_cut_cases (r := r) (I := fun _ ℓ => c ∈ ℓ → Silent c) nofun
    (fun t he => (h ⟨t, .inl he⟩).elim) (fun o t he => (h ⟨t, .inr ⟨o, he⟩⟩).elim)
    fun t _ hc => ?_
  rw [List.mem_singleton.mp hc]
  exact silent_ac rfl nofun rfl

/-- A restart leaves the tallies. -/
theorem atCut_succ_restart_tallies (y : V) {i : Nat} {w : Time}
    (he : r.2.events[i]? = some (.restart y w)) :
    (Reads.atCut r y (i + 1)).node.ac.tallies = (Reads.atCut r y i).node.ac.tallies := by
  rw [(atCut_restart he).1]
  rfl

private theorem newTally_event (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∃ qs, (Reads.atCut r y (i + 1)).node.ac.tallies = qs ++ (Reads.atCut r y i).node.ac.tallies ∧
      ∀ q ∈ qs, NewTally (evtTime r i) (Reads.atCut r y i) (Reads.atCut r y (i + 1)).node
        (eventLog r y i) q := by
  rcases event_cases r y i with ⟨h, -⟩ | hs | ⟨w, he⟩
  · exact ⟨[], by rw [h]; rfl, List.forall_mem_nil _⟩
  · exact (hs.frame hv).tallies
  · exact ⟨[], atCut_succ_restart_tallies y he, List.forall_mem_nil _⟩

/-- The tallies an event appends, as `talliesAt`. -/
private theorem mem_of_talliesAt {y : V} {i : Nat} {qs}
    (h : (Reads.atCut r y (i + 1)).node.ac.tallies = qs ++ (Reads.atCut r y i).node.ac.tallies)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) : q ∈ qs := by
  unfold Reads.talliesAt at hq
  dsimp only at hq
  rw [h, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
  exact List.mem_reverse.mp hq

/-- **The tallies an event adds**, each with an emitted HEAD logged by the event's AC calls, at
a time where the pre-event state is joined. -/
theorem tallies_event (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∃ qs, (Reads.atCut r y (i + 1)).node.ac.tallies = qs ++ (Reads.atCut r y i).node.ac.tallies ∧
      ∀ q ∈ qs, ∀ h, q.emittedHead = some h →
        (∃ e ∈ eventLog r y i, ∃ ℓ, e.cut = .ac ℓ ∧ ∃ em ∈ ℓ.emits, em.msg = .head h) ∧
          AC.joined (params (Reads.atCut r y i)) (Reads.atCut r y i).node.ac q.time ∧
            AC.FullReady q h (Reads.atCut r y (i + 1)).node.ac ∧
            FrameAbove (Reads.atCut r y i) (Reads.atCut r y (i + 1)) q := by
  obtain ⟨qs, hqs, hall⟩ := newTally_event hv y i
  refine ⟨qs, hqs, fun q hq h hh => ?_⟩
  obtain ⟨⟨e, he, ℓ, hc, hm, -⟩, hj, hr⟩ := (hall q hq).cast h hh
  obtain ⟨st, h1, h2, h3, h4, -, h6⟩ := (hall q hq).store
  exact ⟨⟨e, he, ℓ, hc, hm⟩, hj, hr, frameAbove_iff.mpr ⟨st, h1, h3, h4, h2, h6⟩⟩

theorem mem_talliesAt (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    (∃ e ∈ eventLog r y i, ∃ ℓ, e.cut = .ac ℓ ∧ ∃ em ∈ ℓ.emits, em.msg = .head h) ∧
      AC.joined (params (Reads.atCut r y i)) (Reads.atCut r y i).node.ac q.time ∧
        AC.FullReady q h (Reads.atCut r y (i + 1)).node.ac ∧
        FrameAbove (Reads.atCut r y i) (Reads.atCut r y (i + 1)) q := by
  obtain ⟨qs, hqs, hall⟩ := tallies_event hv y i
  exact hall q (mem_of_talliesAt hqs hq) h hh

/-- The new tallies of an event with an emitted HEAD read the erased frame of the logged AC
call that emits it. -/
theorem tallies_event_frame (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∃ qs, (Reads.atCut r y (i + 1)).node.ac.tallies = qs ++ (Reads.atCut r y i).node.ac.tallies ∧
      ∀ q ∈ qs, ∀ h, q.emittedHead = some h →
        ∃ e ∈ eventLog r y i, ∃ ℓ, e.cut = .ac ℓ ∧ (∃ em ∈ ℓ.emits, em.msg = .head h) ∧
          q.frame = eraseFrame ℓ.frame := by
  obtain ⟨qs, hqs, hall⟩ := newTally_event hv y i
  exact ⟨qs, hqs, fun q hq h hh => ((hall q hq).cast h hh).1⟩

/-- **A recorded emission reads its emitting call's erased frame**: a tally of event `i` with an
emitted HEAD was recorded by a logged AC call of the event that emits it, on that call's erased
frame. -/
theorem mem_talliesAt_frame (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∃ e ∈ eventLog r y i, ∃ ℓ, e.cut = .ac ℓ ∧ (∃ em ∈ ℓ.emits, em.msg = .head h) ∧
      q.frame = eraseFrame ℓ.frame := by
  obtain ⟨qs, hqs, hall⟩ := tallies_event_frame hv y i
  exact hall q (mem_of_talliesAt hqs hq) h hh

/-- A restart call of `y` is a restart event of `y`. -/
theorem restart_event (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (h : RestartAt r y j) : ∃ w, r.2.events[j]? = some (.restart y w) := by
  obtain ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ := h
  rcases event_cases r y j with ⟨-, h⟩ | hs | h
  · rw [h] at he
    cases he
  · exact absurd hℓ ((hs.frame hv).nores e he ℓ hecut)
  · exact h

/-- **An event's new pool entries are admitted by it, stamped at its time.** -/
theorem admitted_event (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat)
    {x : HeadVote (Fintype.card V) × Time} (hx : x ∈ (Reads.atCut r y (j + 1)).node.ac.heads)
    (hxn : x ∉ (Reads.atCut r y j).node.ac.heads) :
    SendOrAdmitAt r y j (.head x.1) ∧ x.2 = evtTime r j := by
  rcases event_cases r y j with ⟨h, -⟩ | hs | ⟨w, he⟩
  · rw [h] at hx
    exact absurd hx hxn
  · have hj := hs.lt_length
    obtain ⟨e, he, hE⟩ := (hs.frame hv).logged (poolInv hv y j).1 x hx hxn
    obtain ⟨ℓ, hℓ, hE⟩ := admitEntry_iff.mp hE
    -- the stamp: C-AC's `Stamp` through the event
    have h := Family.nodeStepOn_succ_exact r hv
      (Compat.moved_step r (Reads.atCut r y j) (cutTime_succ_mem hv hj).1 _) y j
      (fun e he _ => (evtTime_of_getElem he).symm) hs.not_restart
      ⟨Compat.moved_refl (Family.nodeChain_atCut r y j), Compat.grows_refl _,
        Compat.stamp_iff.mpr fun e he => .inl he⟩
    exact ⟨⟨trivial, hj, e, he, ℓ, hℓ, hE⟩, (Compat.stamp_iff.mp h.2.2 x hx).resolve_left hxn⟩
  · rw [(atCut_succ_restart y he).1] at hx
    exact absurd hx hxn

/-- **An envelope new at an event was sent or admitted by the node there.** Restarts keep the
envelopes. -/
private theorem envelope_admitted_event (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat)
    {P : Envelope (Fintype.card V)} (h1 : (Reads.atCut r y (j + 1)).node.ac.holds P)
    (h0 : ¬ (Reads.atCut r y j).node.ac.holds P) : SendOrAdmitAt r y j (.envelope P) := by
  rcases event_cases r y j with ⟨h, -⟩ | hs | ⟨w, he⟩
  · exact absurd (h ▸ h1) h0
  · obtain ⟨e, he, hE⟩ := (hs.frame hv).eadm P h1 h0
    obtain ⟨ℓ, hℓ, hr, hE⟩ := envAdmit_iff.mp hE
    exact ⟨trivial, hs.lt_length, e, he, ℓ, hℓ, .inr ⟨hr, hE⟩⟩
  · rw [(atCut_restart he).1] at h1
    exact absurd h1 h0

/-- **A held envelope was sent or admitted by the node** at an earlier event. -/
theorem envelope_admitted (hv : (epbsSystem ep V).Valid r) (y : V) {m : Nat}
    {P : Envelope (Fintype.card V)} (h : (Reads.atCut r y m).node.ac.holds P) :
    ∃ i < m, SendOrAdmitAt r y i (.envelope P) := by
  induction m with
  | zero =>
    obtain ⟨u, hu⟩ := h
    change (P, u) ∈ ([] : List (Envelope (Fintype.card V) × Time)) at hu
    cases hu
  | succ m ih =>
    by_cases hm : (Reads.atCut r y m).node.ac.holds P
    · obtain ⟨i, hi, hs⟩ := ih hm
      exact ⟨i, by omega, hs⟩
    · exact ⟨m, by omega, envelope_admitted_event hv y m h hm⟩

private theorem newTally_of_talliesAt (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) :
    Sends r y i ∧ NewTally (evtTime r i) (Reads.atCut r y i) (Reads.atCut r y (i + 1)).node
      (eventLog r y i) q := by
  rcases event_cases r y i with ⟨h, -⟩ | hs | ⟨w, he⟩
  · exact nomatch mem_of_talliesAt (qs := []) (by rw [h]; rfl) hq
  · obtain ⟨qs, hqs, hall⟩ := (hs.frame hv).tallies
    exact ⟨hs, hall q (mem_of_talliesAt hqs hq)⟩
  · exact nomatch mem_of_talliesAt (qs := []) (atCut_succ_restart_tallies y he) hq

/-- An event with a tally is a tick or a delivery. -/
theorem sends_of_talliesAt (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) : Sends r y i :=
  (newTally_of_talliesAt hv hq).1

/-- What a regular or voter tally of an event reads. -/
private theorem read_event (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) :
    i < r.2.events.length ∧ eventLog r y i ≠ [] ∧ (∀ w, r.2.events[i]? ≠ some (.restart y w)) ∧
      q.time ≤ evtTime r i ∧ ∃ A : State (Fintype.card V),
        ((q.kind = .regular → AC.RegTally (sp := params (Reads.atCut r y i)) A q) ∧
          (q.kind = .voter → AC.VoterTally (sp := params (Reads.atCut r y i)) A q)) ∧
        (∀ x ∈ (Reads.atCut r y i).node.ac.heads, x ∈ A.heads) ∧
        (∀ x ∈ A.heads, x ∈ (Reads.atCut r y (i + 1)).node.ac.heads) ∧
        A.restartTime = (Reads.atCut r y i).node.ac.restartTime ∧
        RegFrame (Reads.atCut r y i) (Reads.atCut r y (i + 1)) A q := by
  obtain ⟨hs, hN⟩ := newTally_of_talliesAt hv hq
  have hi := hs.lt_length
  obtain ⟨A, hR, hV, h1, h2, h3, h4, h5⟩ := hN.read
  obtain ⟨st, hf, hst, -, -, hF, -⟩ := hN.store
  exact ⟨hi, hN.logged, hs.not_restart, hN.time (poolBound_atCut hv y hi (poolInv hv y i)), A,
    ⟨hR, hV⟩, h1, h2, h3, regFrame_iff.mpr ⟨h4, h5, st, hf, fun X => hst X.root X, hF⟩⟩

/-- **A regular tally of an event** comes from a tick of the event on a state `A` whose pool lies
between the cuts around it, with the cut's restart time, at a time at most the event's. -/
theorem regular_event (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .regular) :
    i < r.2.events.length ∧ eventLog r y i ≠ [] ∧ (∀ w, r.2.events[i]? ≠ some (.restart y w)) ∧
      q.time ≤ evtTime r i ∧ ∃ A : State (Fintype.card V),
        AC.RegTally (sp := params (Reads.atCut r y i)) A q ∧
        (∀ x ∈ (Reads.atCut r y i).node.ac.heads, x ∈ A.heads) ∧
        (∀ x ∈ A.heads, x ∈ (Reads.atCut r y (i + 1)).node.ac.heads) ∧
        A.restartTime = (Reads.atCut r y i).node.ac.restartTime ∧
        RegFrame (Reads.atCut r y i) (Reads.atCut r y (i + 1)) A q :=
  let ⟨hi, hl, hr, ht, A, h, hA⟩ := read_event hv hq
  ⟨hi, hl, hr, ht, A, h.1 hk, hA⟩

/-- **A voter tally of an event** is read by a walk of an AC call of the event on a state `A`
whose pool lies between the cuts around it, with the cut's restart time, at a time at most the
event's. -/
theorem voter_event (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .voter) :
    i < r.2.events.length ∧ eventLog r y i ≠ [] ∧ (∀ w, r.2.events[i]? ≠ some (.restart y w)) ∧
      q.time ≤ evtTime r i ∧ ∃ A : State (Fintype.card V),
        AC.VoterTally (sp := params (Reads.atCut r y i)) A q ∧
        (∀ x ∈ (Reads.atCut r y i).node.ac.heads, x ∈ A.heads) ∧
        (∀ x ∈ A.heads, x ∈ (Reads.atCut r y (i + 1)).node.ac.heads) ∧
        A.restartTime = (Reads.atCut r y i).node.ac.restartTime ∧
        RegFrame (Reads.atCut r y i) (Reads.atCut r y (i + 1)) A q :=
  let ⟨hi, hl, hr, ht, A, h, hA⟩ := read_event hv hq
  ⟨hi, hl, hr, ht, A, h.2 hk, hA⟩

/-- **The store log of every event**: `StoreLog` from the cut before it to the cut after it, at
its time. -/
private theorem storeLog_event (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    StoreLog (evtTime r i) (Reads.atCut r y i) (Reads.atCut r y (i + 1)).node (eventLog r y i) := by
  rcases event_cases r y i with ⟨h, hℓ⟩ | hs | ⟨w, he⟩
  · rw [h, hℓ]
    exact .of_eq rfl (fun _ => rfl) (List.forall_mem_nil _)
  · exact (hs.frame hv).store
  · obtain ⟨hst, hlog⟩ := atCut_restart he
    rw [hst, hlog]
    refine .of_eq rfl (fun hE => AC.eraseState_blocks hE) fun e he D h => ?_
    rw [List.mem_singleton.mp he] at h
    cases h

/-- **Readiness at acceptance across an event, per entry**: every block new in a node's store
over event `i` is accepted by an entry of the event's log, and a FULL-binding parent's payload is
ready in that entry's own pre-state (`AcceptLog`). -/
theorem acceptLog_event (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    AcceptLog (Reads.atCut r y i) (Reads.atCut r y (i + 1)) (eventLog r y i) :=
  acceptLog_iff.mpr fun D hD hn =>
    let ⟨e, he, hc, _⟩ := (storeLog_event hv y i).accept D hD hn
    ⟨e, he, hc, entryReady_eventLog r y i e he D hc⟩

theorem fg_blocks_mono (hv : (epbsSystem ep V).Valid r) (y : V) {i m : Nat} (h : i ≤ m)
    {ρ : Nat} {X : Beacon (Fintype.card V)}
    (hX : (Reads.atCut r y i).node.fg.blocks ρ = some X) :
    (Reads.atCut r y m).node.fg.blocks ρ = some X := by
  induction m, h using Nat.le_induction with
  | base => exact hX
  | succ m _ ih => exact (storeLog_event hv y m).grow ρ X ih

/-- **The finalized block only advances**: across one event, the new finalized block descends
from the old one in the new store (a restart keeps the store). -/
theorem F_anc_succ (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    Goldilocks.Anc (Reads.atCut r y (i + 1)).node.fg.tree (Reads.atCut r y i).node.fg.F
      (Reads.atCut r y (i + 1)).node.fg.F := by
  rcases event_cases r y i with ⟨h, -⟩ | hs | ⟨w, he⟩
  · rw [h]
    exact .refl
  · exact (hs.frame hv).fmono
  · rw [(atCut_restart he).1]
    exact .refl

/-- `F_anc_succ` across cuts `i ≤ m`. -/
theorem F_anc_le (hv : (epbsSystem ep V).Valid r) (y : V) {i m : Nat} (h : i ≤ m) :
    Goldilocks.Anc (Reads.atCut r y m).node.fg.tree (Reads.atCut r y i).node.fg.F
      (Reads.atCut r y m).node.fg.F := by
  induction m, h using Nat.le_induction with
  | base => exact .refl
  | succ m _ ih =>
    exact (ih.mono fun X hX => fg_blocks_mono hv y (Nat.le_succ m) hX).trans (F_anc_succ hv y m)

theorem tree_first (y : V) {m : Nat} {D : Beacon (Fintype.card V)}
    (hD : D ∈ (Reads.atCut r y m).node.fg.tree) :
    D ∈ (Reads.atCut r y 0).node.fg.tree ∨ ∃ i < m, D ∉ (Reads.atCut r y i).node.fg.tree ∧
      D ∈ (Reads.atCut r y (i + 1)).node.fg.tree := by
  induction m with
  | zero => exact Or.inl hD
  | succ m ih =>
    by_cases h : D ∈ (Reads.atCut r y m).node.fg.tree
    · rcases ih h with h0 | ⟨i, hi, h1, h2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i, by omega, h1, h2⟩
    · exact Or.inr ⟨m, by omega, h, hD⟩

/-- A block new in a node's store at an event was accepted by it then, with its parent stored and
its payload ready when it binds the parent FULL. -/
theorem new_block (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    {D : Beacon (Fintype.card V)} (h1 : D ∉ (Reads.atCut r y i).node.fg.tree)
    (h2 : D ∈ (Reads.atCut r y (i + 1)).node.fg.tree) :
    AcceptAt r y i D ∧ ∃ ρ C, D.parent = some ρ ∧
      (Reads.atCut r y (i + 1)).node.fg.blocks ρ = some C ∧
      (D.acPayload.parentPayload = some C.acPayload.bid.digest →
        ReadyPayload C (Reads.atCut r y (i + 1)).node.ac.holds
          (Reads.atCut r y (i + 1)).node.ac.sampled id) := by
  obtain ⟨e, he, hc, ρ, C, hp, hC⟩ := (storeLog_event hv y i).accept D h2 h1
  have hil : i < r.2.events.length := by
    by_contra hn
    simp [eventLog, List.getElem?_eq_none_iff.mpr (not_lt.mp hn)] at he
  exact ⟨⟨hil, e, he, hc⟩, ρ, C, hp, hC,
    (run_fullParentsReady r.2 (i + 1) y).ready_of_parent h2 hp hC⟩

theorem accept_tree (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {D : Beacon (Fintype.card V)} (h : AcceptAt r y i D) :
    D ∈ (Reads.atCut r y (i + 1)).node.fg.tree :=
  (storeLog_event hv y i).stored D h.2

theorem tree_zero_parent {y : V} {D : Beacon (Fintype.card V)}
    (h : D ∈ (Reads.atCut r y 0).node.fg.tree) : D.parent = none := by
  have h0 : (Reads.atCut r y 0).node.fg =
      Goldilocks.Store.init (epbsAC (params (Reads.atCut r y 0))).genesisPayload := rfl
  change (Reads.atCut r y 0).node.fg.blocks D.root = some D at h
  rw [h0] at h
  unfold Goldilocks.Store.init at h
  dsimp only at h
  split_ifs at h
  obtain rfl := (Option.some.inj h).symm
  simp [Goldilocks.Params.genesisBlock]

/-- **An event's ancestors of a stored block are stored**: a later store's ancestors of a block in
an earlier, reachable store are in the earlier store. -/
theorem anc_stored (hv : (epbsSystem ep V).Valid r) (y : V) {m j : Nat} (hmj : m ≤ j)
    {P X : Beacon (Fintype.card V)} (hP : P ∈ (Reads.atCut r y m).node.fg.tree)
    (hX : (Reads.atCut r y j).node.fg.Anc X P) : X ∈ (Reads.atCut r y m).node.fg.tree := by
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y m)).1
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hreach
  induction hX using Relation.ReflTransGen.head_induction_on with
  | refl => exact hP
  | @head X' Y hpar _ ih =>
    obtain ⟨hXj, hYj, hYp⟩ := hpar
    -- `Y` is stored at `m`, so its parent is
    have hYm := ih
    rcases (hacc.2.2.2 Y hYm).cases_tail with hg | ⟨Z, -, hZ⟩
    · subst hg; simp [Goldilocks.Params.genesisBlock] at hYp
    · obtain ⟨hZm, -, hYZ⟩ := hZ
      have hr : Z.root = X'.root := Option.some.inj (hYZ.symm.trans hYp)
      have hZj := fg_blocks_mono hv y hmj (hZm : (Reads.atCut r y m).node.fg.blocks Z.root = some Z)
      have hXj' : (Reads.atCut r y j).node.fg.blocks X'.root = some X' := hXj
      rw [hr, hXj'] at hZj
      obtain rfl := Option.some.inj hZj
      exact hZm

/-- **The AC block log at every cut**: erased entries, each stamped at most the time of every
event from the one before the cut on. -/
private theorem blocks_inv (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∀ x ∈ (Reads.atCut r y i).node.ac.blocks, eraseBlock x.1 = x.1 ∧
      ∀ k, i ≤ k + 1 → k < r.2.events.length → x.2 ≤ evtTime r k := by
  induction i with
  | zero =>
    intro x hx
    change x ∈ [((params (Reads.atCut r y 0)).toParams.genesisBlock
      (epbsAC (params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at hx
    obtain rfl := List.mem_singleton.mp hx
    refine ⟨rfl, fun k _ hk => ?_⟩
    have h0 := (hv.in_horizon _ (List.getElem_mem hk)).1
    rw [← evtTime_of_getElem (List.getElem?_eq_getElem hk)] at h0
    exact h0
  | succ i ih =>
    by_cases hil : i < r.2.events.length
    · have hb := poolBound_atCut hv y hil (poolInv hv y i)
      obtain ⟨-, he, hs⟩ := (storeLog_event hv y i).blocks fun x hx => (ih x hx).1
      intro x hx
      refine ⟨he x hx, fun k hk hkl => ?_⟩
      exact (hs hb (fun x hx => (ih x hx).2 i (by omega) hil) x hx).trans
        (evtTime_mono hv (by omega) hkl)
    · have hnone : r.2.events[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hnone] at h)
      rw [h1]
      exact fun x hx => ⟨(ih x hx).1, fun k hk hkl => (ih x hx).2 k (by omega) hkl⟩

/-- AC block entries are erased. -/
theorem blocks_erased (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∀ x ∈ (Reads.atCut r y i).node.ac.blocks, eraseBlock x.1 = x.1 :=
  fun x hx => (blocks_inv hv y i x hx).1

/-- AC block entries persist. -/
theorem blocks_persist (hv : (epbsSystem ep V).Valid r) (y : V) {m m' : Nat}
    (h : m ≤ m') {x : Beacon (Fintype.card V) × Time}
    (hx : x ∈ (Reads.atCut r y m).node.ac.blocks) : x ∈ (Reads.atCut r y m').node.ac.blocks := by
  induction m', h using Nat.le_induction with
  | base => exact hx
  | succ m' _ ih =>
    exact ((storeLog_event hv y m').blocks fun x hx => (blocks_inv hv y m' x hx).1).1 x ih

/-- AC block entries are stamped at most the time of every event from the one before the cut on. -/
theorem blocks_stamp_le (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∀ x ∈ (Reads.atCut r y i).node.ac.blocks, ∀ k, i ≤ k + 1 → k < r.2.events.length →
      x.2 ≤ evtTime r k :=
  fun x hx => (blocks_inv hv y i x hx).2

/-- A block stored at cut `m + 1` has an AC block entry by then, stamped at most event `m`'s
time, and kept at every later cut. -/
theorem stored_block_entry (hv : (epbsSystem ep V).Valid r) (y : V) {m m' : Nat}
    (hm : m < r.2.events.length) (hmm : m + 1 ≤ m') {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r y (m + 1)).node.fg.tree) :
    ∃ u, (eraseBlock B, u) ∈ (Reads.atCut r y m').node.ac.blocks ∧ u ≤ evtTime r m := by
  obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y (m + 1))).1 B hB
  exact ⟨u, blocks_persist hv y hmm hu, (blocks_inv hv y (m + 1) _ hu).2 m le_rfl hm⟩

/-- **An optimistic tally of an event** read in its slot before `ts s + 2Δ`, with its supporters
in the pool after the event. -/
theorem optimistic_event (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .optimistic) :
    AC.OptTally (sp := params (Reads.atCut r y i)) (Reads.atCut r y (i + 1)).node.ac q :=
  (newTally_of_talliesAt hv hq).2.opt hk

/-- A tick event logs its tick duty's AC call. -/
theorem tick_isCall (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} {t : Time}
    (hk : r.2.events[k]? = some (Event.tick y t)) : IsCall r y k := by
  refine ⟨(List.getElem?_eq_some_iff.mp hk).1, fun hnil => ?_⟩
  have hsel : r.2.ownKey y ∈ r.2.sel Role.localDuty := by
    rw [show r.2.sel Role.localDuty = Finset.univ from hv.selValid Role.localDuty]
    exact Finset.mem_univ _
  simp only [eventLog, hk, ite_true] at hnil
  unfold CallLog.tickLog at hnil
  simp only [hv.tick_awake y t (List.mem_of_getElem? hk), ite_true] at hnil
  have h := (List.append_eq_nil_iff.mp hnil).1
  unfold CallLog.runDutiesLog at h
  rw [show (Model.protoOf (epbsFamily ep) r.1).duties t = Duty.tick t :: _ from rfl,
    CallLog.foldLog_cons_log] at h
  have hrole : (Model.protoOf (epbsFamily ep) r.1).role (Duty.tick t) = Role.localDuty := rfl
  simp [CallLog.dutyStepLog, hrole, hsel, CallLog.actLog, CallLog.entries] at h

/-- **A node ticks at a time before one of its calls** when it did not restart in between: it
was awake then, since a wake in between is a restart (`ExecutionValid.wake_restart`), which comes
before the call's tick or delivery at the same time. -/
theorem tick_before (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {T : Time}
    (hc : IsCall r y i) (hnr : ∀ w, r.2.events[i]? ≠ some (.restart y w)) (hT0 : 0 ≤ T)
    (hTi : T ≤ evtTime r i) (hh : r.2.point.HonestAt y (evtTime r i))
    (hrs : ∀ j ≤ i, RestartAt r y j → evtTime r j < T) :
    ∃ k : Nat, r.2.events[k]? = some (Event.tick y T) := by
  obtain ⟨hil, hne⟩ := hc
  have he : Sends r y i := by
    rcases event_cases r y i with ⟨-, h⟩ | h | ⟨w, h⟩
    exacts [absurd h hne, h, absurd h (hnr w)]
  have hR : r.1.awake y (evtTime r i) = true := by
    obtain ⟨t, he | ⟨o, he⟩⟩ := he <;> rw [evtTime_of_getElem he]
    exacts [hv.tick_awake _ _ (List.mem_of_getElem? he),
      hv.deliver_awake _ _ _ (List.mem_of_getElem? he)]
  have hH : evtTime r i ≤ r.2.horizon := (cutTime_succ_mem hv hil).2
  -- a wake after `T` is a restart, which comes before the call
  have hno (u : Time) (hTu : T < u) (hui : u ≤ evtTime r i) : ¬ Wakes r.1 y u := fun hw => by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hv.wake_restart y u (hT0.trans_lt hTu)
      (hui.trans hH) (fun hf => hh (r.2.point.faultyAt_mono hui hf)) hw)
    have hij : j ≤ i := by
      by_contra hlt
      exact hui.not_gt (Sends.lt_restart hv he (not_le.mp hlt) hj)
    exact (hrs j hij (atCut_succ_restart y hj).2.1).not_gt (evtTime_of_getElem hj ▸ hTu)
  -- so `y` was awake at every time from `T` on
  have back (d : Nat) (hd : T + d ≤ evtTime r i) (ha : r.1.awake y (T + d) = true) :
      r.1.awake y T = true := by
    induction d with
    | zero => simpa using ha
    | succ d ih =>
      push_cast at hd ha
      rw [← add_assoc] at hd ha
      refine ih (by linarith) (Bool.not_eq_false _ |>.mp fun h => hno _ ?_ hd ⟨ha, ?_⟩)
      · have : (0 : Time) ≤ d := Int.natCast_nonneg d
        linarith
      · rwa [add_sub_cancel_right]
  have hd : T + ((evtTime r i - T).toNat : Time) = evtTime r i := by
    rw [Int.toNat_of_nonneg (by linarith)]
    ring
  exact List.mem_iff_getElem?.mp (hv.tick_total y T hT0 (hTi.trans hH)
    (fun hf => hh (r.2.point.faultyAt_mono hTi hf)) (back _ hd.le (by rwa [hd])))

end Run

end Family

end Consensus.EpbsGoldilocks

end
