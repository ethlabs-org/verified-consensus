module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTally
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.CallLog
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.EventInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

public section

namespace Consensus.EpbsGoldilocks

open Family CallLog

/-- No entry of `es` is a tick call, and the finality entries among them keep the tallies. -/
private def NoTick {sp : Goldilocks.AC.ACParams} (es : List (LogEntry sp)) : Prop :=
  ∀ e ∈ es, match e.cut with
  | .ac ℓ => ℓ.call ≠ .tick
  | .fg _ => e.acPost.tallies = e.acPre.tallies

private theorem NoTick.nil {sp : Goldilocks.AC.ACParams} : NoTick ([] : List (LogEntry sp)) :=
  fun _ h => (List.not_mem_nil h).elim

private theorem NoTick.append {sp : Goldilocks.AC.ACParams} {a b : List (LogEntry sp)}
    (ha : NoTick a) (hb : NoTick b) : NoTick (a ++ b) :=
  fun e he => (List.mem_append.mp he).elim (ha e) (hb e)

private theorem noTick {sp : Goldilocks.AC.ACParams} {es : List (LogEntry sp)} {T D}
    (h : ∀ e ∈ es, CallEntry T D e) (hD : ∀ t, ¬ D (.tick t)) : NoTick es := fun e he => by
  cases h e he with
  | tick k st t _ hd => exact (hD t hd).elim
  | fgBlock | attestation | attest => rfl
  | _ => exact nofun

section Engine

variable {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
  (ρ : Model.Run (epbsFamily ep) E) (y : V) (L₀ : Local ep (Model.pubOf E))

private theorem release_noTick (d nd cs) :
    NoTick (sp := params L₀) (releaseAllLog ρ y d nd cs).2 :=
  noTick (releaseAllLog_entry ρ y d nd cs) nofun

private theorem duties_noTick (nd) (ds : List Duty) (hd : ∀ u, .tick u ∉ ds) :
    NoTick (sp := params L₀) (runDutiesLog ρ y nd ds).2 :=
  noTick (runDutiesLog_entry ρ y nd ds) hd

end Engine

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

/-- `e` is the call of the tick duty of `y` at event `i`: it reads the node at the cut. -/
private def NativeTick (r : (epbsSystem ep V).Run) (y : V) (i : Nat)
    (e : LogEntry (params (Reads.atCut r y i))) : Prop :=
  ∃ t, r.2.events[i]? = some (.tick y t) ∧
    e.acPre = {(Reads.atCut r y i).node.ac with
      input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} ∧
    ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y i).node

private def TickFirst (r : (epbsSystem ep V).Run) (y : V) (i : Nat)
    (log : List (LogEntry (params (Reads.atCut r y i)))) : Prop :=
  NoTick log ∨ ∃ e es, log = e :: es ∧ NativeTick r y i e ∧ NoTick es

private theorem tickLog_first {y : V} {i : Nat} {t : Time}
    (he : r.2.events[i]? = some (.tick y t)) :
    TickFirst r y i (tickLog r.2 (r.2.stateBefore i y) y t).2 := by
  by_cases hw : r.1.awake y t = true
  swap
  · rw [tickLog_of_asleep hw]
    exact .inl NoTick.nil
  let ds := ((Model.protoOf (epbsFamily ep) r.1).duties t).tail
  let start : EngineNode ep r.1 := ⟨(Model.protoOf (epbsFamily ep) r.1).clock
    (r.2.stateBefore i y).st t (Model.mempool r.2.inbox y t), (r.2.stateBefore i y).seen⟩
  have htail : ∀ u, Duty.tick u ∉ ds := fun u hd => by
    change .tick u ∈ ((if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then
      [.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
      (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then
        [.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++
      [.receive t, .release, .attest, .retry] : List Duty) at hd
    split_ifs at hd <;> simp at hd
  have hrest nd := duties_noTick r.2 y (Reads.atCut r y i) nd ds htail
  have hrel d nd cs := release_noTick r.2 y (Reads.atCut r y i) d nd cs
  obtain ⟨nd, cs, hlog⟩ : ∃ nd cs, (tickLog r.2 (r.2.stateBefore i y) y t).2 =
      (runDutiesLog r.2 y start (.tick t :: ds)).2 ++ (releaseAllLog r.2 y none nd cs).2 := by
    unfold tickLog
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
    exact ⟨_, _, rfl⟩
  rw [hlog]
  rw (config := {transparency := .default}) [runDutiesLog_cons]
  unfold dutyStepLog
  dsimp only
  split
  · rw [show (actLog start.st (.tick t)).2 = [_] from rfl, List.singleton_append,
      List.cons_append, List.cons_append]
    refine .inr ⟨_, _, rfl, ⟨t, he, rfl, _, rfl, rfl⟩, NoTick.append (NoTick.append ?_ ?_) ?_⟩
    exacts [hrel _ _ _, hrest _, hrel _ _ _]
  · refine .inl (NoTick.append (NoTick.append NoTick.nil ?_) ?_)
    exacts [hrest _, hrel _ _ _]

/-- An event log is a tick-free list, possibly after the entry of the tick duty. -/
private theorem eventLog_ticks (r : (epbsSystem ep V).Run) (y : V) (i : Nat) :
    TickFirst r y i (eventLog r y i) := by
  refine next_cut_cases (r := r) (I := fun _ => TickFirst r y i) (.inl NoTick.nil)
    (fun _ => tickLog_first) (fun o t _ => .inl ?_) fun t _ => .inl fun e he => ?_
  · unfold deliverLog
    dsimp only
    refine NoTick.append (duties_noTick _ _ _ _ _ fun u hd => ?_) (release_noTick _ _ _ _ _ _)
    change .tick u ∈ ([.receive t, .release] : List Duty) at hd
    simp at hd
  · rcases List.mem_singleton.mp he with rfl
    exact nofun

/-- **The native logged tick sits at index 0.** An AC tick entry of an event's log is the
log's first entry, and the event is that validator's tick. -/
theorem eventLog_tick_index {y : V} {j p : Nat} {e : LogEntry (params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))}
    (hp : (eventLog r y j)[p]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .tick) :
    p = 0 ∧ ∃ t, r.2.events[j]? = some (.tick y t) := by
  have notick {es : List (LogEntry (params (Reads.atCut r y j)))} (h : NoTick es)
      (hm : e ∈ es) : False := by
    have h' := h e hm
    rw [hc] at h'
    exact h' ht
  rcases eventLog_ticks r y j with h | ⟨x, es, hs, ⟨t, he, -⟩, h⟩
  · exact (notick h (List.mem_of_getElem? hp)).elim
  · rw [hs] at hp
    cases p with
    | zero => exact ⟨rfl, t, he⟩
    | succ p => exact (notick h (List.mem_of_getElem? hp)).elim

/-- **A logged tick call is the event's native tick**: the event is a tick of `y`, the call's
pre-state is the node's AC state at the cut with the tick's input, and its frame is the node's
frame at the cut. -/
theorem tick_entry_native {y : V} {i : Nat} {e : LogEntry (params (Reads.atCut r y i))}
    (he : e ∈ eventLog r y i) {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y i)))}
    (hc : e.cut = .ac ℓ) (ht : ℓ.call = .tick) :
    ∃ t, r.2.events[i]? = some (.tick y t) ∧
      e.acPre = {(Reads.atCut r y i).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} ∧
      ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y i).node := by
  have notick {es : List (LogEntry (params (Reads.atCut r y i)))} (h : NoTick es)
      (hm : e ∈ es) : False := by
    have h' := h e hm
    rw [hc] at h'
    exact h' ht
  rcases eventLog_ticks r y i with h | ⟨x, es, hs, ⟨t, htick, hpre, ℓ', hc', hframe⟩, h⟩
  · exact (notick h he).elim
  · rcases List.mem_cons.mp (hs ▸ he) with rfl | hm
    · cases hc.symm.trans hc'
      exact ⟨t, htick, hpre, hframe⟩
    · exact (notick h hm).elim

/-- A regular tally that a tick call adds at the regular phase is the one of its regular
confirmation: the only other tally that the call may add is a voter's. -/
private theorem regular_of_tick {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Ψ : Frame sp.n}
    {t : Time} {s : Nat} {k : Fin sp.n} (hjoin : AC.joined sp (eraseState A) t)
    (hslot : sp.slot t = s + 1) (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) {qs : List (Tally sp.n)}
    (hqs : ((epbsAC sp).step k A Ψ t .tick).1.tallies = qs ++ A.tallies) {q : Tally sp.n}
    (hq : q ∈ qs) (kind : q.kind = .regular) :
    q = ⟨.regular, eraseFrame Ψ, t, s, {(eraseState A).headView (eraseFrame Ψ) s ⊤ with support :=
      ((eraseState A).headView (eraseFrame Ψ) s
        (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support}, none, none, none⟩ := by
  obtain ⟨qs', h, voter⟩ := AC.tick_regular_tally_voter (Φ := eraseFrame Ψ) k hjoin hslot ht
  have hprefix : qs = qs' ++ [_] :=
    List.append_cancel_right (hqs.symm.trans (h.trans (List.append_cons ..)))
  rcases List.mem_append.mp (hprefix ▸ hq) with hq | hq
  · rw [voter q hq] at kind
    cases kind
  · exact List.mem_singleton.mp hq

/-- A finality entry of an event's log keeps the tallies. -/
private theorem eventLog_fg_tallies {y : V} {i : Nat} {e : LogEntry (params (Reads.atCut r y i))}
    (he : e ∈ eventLog r y i) {c} (hc : e.cut = .fg c) : e.acPost.tallies = e.acPre.tallies := by
  have key {es : List (LogEntry (params (Reads.atCut r y i)))} (h : NoTick es) (hm : e ∈ es) :
      e.acPost.tallies = e.acPre.tallies := by
    have h' := h e hm
    rwa [hc] at h'
  rcases eventLog_ticks r y i with h | ⟨x, es, hs, ⟨_, _, _, _, hx, _⟩, h⟩
  · exact key h he
  · rcases List.mem_cons.mp (hs ▸ he) with rfl | hm
    · cases hc.symm.trans hx
    · exact key h hm

/-- Every regular tally is the single regular tally from the event's native tick.
The named premises are the indexed tally trace and exact AC replay interfaces. -/
theorem regularTally_native {y : V} {i : Nat} {q : Tally (Fintype.card V)}
    (indexedTallies : q ∈ Reads.talliesAt r y i ↔
      ∃ (p : Nat) (e : LogEntry (params (Reads.atCut r y i))),
        (eventLog r y i)[p]? = some e ∧
        q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (replayAC : ∀ {e : LogEntry (params (Reads.atCut r y i))}, e ∈ eventLog r y i →
      ∀ {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y i)))}, e.cut = .ac ℓ →
      ∃ self, (epbsAC (params (Reads.atCut r y i))).step self e.acPre ℓ.frame
        (evtTime r i) ℓ.call = (e.acPost, ℓ.emits))
    (hq : q ∈ Reads.talliesAt r y i) (hkind : q.kind = .regular) :
    let L := Reads.atCut r y i
    let sp := params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    ∃ t s, r.2.events[i]? = some (.tick y t) ∧ AC.joined sp A t ∧
      sp.slot t = s + 1 ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ ∧
      q = ⟨.regular, Φ, t, s,
        {A.headView Φ s ⊤ with support :=
          (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support},
        none, none, none⟩ := by
  classical
  intro L sp A Φ
  obtain ⟨_, e, he, hm⟩ := indexedTallies.mp hq
  have hlog := List.mem_of_getElem? he
  have kept (h : e.acPost.tallies = e.acPre.tallies) : False := by
    rw [h, Nat.sub_self, List.take_zero] at hm
    cases hm
  cases hc : e.cut with
  | fg _ => exact (kept (eventLog_fg_tallies hlog hc)).elim
  | ac ℓ =>
    obtain ⟨k, replay⟩ := replayAC hlog hc
    by_cases hr : ℓ.call = .restart
    · rw [hr] at replay
      exact (kept (congrArg (fun z => z.1.tallies) replay).symm).elim
    obtain ⟨qs, hqs, hreg⟩ := AC.regular_step e.acPre ℓ.frame (evtTime r i) k ℓ.call hr
    have hqs' : e.acPost.tallies = qs ++ e.acPre.tallies :=
      (congrArg (fun z => z.1.tallies) replay).symm.trans hqs
    rw [hqs', List.length_append, Nat.add_sub_cancel, List.take_left] at hm
    obtain ⟨htick, htime, hreg⟩ := hreg q hm hkind
    obtain ⟨t, ht, hpre, hframe⟩ := tick_entry_native hlog hc htick
    have hstamp : evtTime r i = t := evtTime_of_getElem ht
    obtain ⟨hclock, hjoin, -⟩ := AC.regTally_iff.mp hreg
    rw [htime, hstamp] at hclock
    rw [htime, hstamp] at hjoin
    have hΔ := sp.toParams.hΔ
    have hs : sp.slot t = q.slot + 1 := by
      refine ProtocolBlocks.slot_of_mem sp (q.slot + 1) ?_ ?_ <;>
        simp only [hclock, Goldilocks.AC.ACParams.ts, Nat.cast_add, Nat.cast_one] <;>
        linarith only [hΔ]
    have htphase : t = sp.ts (sp.slot t) + 2 * sp.Δ := by rw [hs]; exact hclock
    refine ⟨t, q.slot, ht, by rw [hpre] at hjoin; exact hjoin, hs, htphase, ?_⟩
    rw [htick, hstamp, hframe] at hqs
    refine (regular_of_tick hjoin hs htphase hqs hm hkind).trans ?_
    rw [hpre]
    rfl

end Consensus.EpbsGoldilocks

end
