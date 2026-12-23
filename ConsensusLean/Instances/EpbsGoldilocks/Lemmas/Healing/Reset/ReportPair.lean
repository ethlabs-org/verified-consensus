module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Engine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientStep
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.FinalityPair
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.ClientSteps
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

public section

/-! # The FG attempt paired with a logged report

Only the public attest duty calls `ac_to_fg`, and it logs the FG attempt on the returned
beacon immediately after the report. That duty runs only in a tick, at the tick's time,
so recomputing the report at the event time gives the logged return. `event_report` states this
once for the whole log of an event; the rest of the file reads it. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Family Wire

/-- The entry is an `ac_to_fg` report or an FG signing attempt. -/
private def Reporting {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) : Prop :=
  (∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .toFG) ∨ ∃ B opt, e.cut = .fg (.attest B opt)

private theorem not_reporting {sp : Goldilocks.AC.ACParams} {log : List (LogEntry sp)} {T D}
    (h : ∀ e ∈ log, CallLog.CallEntry T D e) (hD : ¬ D .attest) :
    ∀ e ∈ log, ¬ Reporting e := fun e he hr => by
  cases h e he with
  | toFG _ _ _ _ hd | attest _ _ _ hd => exact hD hd
  | _ =>
    rcases hr with ⟨_, hc, ht⟩ | ⟨_, _, hc⟩ <;> cases hc
    all_goals cases ht

/-- The entries that report lie in the part of the log between two parts without one. -/
private theorem reporting_index {sp : Goldilocks.AC.ACParams} {a b c : List (LogEntry sp)}
    (ha : ∀ e ∈ a, ¬ Reporting e) (hc : ∀ e ∈ c, ¬ Reporting e) {q : Nat} {e}
    (h : (a ++ (b ++ c))[q]? = some e) (he : Reporting e) :
    a.length ≤ q ∧ q < a.length + b.length := by
  constructor <;> by_contra hq
  · rw [List.getElem?_append_left (by omega)] at h
    exact ha e (List.mem_of_getElem? h) he
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at h
    exact hc e (List.mem_of_getElem? h) he

section Local

variable {ep : EpbsParams} {p : Model.Public}

/-- **The attest duty** does nothing off the public grid. At a public time it logs its report, then
the FG attempt on the beacon that the report returns. A signature is recorded and sent. -/
private theorem actLog_attest (L : Local ep p) :
    let A := CallLog.actLog L .attest
    let R := ((epbsAC (params L)).toFG L.node.ac L.node.fg.toFrame L.time).2
    (A.2 = [] ∧ A.1.1.node.record = L.node.record) ∨
    ∃ e, e.cut = .ac ⟨.toFG, L.node.fg.toFrame, []⟩ ∧ e.acPre = L.node.ac ∧
      ((R = none ∧ A.2 = [e] ∧ A.1.1.node.record = L.node.record) ∨
      ∃ B opt e', R = some B ∧ A.2 = [e, e'] ∧ e'.cut = .fg (.attest B opt) ∧
        opt = (L.node.fg.attest L.node.record L.key B).map Prod.fst ∧
        A.1.1.node.record = opt.elim L.node.record L.node.record.recordAtt ∧
        A.1.2 = opt.toList.map fun a => (.data (.fg a), [])) := by
  classical
  dsimp only
  unfold CallLog.actLog
  by_cases hp : ¬ (params L).toParams.IsPublic L.time
  · rw [ite_eq_left hp]
    exact .inl ⟨rfl, rfl⟩
  rw [ite_eq_right hp]
  dsimp only
  refine .inr ⟨CallLog.acEntry (.duty .attest) L.key L.node L.time .toFG, rfl, rfl, ?_⟩
  split
  · rename_i hR
    exact .inl ⟨hR, rfl, rfl⟩
  rename_i B hR
  dsimp only
  generalize ha : (Node.acToFG L.node L.time).1.fg.attest _ L.key B = x
  have ha : L.node.fg.attest L.node.record L.key B = x := ha
  rcases x with _ | ⟨a, rec⟩ <;> refine .inr ⟨B, _, _, hR, rfl, rfl, by rw [ha], ?_, rfl⟩
  · rfl
  · exact (FG.Record.createAtt_some ha).2.1

/-- After the calls `ℓ₀`, handling objects and every duty but `attest` make no report and keep the
key and the signing record. The clock is at a time `T`. -/
private theorem quiet_inv {L₀ : Local ep p} {T : Time → Prop} {D : Duty → Prop}
    (hT : ∀ u, D (.receive u) → T u) (hD : ¬ D .attest) (ℓ₀ : List (LogEntry (params L₀)))
    (k : Fin p.n) (Λ : FG.Record) :
    LogDutyInv L₀ D AnyObj fun L ℓ => (T L.time ∧ L.key = k ∧ L.node.record = Λ) ∧
      ∃ post, ℓ = ℓ₀ ++ post ∧ ∀ e ∈ post, ¬ Reporting e where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h
  start u hd h := ⟨⟨hT u hd, h.1.2⟩, h.2⟩
  step {L _ _ ℓ'} s := fun ⟨hs, post, h, hp⟩ => by
    have hq : ∀ e ∈ ℓ', ¬ Reporting e := not_reporting ((CallLog.callEntry_inv
      (T := fun _ => True) (D := fun _ => False) (fun _ _ => trivial) L).step s
        ⟨trivial, List.forall_mem_nil _⟩).2 id
    refine ⟨?_, post ++ ℓ', by rw [h, List.append_assoc], List.forall_mem_append.mpr ⟨hp, hq⟩⟩
    cases s with
    | block o ds B d _ _ _ _ hlt =>
      refine ⟨hs.1, hs.2.1, .trans ?_ hs.2.2⟩
      rcases CallLog.onBlock_cases (S := declared L d) hlt with ⟨_, h⟩ | ⟨_, _, h⟩ <;>
        exact congrArg (fun x => x.1.record) h
    | _ => exact hs
  own {L _ _ _ ℓ'} s hd := fun ⟨hs, post, h, hp⟩ => by
    have hq : ∀ e ∈ ℓ', ¬ Reporting e := not_reporting ((CallLog.callEntry_inv
      (T := fun _ => True) (D := D) (fun _ _ => trivial) L).own s hd
        ⟨trivial, List.forall_mem_nil _⟩).2 hD
    refine ⟨?_, post ++ ℓ', by rw [h, List.append_assoc], List.forall_mem_append.mpr ⟨hp, hq⟩⟩
    cases s with
    | toFG | record => exact (hD hd).elim
    | _ => exact hs

end Local

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The node of `y` at the start of its tick at event `i`. -/
private noncomputable abbrev clocked (r : (epbsSystem ep V).Run) (y : V) (i : Nat) :
    CallLog.EngineNode ep r.1 :=
  ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i y).st (evtTime r i)
    (Model.mempool r.2.inbox y (evtTime r i)), (r.2.stateBefore i y).seen⟩

/-- Event `i` is an awake tick of `y` that runs the attest duty after the duties `pre`. -/
private structure AttestTick (r : (epbsSystem ep V).Run) (y : V) (i : Nat) (pre : List Duty) :
    Prop where
  event : r.2.events[i]? = some (.tick y (evtTime r i))
  awake : r.1.awake y (evtTime r i) = true
  sel : r.2.ownKey y ∈ r.2.sel .fg
  duties : (Model.protoOf (epbsFamily ep) r.1).duties (evtTime r i) = pre ++ [.attest, .retry]
  before : ∀ d ∈ pre, d ≠ .attest

/-- The log of an event is that of its attest duty between two parts without a report. -/
private theorem event_attest (y : V) (i : Nat) :
    ((∀ e ∈ eventLog r y i, ¬ Reporting e) ∧
      (Reads.atCut r y (i + 1)).node.record = (Reads.atCut r y i).node.record) ∨
    ∃ pre, AttestTick r y i pre ∧
      let m := CallLog.runDutiesLog r.2 y (clocked r y i) pre
      let A := CallLog.actLog m.1.1.st .attest
      (m.1.1.st.time = evtTime r i ∧ m.1.1.st.key = (Reads.atCut r y i).key ∧
        m.1.1.st.node.record = (Reads.atCut r y i).node.record) ∧
      (∀ e ∈ m.2, ¬ Reporting e) ∧ ∃ post, (∀ e ∈ post, ¬ Reporting e) ∧
        eventLog r y i = m.2 ++ (A.2 ++ post) ∧
        (Reads.atCut r y (i + 1)).node.record = A.1.1.node.record := by
  have ok : CallLog.DigestsOk r.2 AnyObj := (CallLog.digestsOk_iff _ _).mpr fun _ _ _ => trivial
  refine CallLog.next_cut_cases (r := r) (I := fun U ℓ => ((∀ e ∈ ℓ, ¬ Reporting e) ∧
    U.node.record = (Reads.atCut r y i).node.record) ∨ ∃ pre, AttestTick r y i pre ∧
      let m := CallLog.runDutiesLog r.2 y (clocked r y i) pre
      let A := CallLog.actLog m.1.1.st .attest
      (m.1.1.st.time = evtTime r i ∧ m.1.1.st.key = (Reads.atCut r y i).key ∧
        m.1.1.st.node.record = (Reads.atCut r y i).node.record) ∧
      (∀ e ∈ m.2, ¬ Reporting e) ∧ ∃ post, (∀ e ∈ post, ¬ Reporting e) ∧
        ℓ = m.2 ++ (A.2 ++ post) ∧ U.node.record = A.1.1.node.record)
    (.inl ⟨List.forall_mem_nil _, rfl⟩) (fun t he => ?_) (fun o t _ => .inl ?_)
    fun t _ => .inl ⟨?_, rfl⟩
  · obtain rfl : evtTime r i = t := evtTime_of_getElem he
    by_cases hw : r.1.awake y (evtTime r i) = true
    swap
    · rw [CallLog.tickLog_of_asleep hw]
      exact .inl ⟨List.forall_mem_nil _, rfl⟩
    obtain ⟨(pre : List Duty), hds, hpre⟩ := FGProjection.Calls.duties_split (E := r.1) (ep := ep)
      (Fintype.card_pos_iff.mpr ⟨y⟩) (evtTime r i)
    have ind {T : Time → Prop} (hT : T (evtTime r i)) (ℓ₀ k Λ) :=
      (quiet_inv (L₀ := (r.2.stateBefore i y).st) (T := T)
        (D := fun d => d ≠ .attest ∧ DutyAt (evtTime r i) d)
        (fun u h => h.2 u (.inr rfl) ▸ hT) (fun h => h.1 rfl) ℓ₀ k Λ).eventInd (y := y) ok
    let m := CallLog.runDutiesLog r.2 y (clocked r y i) pre
    have hm := (ind (T := (· = evtTime r i)) rfl [] _ _).duties pre
      (fun d hd => ⟨(hpre d hd).1, duties_at (.inl (hds ▸ List.mem_append_left _ hd))⟩)
      ((clocked r y i, []), []) ⟨⟨rfl, rfl, rfl⟩, [], rfl, List.forall_mem_nil _⟩
    unfold CallLog.tickLog
    dsimp only
    rw [ite_eq_left hw, hds]
    -- after the attest duty, the retry and the gossip are quiet
    let P := Model.protoOf (epbsFamily ep) r.1
    let z := CallLog.dutyStepLog r.2 y m.1.1 .attest
    let w := CallLog.runDutiesLog r.2 y (clocked r y i) (pre ++ [.attest, .retry])
    have rest {ℓ₀ k Λ} (hz : (True ∧ z.1.1.st.key = k ∧ z.1.1.st.node.record = Λ) ∧
        ∃ post, m.2 ++ z.2 = ℓ₀ ++ post ∧ ∀ e ∈ post, ¬ Reporting e) :=
      (ind (T := fun _ => True) trivial ℓ₀ k Λ).releaseAll none
        (Model.gossipCandidates P w.1.1.st (evtTime r i)) w.1.1 w.1.2 w.2 (by
          have := (ind (T := fun _ => True) trivial ℓ₀ k Λ).duties [.retry]
            (List.forall_mem_singleton.mpr ⟨nofun, fun _ h => h.elim nofun nofun⟩)
            ((z.1.1, m.1.2 ++ z.1.2), m.2 ++ z.2) hz
          dsimp only [w]
          unfold CallLog.runDutiesLog CallLog.foldLog
          rw [List.foldl_append]
          exact this)
    obtain ⟨hs, _, h₀, hq₀⟩ := hm
    have hq₀ : ∀ e ∈ m.2, ¬ Reporting e := h₀ ▸ hq₀
    have hstep := CallLog.dutyStepLog_msgs r.2 y m.1.1 .attest
    by_cases hsel : r.2.ownKey y ∈ r.2.sel .fg
    · rw [ite_eq_left (show r.2.ownKey y ∈ r.2.sel (P.role .attest) from hsel)] at hstep
      let a := CallLog.actLog m.1.1.st .attest
      obtain ⟨⟨-, -, hΛ⟩, post, hp, hq⟩ := rest (ℓ₀ := m.2 ++ a.2) (k := a.1.1.key)
        (Λ := a.1.1.node.record) (by
          have := (ind (T := fun _ => True) trivial (m.2 ++ a.2) _ _).releaseAll (some .attest)
            (r.2.signedMsgs y .attest a.1.2) ⟨a.1.1, m.1.1.seen⟩ [] (m.2 ++ a.2)
            ⟨⟨trivial, rfl, rfl⟩, [], (List.append_nil _).symm, List.forall_mem_nil _⟩
          rw [List.append_assoc] at this
          dsimp only [z]
          rw [hstep]
          exact this)
      exact .inr ⟨pre, ⟨he, hw, hsel, hds, fun d hd => (hpre d hd).1⟩, hs, hq₀, post, hq,
        hp.trans (List.append_assoc _ _ _), hΛ⟩
    · rw [ite_eq_right (show r.2.ownKey y ∉ r.2.sel (P.role .attest) from hsel)] at hstep
      obtain ⟨⟨-, -, hΛ⟩, post, hp, hq⟩ := rest (ℓ₀ := []) (by
        dsimp only [z]
        rw [hstep]
        exact ⟨⟨trivial, rfl, hs.2.2⟩, m.2, List.append_nil _, hq₀⟩)
      exact .inl ⟨hp ▸ hq, hΛ⟩
  · obtain ⟨⟨-, -, h⟩, post, hp, hq⟩ := ((quiet_inv (L₀ := (r.2.stateBefore i y).st)
      (T := fun _ => True) (D := (· ≠ .attest)) (fun _ _ => trivial) (fun h => h rfl) [] _
        _).eventInd (y := y) ok).deliver (o := o) (t := t)
          (List.forall_mem_cons.mpr ⟨nofun, List.forall_mem_singleton.mpr nofun⟩)
          ⟨⟨trivial, rfl, rfl⟩, [], rfl, List.forall_mem_nil _⟩
    exact ⟨hp ▸ hq, h⟩
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    rintro (⟨_, hc, ht⟩ | ⟨_, _, hc⟩) <;> cases hc
    cases ht

/-- An AC call or an FG attempt does not write the FG store. -/
private theorem fgBeforeCall_succ_of_reporting {y : V} {i q : Nat} {e}
    (he : (eventLog r y i)[q]? = some e) (hr : Reporting e) :
    fgBeforeCall r y i (q + 1) = fgBeforeCall r y i q := by
  unfold fgBeforeCall
  rw [List.take_add_one, he, Option.toList_some, List.foldl_append]
  rcases hr with ⟨_, hc, -⟩ | ⟨_, _, hc⟩ <;> simp [hc]

/-- The attestation that the attest duty sends is released: it carries nothing. -/
private theorem AttestTick.released {y : V} {i : Nat} {pre} (hT : AttestTick r y i pre) {a}
    (h : (Family.act (r.2.runDuties y (clocked r y i) pre).1.st .attest).2 =
      [(.data (.fg a), [])]) :
    ∃ o ∈ r.2.releasesAt i, o.msg = .data (.fg a) ∧ o.auth = .signed (r.2.ownKey y) .fg ∧
      o.carried = [] := by
  have hsel : r.2.ownKey y ∈ r.2.sel ((Model.protoOf (epbsFamily ep) r.1).role .attest) := hT.sel
  let o : (Model.protoOf (epbsFamily ep) r.1).Object :=
    .mk (.signed (r.2.ownKey y) .fg) (.data (.fg a)) []
  have hs : r.2.signedMsgs y .attest [(.data (.fg a), [])] = [o] := by
    rw (config := {transparency := .default}) [Model.Run.signedMsgs_eq, ite_eq_left hsel]
    exact List.filterMap_cons_some (ite_eq_left hT.sel)
  refine ⟨o, ?_, rfl, rfl, rfl⟩
  simp only [Model.Run.releasesAt, hT.event]
  rw (config := {transparency := .default}) [r.2.tick_of_awake _ y _ hT.awake, hT.duties,
    r.2.runDuties_append]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw (config := {transparency := .default}) [r.2.runDuties_cons]
  refine List.mem_append_left _ ?_
  rw (config := {transparency := .default}) [r.2.dutyStep_msgs, ite_eq_left hsel, h, hs]
  unfold Model.releaseAll
  rw [ite_eq_left (by simp [Model.releasable, show o.carried = [] from rfl])]
  exact List.mem_cons_self

/-- **The report of an event.** An event reports nothing and keeps the signing record, or it is an
awake tick with one report, at index `p`, on the store and the AC state after the duties `pre`
before `attest`. If the report returns a beacon, the FG attempt on it follows at `p + 1`: it is the
client's answer with the record and key at the start of the event, and a signature is recorded and
released. -/
private theorem event_report (y : V) (i : Nat) :
    let Λ := (Reads.atCut r y i).node.record
    let Λ' := (Reads.atCut r y (i + 1)).node.record
    ((∀ e ∈ eventLog r y i, ¬ Reporting e) ∧ Λ' = Λ) ∨
    ∃ pre p e, AttestTick r y i pre ∧ (eventLog r y i)[p]? = some e ∧
      e.cut = .ac ⟨.toFG, (fgBeforeCall r y i p).toFrame, []⟩ ∧
      e.acPre = (r.2.runDuties y (clocked r y i) pre).1.st.node.ac ∧
      let R := ((epbsAC (Family.params (Reads.atCut r y i))).toFG e.acPre
        (fgBeforeCall r y i p).toFrame (evtTime r i)).2
      ((R = none ∧ (∀ q e, (eventLog r y i)[q]? = some e → Reporting e → q = p) ∧ Λ' = Λ) ∨
      ∃ B opt e', R = some B ∧ (eventLog r y i)[p + 1]? = some e' ∧
        e'.cut = .fg (.attest B opt) ∧
        (∀ q e, (eventLog r y i)[q]? = some e → Reporting e → q = p ∨ q = p + 1) ∧
        opt = ((fgBeforeCall r y i p).attest Λ (Reads.atCut r y i).key B).map Prod.fst ∧
        Λ' = opt.elim Λ Λ.recordAtt ∧
        ∀ a, opt = some a → ∃ o ∈ r.2.releasesAt i, o.msg = .data (.fg a) ∧
          o.auth = .signed (r.2.ownKey y) .fg ∧ o.carried = []) := by
  dsimp only
  rcases event_attest (r := r) y i with h | ⟨pre, hT, ⟨ht, hk, hΛ⟩, hm, post, hp, hlog, hΛ'⟩
  · exact .inl h
  let m := CallLog.runDutiesLog r.2 y (clocked r y i) pre
  have hst : m.1.1.st = (r.2.runDuties y (clocked r y i) pre).1.st :=
    congrArg (fun x => x.1.st) (CallLog.runDutiesLog_state r.2 y (clocked r y i) pre)
  have hfg : fgBeforeCall r y i m.2.length = m.1.1.st.node.fg := by
    unfold fgBeforeCall
    rw [hlog, List.take_left]
    refine Eq.trans ?_ (runDutiesLog_replay r.2 y (clocked r y i) pre)
    congr 1
    funext _ ⟨_, c, _, _⟩
    rcases c with (⟨_, _ | _⟩ | _ | _) | _ <;> rfl
  have at_ {j e} (h : (CallLog.actLog m.1.1.st .attest).2[j]? = some e) :
      (eventLog r y i)[m.2.length + j]? = some e := by
    rw [hlog, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h
  have only {q e} (h : (eventLog r y i)[q]? = some e) (he : Reporting e) : m.2.length ≤ q ∧
      q < m.2.length + (CallLog.actLog m.1.1.st .attest).2.length :=
    reporting_index hm hp (hlog ▸ h) he
  rw [hΛ']
  rcases actLog_attest m.1.1.st with ⟨hA, h⟩ | ⟨e, hc, hpre, h⟩
  · refine .inl ⟨fun e he hr => ?_, h.trans hΛ⟩
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
    have := only hq hr
    rw [hA] at this
    simp only [List.length_nil] at this
    omega
  rw [ht, ← hfg, ← hpre] at h
  rw [← hfg] at hc
  rcases h with ⟨hR, hA, h⟩ | ⟨B, opt, e', hR, hA, hc', hopt, h, hsent⟩ <;> rw [hA] at at_ only
  · refine .inr ⟨pre, _, e, hT, at_ (j := 0) rfl, hc, hst ▸ hpre,
      .inl ⟨hR, fun q e h he => ?_, h.trans hΛ⟩⟩
    have := only h he
    simp only [List.length_singleton] at this
    omega
  · rw [hΛ, hk] at hopt
    refine .inr ⟨pre, _, e, hT, at_ (j := 0) rfl, hc, hst ▸ hpre,
      .inr ⟨B, opt, e', hR, at_ (j := 1) rfl, hc', fun q e h he => ?_, hopt, hΛ ▸ h, ?_⟩⟩
    · have := only h he
      simp only [List.length_cons, List.length_nil] at this
      omega
    rintro a rfl
    exact hT.released (hst ▸ (congrArg Prod.snd (CallLog.actLog_state _ _)).symm.trans hsent)

/-- **A report call**: the tick it is in, its AC pre-state, the FG attempt after it, and that it is
the only one of its event. -/
private theorem toFG_call {y : V} {i p : Nat} {e ℓ} (he : (eventLog r y i)[p]? = some e)
    (hc : e.cut = .ac ℓ) (hcall : ℓ.call = .toFG) :
    ∃ pre, AttestTick r y i pre ∧
      e.acPre = (r.2.runDuties y (clocked r y i) pre).1.st.node.ac ∧
      (∀ B, ((epbsAC (Family.params (Reads.atCut r y i))).toFG e.acPre ℓ.frame
          (evtTime r i)).2 = some B →
        ∃ e' opt, (eventLog r y i)[p + 1]? = some e' ∧ e'.cut = .fg (.attest B opt)) ∧
      ∀ q e' ℓ', (eventLog r y i)[q]? = some e' → e'.cut = .ac ℓ' → ℓ'.call = .toFG → p = q := by
  obtain ⟨pre, p', e₀, hT, h₀, hc₀, hpre, h⟩ := (event_report y i).resolve_left fun h =>
    h.1 e (List.mem_of_getElem? he) (.inl ⟨ℓ, hc, hcall⟩)
  have only q e ℓ (he : (eventLog r y i)[q]? = some e) (hc : e.cut = .ac ℓ)
      (ht : ℓ.call = .toFG) : p' = q := by
    rcases h with ⟨-, h, -⟩ | ⟨B, opt, e₁, -, h₁, hc₁, h, -⟩
    · exact (h q e he (.inl ⟨ℓ, hc, ht⟩)).symm
    · refine ((h q e he (.inl ⟨ℓ, hc, ht⟩)).resolve_right ?_).symm
      rintro rfl
      cases h₁.symm.trans he
      cases hc₁.symm.trans hc
  obtain rfl := only p e ℓ he hc hcall
  obtain rfl : e₀ = e := Option.some.inj (h₀.symm.trans he)
  obtain rfl := Cut.ac.inj (hc₀.symm.trans hc)
  refine ⟨pre, hT, hpre, fun B hB => ?_, only⟩
  rcases h with ⟨hn, -⟩ | ⟨B', opt, e₁, hs, h₁, hc₁, -⟩
  · cases hn.symm.trans hB
  · obtain rfl := Option.some.inj (hs.symm.trans hB)
    exact ⟨e₁, opt, h₁, hc₁⟩

/-- **An FG attempt**: the report before it returned its beacon, and it is the client's answer for
that beacon with the record and key at the start of the event. A signature is released. -/
private theorem attest_call {y : V} {i m : Nat} {e B opt} (he : (eventLog r y i)[m]? = some e)
    (hc : e.cut = .fg (.attest B opt)) :
    ∃ q Φ, m = q + 1 ∧ ReportEntry r y i q Φ B ∧
      fgBeforeCall r y i (q + 1) = fgBeforeCall r y i q ∧
      opt = ((fgBeforeCall r y i q).attest (Reads.atCut r y i).node.record
        (Reads.atCut r y i).key B).map Prod.fst ∧
      ∀ a, opt = some a → ∃ t, r.2.SendsAt y i t ∧ ∃ o ∈ r.2.releasesAt i,
        o.msg = .data (.fg a) ∧ o.auth = .signed (r.2.ownKey y) .fg ∧ o.carried = [] := by
  obtain ⟨pre, p, e₀, hT, h₀, hc₀, -, h⟩ := (event_report y i).resolve_left fun h =>
    h.1 e (List.mem_of_getElem? he) (.inr ⟨B, opt, hc⟩)
  have hne : m ≠ p := by
    rintro rfl
    cases h₀.symm.trans he
    cases hc₀.symm.trans hc
  rcases h with ⟨-, h, -⟩ | ⟨B', opt', e₁, hs, h₁, hc₁, h, hopt, -, hrel⟩
  · exact (hne (h m e he (.inr ⟨B, opt, hc⟩))).elim
  obtain rfl := (h m e he (.inr ⟨B, opt, hc⟩)).resolve_left hne
  cases h₁.symm.trans he
  cases hc₁.symm.trans hc
  exact ⟨p, _, rfl, ⟨e₀, h₀, _, hc₀, rfl, rfl, hs⟩,
    fgBeforeCall_succ_of_reporting h₀ (.inl ⟨_, hc₀, rfl⟩), hopt,
    fun a ha => ⟨_, .inl hT.event, hrel a ha⟩⟩

/-- A logged report is immediately followed, in the same event, by the FG attempt on the
returned beacon. The option is the signed row, or `none` when FG refused to sign. -/
private theorem report_attest_pair {y : V} {i p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (h : ReportEntry r y i p Φ E) :
    ∃ e opt, (eventLog r y i)[p+1]? = some e ∧ e.cut = .fg (.attest E opt) := by
  obtain ⟨e, he, ℓ, hc, hcall, rfl, hE⟩ := h
  obtain ⟨-, -, -, h, -⟩ := toFG_call he hc hcall
  exact h E hE

/-- Every FG attempt in an event is the client's answer for its beacon on the store
replayed to that log index, with the record and key at the start of the event: only the
attest duty signs, once per tick, and no earlier call writes the record. -/
theorem attest_entry_answer {y : V} {i q : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} {B opt}
    (he : (eventLog r y i)[q]? = some e) (hc : e.cut = .fg (.attest B opt)) :
    opt = ((fgBeforeCall r y i q).attest (Reads.atCut r y i).node.record
      (Reads.atCut r y i).key B).map Prod.fst := by
  obtain ⟨q, _, rfl, -, hfg, h, -⟩ := attest_call he hc
  rwa [hfg]

private theorem fin_lt_of_attest {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} (hr : st.Reachable acp₀) {Λ Λ' : FG.Record} {k : Fin P.n}
    {src : NodeBlock P ACP} {a : FG.Att P.n} (h : st.attest Λ k src = some (a, Λ')) :
    ∀ p ∈ a.fin, p.1 < a.h := by
  obtain ⟨E, hE, hEr, -⟩ := ProtocolBlocks.source_entry hr src
  unfold Store.attest at h
  rw [← hEr] at h
  obtain ⟨-, -, hh, -, hfin, -⟩ := FG.Record.createAtt_some h
  obtain ⟨c, -, -, -, hc⟩ := Store.chain_state_of_chain P ACP acp₀ st hr E hE
  have inv := FG.chain_invariants P.fg _ _ hc
  intro p hp
  rw [hfin] at hp
  rw [hh]
  have hp' : FG.Record.finalityPair Λ (st.σ E.root) = some p := hp
  unfold FG.Record.finalityPair at hp'
  split_ifs at hp' with hb hper
  · cases hp'
    exact inv.2.2.1
  · rcases FG.Record.foldl_newest_mem_or_initial hp' with h0 | hm
    · cases h0
    · rw [List.mem_filter] at hm
      exact (inv.2.2.2.2.2.2.2.1 p hm.1).2.trans_lt inv.2.2.1

/-- An event keeps the signing record, or it signs a row and records it. -/
private theorem event_record (y : V) (i : Nat) :
    (Reads.atCut r y (i + 1)).node.record = (Reads.atCut r y i).node.record ∨
      ∃ q B a Λ, SignAt r y i a ∧ (fgBeforeCall r y i q).attest (Reads.atCut r y i).node.record
          (Reads.atCut r y i).key B = some (a, Λ) ∧
        (Reads.atCut r y (i + 1)).node.record = (Reads.atCut r y i).node.record.recordAtt a := by
  rcases event_report (r := r) y i with ⟨-, h⟩ |
    ⟨-, p, -, -, -, -, -, ⟨-, -, h⟩ | ⟨B, _ | a, e, -, he, hc, -, hopt, h, -⟩⟩
  · exact .inl h
  · exact .inl h
  · exact .inl h
  · obtain ⟨⟨_, Λ⟩, hatt, rfl⟩ := Option.map_eq_some_iff.mp hopt.symm
    exact .inr ⟨p, B, _, Λ, ⟨B, (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1, e,
      List.mem_of_getElem? he, hc⟩, hatt, h⟩

/-- A property of the signing record that fails at the start was made true by a signature. -/
private theorem exists_writer (y : V) {P : FG.Record → Prop} (h₀ : ¬ P .empty) {i : Nat}
    (h : P (Reads.atCut r y i).node.record) :
    ∃ k < i, ∃ q B a Λ, SignAt r y k a ∧ (fgBeforeCall r y k q).attest
        (Reads.atCut r y k).node.record (Reads.atCut r y k).key B = some (a, Λ) ∧
      ¬ P (Reads.atCut r y k).node.record ∧ P ((Reads.atCut r y k).node.record.recordAtt a) := by
  induction i with
  | zero => exact (h₀ h).elim
  | succ i ih =>
    by_cases hp : P (Reads.atCut r y i).node.record
    · exact (ih hp).imp fun _ ⟨hk, h⟩ => ⟨by omega, h⟩
    rcases event_record (r := r) y i with hr | ⟨q, B, a, Λ, hs, hatt, hr⟩ <;> rw [hr] at h
    · exact (hp h).elim
    · exact ⟨i, by omega, q, B, a, Λ, hs, hatt, hp, h⟩

/-- A recorded first target at a height is kept at every later cut. -/
theorem record_target_mono (y : V) {i j : Nat} (hij : i ≤ j) {h T : Nat}
    (hT : (Reads.atCut r y i).node.record.target h = some T) :
    (Reads.atCut r y j).node.record.target h = some T := by
  induction hij with
  | refl => exact hT
  | @step j _ ih =>
    rcases event_record (r := r) y j with hr | ⟨_, _, a, _, -, -, hr⟩ <;> rw [hr]
    · exact ih
    simp only [FG.Record.recordAtt]
    split
    · rename_i hto
      by_cases hh : h = a.h
      · subst hh
        cases ih.symm.trans hto.2
      · rwa [Function.update_of_ne hh]
    · exact ih

/-- A recorded timeout was written by an own timeout signature with that height pair, made
while a different first target was already recorded at that height. -/
theorem record_timeout_provenance (y : V) (i : Nat) {h T : Nat}
    (hT : T ∈ (Reads.atCut r y i).node.record.timeout h) :
    ∃ k < i, ∃ a, SignAt r y k a ∧ a.h = h ∧ a.T = T ∧
      ∃ T', (Reads.atCut r y k).node.record.target h = some T' ∧ T' ≠ T := by
  obtain ⟨k, hk, _, _, a, _, hs, hatt, hn, hT⟩ := exists_writer (r := r) y
    (P := fun Λ => T ∈ Λ.timeout h) (by simp [FG.Record.empty]) hT
  obtain ⟨-, -, -, -, -, -, hne, -, htimeout⟩ := FG.Record.createAtt_some hatt
  simp only [FG.Record.recordAtt] at hT
  split at hT
  swap
  · exact (hn hT).elim
  rename_i hto
  by_cases hh : h = a.h
  swap
  · exact (hn (by rwa [Function.update_of_ne hh] at hT)).elim
  subst hh
  rw [Function.update_self] at hT
  obtain rfl := (Finset.mem_insert.mp hT).resolve_right hn
  obtain ⟨T', hT'⟩ := Option.ne_none_iff_exists'.mp fun hn => by simp [htimeout.mpr hn] at hto
  exact ⟨k, hk, a, hs, rfl, rfl, T', hT', fun h => hne (h ▸ hT')⟩

/-- **Record provenance.** Every recorded target or timeout at a cut was written by an actual
earlier own signature with that height pair, and every lock by an earlier own signature with
that finality pair, strictly above the locked height. -/
theorem record_provenance (y : V) (i : Nat) :
    (∀ h T, ((Reads.atCut r y i).node.record.target h = some T ∨
        T ∈ (Reads.atCut r y i).node.record.timeout h) →
      ∃ k < i, ∃ a, SignAt r y k a ∧ a.h = h ∧ a.T = T) ∧
    ∀ h T, (Reads.atCut r y i).node.record.lock h = some T →
      ∃ k < i, ∃ a, SignAt r y k a ∧ a.fin = some (h, T) ∧ h < a.h := by
  refine ⟨fun h T hT => ?_, fun h T hT => ?_⟩
  · obtain ⟨k, hk, _, _, a, _, hs, hatt, hn, hT⟩ := exists_writer (r := r) y
      (P := fun Λ => Λ.target h = some T ∨ T ∈ Λ.timeout h) (by simp [FG.Record.empty]) hT
    obtain ⟨-, -, -, -, -, -, -, -, htimeout⟩ := FG.Record.createAtt_some hatt
    exact ⟨k, hk, a, hs, ((FG.Record.recordAtt_entry_iff htimeout.mp).mp hT).resolve_left hn⟩
  · obtain ⟨k, hk, q, _, a, _, hs, hatt, hn, hT⟩ := exists_writer (r := r) y
      (P := fun Λ => Λ.lock h = some T) (by simp [FG.Record.empty]) hT
    have hfin := fin_lt_of_attest (reachable_fgBeforeCall y k q) hatt
    simp only [FG.Record.recordAtt] at hT
    cases hf : a.fin with
    | none => exact (hn (by rwa [hf] at hT)).elim
    | some p =>
      rw [hf] at hT
      by_cases hh : h = p.1
      · subst hh
        obtain rfl : p.2 = T := by simpa using hT
        exact ⟨k, hk, a, hs, hf, hfin p hf⟩
      · exact (hn (by simpa only [Function.update_of_ne hh] using hT)).elim

/-- A logged report leads its reporter to sign its source's entry, now or earlier, unless it
holds a lock elsewhere at that height, written by its own earlier strictly higher row with that
finality pair. Read at the report's own store. -/
theorem report_row_or_higher {y : V} {i p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (h : ReportEntry r y i p Φ E) :
    let fg := fgBeforeCall r y i p
    let σe := fg.σ (fg.σ E.root).Th
    (∃ k ≤ i, ∃ a, SignAt r y k a ∧ a.h = σe.h ∧ a.T = σe.Th) ∨
      ∃ T, T ≠ σe.Th ∧ ∃ k < i, ∃ a, SignAt r y k a ∧ a.fin = some (σe.h, T) ∧ σe.h < a.h := by
  intro fg σe
  obtain ⟨e, opt, he, hc⟩ := report_attest_pair h
  obtain ⟨_, _, hq, -, -, hans, -⟩ := attest_call he hc
  obtain rfl := Nat.succ.inj hq
  obtain ⟨hent, hlock⟩ := record_provenance (r := r) y i
  cases hx : (Reads.atCut r y i).node.record.createAtt (Reads.atCut r y i).key σe with
  | some x =>
    obtain ⟨a, Λ'⟩ := x
    obtain ⟨-, -, haH, haT, -⟩ := FG.Record.createAtt_some hx
    obtain rfl : opt = some a := hans.trans (congrArg (Option.map Prod.fst) hx)
    exact .inl ⟨i, le_rfl, a, ⟨E, (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1, e,
      List.mem_of_getElem? he, hc⟩, haH, haT⟩
  | none =>
    rcases FG.Record.createAtt_eq_none.mp hx with ⟨hl, hne⟩ | ht
    · obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.mp hl
      exact .inr ⟨T, fun h => hne (h ▸ hT), hlock _ T hT⟩
    · obtain ⟨k, hk, h⟩ := hent _ _ ht
      exact .inl ⟨k, hk.le, h⟩

/-- A logged signature is released at its own tick event, as the signer's FG object, signed
by the signer's key in the FG role. -/
theorem signAt_released_signed {y : V} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hs : SignAt r y k a) :
    ∃ t o, r.2.SendsAt y k t ∧ o ∈ r.2.releasesAt k ∧ o.msg = .data (.fg a) ∧
      o.auth = .signed (r.2.ownKey y) .fg ∧ o.carried = [] := by
  obtain ⟨B, -, e, he, hc⟩ := hs
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨_, _, -, -, -, -, h⟩ := attest_call hq hc
  obtain ⟨t, hsend, o, ho, hm⟩ := h a rfl
  exact ⟨t, o, hsend, ho, hm⟩

/-- A logged signature is released at its own tick event, as the signer's FG object. -/
theorem signAt_released {y : V} {k : Nat} {a : FG.Att (Fintype.card V)} (hs : SignAt r y k a) :
    ∃ t o, r.2.SendsAt y k t ∧ o ∈ r.2.releasesAt k ∧ o.msg = .data (.fg a) := by
  obtain ⟨t, o, h1, h2, h3, -⟩ := signAt_released_signed hs
  exact ⟨t, o, h1, h2, h3⟩

/-- An engine event logs at most one `ac_to_fg` report per validator: only the tick's attest
duty calls it, once. -/
theorem report_index_unique {y : V} {i q q' : Nat}
    {e e' : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ ℓ' : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[q]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .toFG)
    (he' : (eventLog r y i)[q']? = some e') (hc' : e'.cut = .ac ℓ') (ht' : ℓ'.call = .toFG) :
    q = q' := by
  obtain ⟨-, -, -, -, h⟩ := toFG_call he hc ht
  exact h q' e' ℓ' he' hc' ht'

/-- **A report call happens at an awake tick of its node**, at the event's time. -/
theorem toFG_call_tick {y : V} {i p : Nat} {e ℓ} (he : (eventLog r y i)[p]? = some e)
    (hc : e.cut = .ac ℓ) (hcall : ℓ.call = .toFG) :
    r.2.events[i]? = some (.tick y (evtTime r i)) ∧ r.1.awake y (evtTime r i) = true := by
  obtain ⟨_, hT, -⟩ := toFG_call he hc hcall
  exact ⟨hT.event, hT.awake⟩

/-- **The pre-call state of a report call.** A logged `toFG` call is in an awake tick of its
node, and its AC pre-state is the node's AC state after the tick's duties before `attest`, run
from the post-clock node (`Family.tickPre`). -/
theorem toFG_call_acPre_tickPre {y : V} {i p : Nat} {e ℓ} (he : (eventLog r y i)[p]? = some e)
    (hc : e.cut = .ac ℓ) (hcall : ℓ.call = .toFG) :
    ∃ t pre, r.2.events[i]? = some (.tick y t) ∧ r.1.awake y t = true ∧
      (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ [.attest, .retry] ∧
      (∀ d ∈ pre, d ≠ .attest) ∧
      e.acPre = (r.2.runDuties y ⟨(Model.protoOf (epbsFamily ep) r.1).clock
        (r.2.stateBefore i y).st t (Model.mempool r.2.inbox y t), (r.2.stateBefore i y).seen⟩
          pre).1.st.node.ac := by
  obtain ⟨pre, hT, hpre, -⟩ := toFG_call he hc hcall
  exact ⟨_, pre, hT.event, hT.awake, hT.duties, hT.before, hpre⟩

/-- **The pre-call state of a report**: `toFG_call_acPre_tickPre` for a `ReportEntry`. -/
theorem report_acPre_tickPre {y : V} {i p : Nat} {Φ : Frame (Fintype.card V)}
    {B : Beacon (Fintype.card V)} (h : ReportEntry r y i p Φ B) :
    ∃ t pre e, r.2.events[i]? = some (.tick y t) ∧ r.1.awake y t = true ∧
      (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ [.attest, .retry] ∧
      (∀ d ∈ pre, d ≠ .attest) ∧ (eventLog r y i)[p]? = some e ∧
      e.acPre = (r.2.runDuties y ⟨(Model.protoOf (epbsFamily ep) r.1).clock
        (r.2.stateBefore i y).st t (Model.mempool r.2.inbox y t), (r.2.stateBefore i y).seen⟩
          pre).1.st.node.ac := by
  obtain ⟨e, he, ℓ, hc, hcall, -⟩ := h
  obtain ⟨t, pre, h1, h2, h3, h4, h5⟩ := toFG_call_acPre_tickPre he hc hcall
  exact ⟨t, pre, e, h1, h2, h3, h4, he, h5⟩

/-- **The report behind a signature.** A logged signature is the FG attempt at `q + 1` paired
with an actual report at `q` in the same event, and its height pair is the entry of the
report's source in the store before the report (which the attempt does not change). -/
theorem signAt_report {x : V} {k : Nat} {a : FG.Att (Fintype.card V)} (hs : SignAt r x k a) :
    ∃ q Φ E, ReportEntry r x k q Φ E ∧
      (∃ e, (eventLog r x k)[q + 1]? = some e ∧ e.cut = .fg (.attest E (some a))) ∧
      fgBeforeCall r x k (q+1) = fgBeforeCall r x k q ∧
      let fg := fgBeforeCall r x k q
      a.h = (fg.σ (fg.σ E.root).Th).h ∧ a.T = (fg.σ (fg.σ E.root).Th).Th := by
  obtain ⟨B, -, e, he, hc⟩ := hs
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨q, Φ, rfl, hrep, hfg, hans, -⟩ := attest_call hm hc
  obtain ⟨⟨_, _⟩, hatt, rfl⟩ := Option.map_eq_some_iff.mp hans.symm
  obtain ⟨-, -, hah, haT, -⟩ := FG.Record.createAtt_some hatt
  exact ⟨q, Φ, B, hrep, ⟨e, hm, hc⟩, hfg, hah, haT⟩

set_option linter.unusedVariables false in
/-- **The frame a report reads.** A logged `ac_to_fg` call reads the frame of the FG store
replayed to its log index. -/
theorem report_frame_eq_replay {y : V} {i q : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[q]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .toFG) :
    ℓ.frame = (fgBeforeCall r y i q).toFrame :=
  acCall_frame_eq_replay he hc

end Consensus.EpbsGoldilocks

end
