module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.RestartBound
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

/-- A ready reader is awake at its query time. -/
private theorem ReadyRead.awake {y : V} {t : Time} (h : ReadyRead ep r y t) :
    r.1.awake y t = true := by
  have hc : 0 ≤ (epbsSystem ep V).cDur (epbsContract ep) r :=
    mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le
  exact h.2.2.2 t (max_le h.1 ((sub_le_self _ zero_le_one).trans (sub_le_self _ hc))) le_rfl

/-- A ready validator on a valid run ticks at the query time, even at the horizon.
Consequently the last cut through that time has that exact stamp and is ready. -/
theorem ReadyRead.readyCut_endCut (hv : (epbsSystem ep V).Valid r)
    {y : V} {t : Time} (h : ReadyRead ep r y t) :
    let j := ((epbsSystem ep V).trace r).endCut t
    r.2.cutTime j = t ∧ ReadyCut r y j := by
  have hv : r.2.ExecutionValid := hv
  let j := ((epbsSystem ep V).trace r).endCut t
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (hv.tick_total y t h.1 h.2.1 h.2.2.1 h.awake)
  have htick : r.2.cutTime (i + 1) = t := by
    simp [Model.Run.cutTime, List.getElem?_eq_getElem hi, he, Model.Event.time]
  have hij : i + 1 ≤ j := Nat.le_findGreatest (Nat.succ_le_of_lt hi) htick.le
  have hj : j ≤ r.2.events.length := Nat.findGreatest_le _
  have hle : r.2.cutTime j ≤ t := Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ t)
    (Nat.succ_le_of_lt hi) htick.le
  have htime : ∀ a b, a ≤ b → b ≤ r.2.events.length → r.2.cutTime a ≤ r.2.cutTime b :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hstamp := le_antisymm hle (htick ▸ htime (i + 1) j hij hj)
  exact ⟨hstamp, hj, hstamp.symm ▸ h.2.2⟩

/-- All events stamped at or before `t` precede the end-of-time read. This includes
the regular confirmation at exactly the six-delay deadline. -/
theorem event_lt_endCut {i : Nat} {t : Time} (hi : i < r.2.events.length)
    (ht : evtTime r i ≤ t) : i < ((epbsSystem ep V).trace r).endCut t := by
  exact lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_findGreatest (Nat.succ_le_of_lt hi) ht)

/-- At the regular confirmation time, the native AC tick writes the previous batch's
locks and record. The simultaneous PTC vote cannot overwrite either. -/
theorem AC.tick_regular_read_fields {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} (self : Fin sp.n)
    (hjoin : joined sp A t) (hslot : sp.slot t = s + 1)
    (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    (tick sp A Φ t self).1.locks = (regular sp A Φ t s).locks ∧
      (tick sp A Φ t self).1.latestConfirmed = (regular sp A Φ t s).latestConfirmed := by
  classical
  have hhead : t ≠ sp.ts (sp.slot t) + sp.Δ := fun he => by
    have hΔ : 0 < sp.Δ := sp.toParams.hΔ
    linarith only [ht, he, hΔ]
  unfold tick
  rw [ite_eq_right (not_not_intro hjoin), ite_eq_right hhead, ite_eq_left ht, hslot]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  split <;> exact ⟨rfl, rfl⟩

/-- The native tick duty is the first component call of a ready reader's event at the query time,
before the tick's own recordings, receives, and retries. -/
private theorem ReadyRead.tick_call (hv : (epbsSystem ep V).Valid r) {y : V} {t : Time}
    (h : ReadyRead ep r y t) : ∃ j, r.2.events[j]? = some (.tick y t) ∧ evtTime r j = t ∧
      let A : State (Fintype.card V) := {(Reads.atCut r y j).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)}
      let Φ := Goldilocks.Node.frame (Reads.atCut r y j).node
      let R := (epbsAC (Family.params (Reads.atCut r y j))).step (Reads.atCut r y j).key A Φ t .tick
      (eventLog r y j)[0]? = some ⟨.duty (.tick t), .ac ⟨.tick, Φ, R.2⟩, A, R.1⟩ := by
  classical
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem (hv.tick_total y t h.1 h.2.1 h.2.2.1 h.awake)
  have he := (List.getElem?_eq_getElem hj).trans (congrArg some he)
  refine ⟨j, he, evtTime_of_getElem he, ?_⟩
  let P := Model.protoOf (epbsFamily ep) r.1
  let start : CallLog.EngineNode ep r.1 :=
    ⟨P.clock (r.2.stateBefore j y).st t (Model.mempool r.2.inbox y t), (r.2.stateBefore j y).seen⟩
  have hd : P.duties t = .tick t :: (P.duties t).tail := rfl
  have hsel : r.2.ownKey y ∈ r.2.sel ((Model.protoOf (epbsFamily ep) r.1).role (.tick t)) :=
    localDuty_selected hv y
  intro A Φ R
  have first : ∃ rest, (CallLog.runDutiesLog r.2 y start (P.duties t)).2 =
      ⟨.duty (.tick t), .ac ⟨.tick, Φ, R.2⟩, A, R.1⟩ :: rest := by
    rw (config := {transparency := .default}) [hd, CallLog.runDutiesLog_cons]
    unfold CallLog.dutyStepLog
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)]
    exact ⟨_, rfl⟩
  obtain ⟨rest, first⟩ := first
  simp only [eventLog, he, CallLog.tickLog, h.awake, ite_true]
  change ((CallLog.runDutiesLog r.2 y start (P.duties t)).2 ++ _)[0]? = _
  rw [first]
  rfl

/-- A ready read supplies a real component call at its deadline, even when the
deadline is the horizon. -/
theorem ReadyRead.exists_call_at (hv : (epbsSystem ep V).Valid r)
    {y : V} {t : Time} (h : ReadyRead ep r y t) :
    ∃ j, IsCall r y j ∧ evtTime r j = t := by
  obtain ⟨j, he, ht, hlog⟩ := h.tick_call hv
  refine ⟨j, ⟨(List.getElem?_eq_some_iff.mp he).1, fun hempty => ?_⟩, ht⟩
  rw [hempty] at hlog
  cases hlog

namespace Family

variable {p : Model.Public}

/-- At the regular phase no message or block runs a HEAD attempt or an optimistic update, so
the call keeps the stored locks and record, though not the frame or the FG store. -/
private theorem input_read_fields {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ)
    (self : Fin sp.n) (c : (epbsAC sp).Call)
    (hc : (∃ m, c = .message m) ∨ ∃ B, c = .block B) :
    let U := ((epbsAC sp).step self A Φ t c).1
    U.locks = A.locks ∧ U.latestConfirmed = A.latestConfirmed := by
  classical
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hoff : ¬ t < sp.ts (sp.slot t) + 2 * sp.Δ := ht.not_lt
  have hhead : sp.ts (sp.slot t) + sp.Δ < t := by linarith only [ht, hΔ]
  have late (U : State sp.n) (Ψ : Frame sp.n) :
      (AC.tryHead sp (AC.optimistic sp U Ψ t) Ψ t self).1 = U := by
    simp [AC.tryHead, AC.optimistic, Confirmation.optimisticSelect, hoff, hhead]
  rcases hc with ⟨m, rfl⟩ | ⟨B, rfl⟩
  · change (let R := (AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState A) t m)
        (eraseFrame Φ) t) (eraseFrame Φ) t self).1
      R.locks = A.locks ∧ R.latestConfirmed = A.latestConfirmed)
    simp only [late]
    cases m <;> dsimp only [AC.receive] <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩
  · change (let U := if ∃ C u, (C,u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root
        then eraseState A
        else {eraseState A with blocks := (eraseBlock B,t) :: (eraseState A).blocks}
      let R := (AC.tryHead sp (AC.optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t self).1
      R.locks = A.locks ∧ R.latestConfirmed = A.latestConfirmed)
    simp only [late]
    split <;> exact ⟨rfl, rfl⟩

/-- `L` is at the clock of `L₀` and stores its locks and record. -/
private def SameRead (L₀ L : Local ep p) : Prop := L.time = L₀.time ∧
  L.node.ac.locks = L₀.node.ac.locks ∧ L.node.ac.latestConfirmed = L₀.node.ac.latestConfirmed

/-- The clock is at a regular phase. -/
private abbrev RegularPhase (L : Local ep p) (t : Time) : Prop :=
  t = (params L).ts ((params L).slot t) + 2 * (params L).Δ

/-- Handling at the regular phase keeps the clock and the read fields. -/
private theorem sameRead_inv {L₀ : Local ep p} (ht : RegularPhase L₀ L₀.time) :
    LocalInv AnyObj (SameRead L₀) where
  pending _ _ _ := trivial
  step {M _ _} s h := by
    refine ⟨by cases s <;> exact h.1, ?_⟩
    have hM : RegularPhase M M.time := by rw [h.1]; exact ht
    cases s with
    | message o m =>
      have hc := input_read_fields (A := M.node.ac) (Φ := Goldilocks.Node.frame M.node) hM M.key
        (.message m) (.inl ⟨m, rfl⟩)
      exact ⟨hc.1.trans h.2.1, hc.2.trans h.2.2⟩
    | block o ds B d =>
      suffices hB : let U := (Goldilocks.Node.onBlock M.key (declared M d).node M.time B).1.ac
          U.locks = M.node.ac.locks ∧ U.latestConfirmed = M.node.ac.latestConfirmed from
        ⟨hB.1.trans h.2.1, hB.2.trans h.2.2⟩
      unfold Goldilocks.Node.onBlock
      split
      · exact ⟨rfl, rfl⟩
      split
      · exact ⟨rfl, rfl⟩
      · rename_i fg _
        exact input_read_fields (A := (declared M d).node.ac)
          (Φ := Goldilocks.Node.frame {(declared M d).node with fg}) hM M.key (.block B)
          (.inr ⟨B, rfl⟩)
    | _ => exact h.2

/-- The duties of an event at `t` after its tick duty, at a regular phase: no proposal is due. -/
private abbrev LaterDuty (t : Time) (d : Duty) : Prop :=
  d = .retry ∨ d = .receive t ∨ d = .release ∨ d = .attest ∨ ∃ s, d = .offer s

private theorem SameRead.act {L₀ L : Local ep p} (h : SameRead L₀ L)
    (ht : RegularPhase L₀ L₀.time) {d : Duty} (hd : LaterDuty L₀.time d) :
    SameRead L₀ (Family.act L d).1 := by
  classical
  rcases hd with rfl | rfl | rfl | rfl | ⟨s, rfl⟩
  · exact (sameRead_inv ht).retry _ h
  · exact (sameRead_inv ht).receive (L := {L with time := L₀.time, inbox := []}) ⟨rfl, h.2⟩
      fun _ _ _ _ => trivial
  · exact (sameRead_inv ht).release h
  all_goals
    unfold Family.act
    dsimp only
    repeat' split
    all_goals exact h

/-- Own recording at the cutoff does not rewrite either AC read field, including
when recording an envelope triggers an observation and retries deferred blocks. -/
theorem recordOwn_regularPhase_read_fields (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat))
    (ht : L.time = (params L).ts ((params L).slot L.time) + 2 * (params L).Δ) :
    let U := recordOwn L o ds
    U.node.ac.locks = L.node.ac.locks ∧ U.node.ac.latestConfirmed = L.node.ac.latestConfirmed :=
  ((sameRead_inv ht).recordAny ⟨rfl, rfl, rfl⟩).2

/-- The duties after the regular tick preserve its read fields. The schedule must
separately rule out a second tick and a proposal, and keep receive at this time. -/
theorem act_regularPhase_read_fields (L : Local ep p) (d : Duty)
    (ht : L.time = (params L).ts ((params L).slot L.time) + 2 * (params L).Δ)
    (hd : d = .retry ∨ d = .receive L.time ∨ d = .release ∨ d = .attest ∨ ∃ s, d = .offer s) :
    let U := (act L d).1
    U.node.ac.locks = L.node.ac.locks ∧ U.node.ac.latestConfirmed = L.node.ac.latestConfirmed :=
  (SameRead.act ⟨rfl, rfl, rfl⟩ ht hd).2

end Family

omit [DecidableEq V] in
open Family in
/-- Running later duties at the regular phase and releasing any candidates keeps the read fields. -/
private theorem sameRead_duties {E : Env V} {ρ : Model.Run (epbsFamily ep) E} {y : V}
    {L₀ : Local ep (Model.pubOf E)}
    (ht : RegularPhase L₀ L₀.time) (ds : List Duty) (hds : ∀ d ∈ ds, LaterDuty L₀.time d) (k)
    (cs : Model.Node (Model.protoOf (epbsFamily ep) E) → _)
    {nd : CallLog.EngineNode ep E} (h : SameRead L₀ nd.st) :
    let U := (ρ.runDuties y nd ds).1
    SameRead L₀ (Model.releaseAll _ ρ.hash k U (cs U)).1.st :=
  Model.releaseAll_invariant (P := Model.protoOf (epbsFamily ep) E) (SameRead L₀) _ _ _ _
    (fun _ _ _ _ h => (sameRead_inv ht).recordAny h)
    (ρ.runDuties_invariant (SameRead L₀) _ _ _ (fun _ d hd h => h.act ht (hds d hd))
      (fun _ _ _ _ h => (sameRead_inv ht).recordAny h) h)

-- The proof no longer needs `[DecidableEq V]`; the statement keeps it because other files use it.
set_option linter.unusedSectionVars false in
/-- From the post-AC state of the first tick duty through the remainder of an
awake tick, the regular locks and record do not change. -/
theorem tick_regularPhase_read_fields (y : V) (nd : CallLog.EngineNode ep r.1) (t : Time)
    (hw : r.1.awake y t = true) (hs : r.2.ownKey y ∈ r.2.sel (.localDuty : Role))
    (ht : t = (Family.params nd.st).ts ((Family.params nd.st).slot t) +
      2 * (Family.params nd.st).Δ) :
    let P := Model.protoOf (epbsFamily ep) r.1
    let A := (Family.act (P.clock nd.st t (Model.mempool r.2.inbox y t)) (.tick t)).1
    let L := (r.2.tick nd y t).1.st
    L.time = t ∧ L.node.ac.locks = A.node.ac.locks ∧
      L.node.ac.latestConfirmed = A.node.ac.latestConfirmed := by
  let P := Model.protoOf (epbsFamily ep) r.1
  let N : CallLog.EngineNode ep r.1 :=
    ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
  let A := (Family.act N.st (.tick t)).1
  have hΔ : 0 < (r.1.ΔAC : Int) := r.1.ΔAC_pos
  have hmod : t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC := by
    have ht' : t = 4 * r.1.ΔAC * ((Family.params nd.st).slot t : Int) + 2 * r.1.ΔAC := ht
    conv_lhs => rw [ht', Int.mul_add_emod_self_left]
    exact Int.emod_eq_of_lt (by linarith only [hΔ]) (by linarith only [hΔ])
  let ds := [Duty.offer ((t / (4 * r.1.ΔAC)).toNat + 1), .receive t, .release, .attest, .retry]
  have hds : P.duties t = .tick t :: ds := by
    change [Duty.tick t] ++
      (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
      (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [.offer ((t / (4 * r.1.ΔAC)).toNat + 1)]
        else []) ++ [.receive t, .release, .attest, .retry] = Duty.tick t :: ds
    have hne : 2 * r.1.ΔAC ≠ 0 := by linarith only [hΔ]
    simp only [hmod, hne, and_false, ite_false, ite_true, List.append_nil, List.cons_append,
      List.nil_append, ds]
  change Family.SameRead A (r.2.tick nd y t).1.st
  rw [r.2.tick_of_awake nd y t hw, hds]
  rw (config := {transparency := .default}) [r.2.runDuties_cons y N (Duty.tick t) ds,
    r.2.dutyStep_eq y N (Duty.tick t),
    ite_eq_left (show r.2.ownKey y ∈ r.2.sel (P.role (.tick t)) from hs)]
  refine sameRead_duties (L₀ := A) ht ds (by simp [ds, A, Family.LaterDuty]; rfl) _
    (fun U => Model.gossipCandidates P U.st t) ?_
  exact Model.releaseAll_invariant (P := P) (Family.SameRead A) _ _ _ _
    (fun _ _ _ _ h => (Family.sameRead_inv ht).recordAny h) ⟨rfl, rfl, rfl⟩

/-- Later events at the cutoff cannot repeat the reader's tick or restart it:
ticks are unique and restarts at that time are ordered before the tick. A delivery then keeps the
read fields, though it may change the FG frame. -/
theorem regularPhase_read_fields_to_endCut (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {t : Time} (he : r.2.events[j]? = some (.tick y t))
    (htime : (Reads.atCut r y (j + 1)).time = t)
    (ht : t = (Family.params (Reads.atCut r y (j + 1))).ts
      ((Family.params (Reads.atCut r y (j + 1))).slot t) +
        2 * (Family.params (Reads.atCut r y (j + 1))).Δ) :
    let c := ((epbsSystem ep V).trace r).endCut t
    let A := Reads.atCut r y (j + 1)
    let L := Reads.atCut r y c
    L.time = t ∧ L.node.ac.locks = A.node.ac.locks ∧
      L.node.ac.latestConfirmed = A.node.ac.latestConfirmed := by
  let c := ((epbsSystem ep V).trace r).endCut t
  let A := Reads.atCut r y (j + 1)
  have valid : r.2.ExecutionValid := hv
  have hstamp : evtTime r j = t := evtTime_of_getElem he
  obtain ⟨hj, hje⟩ := List.getElem?_eq_some_iff.mp he
  have hc : c ≤ r.2.events.length := Nat.findGreatest_le _
  have hjc : j + 1 ≤ c := event_lt_endCut hj hstamp.le
  have hcstamp : r.2.cutTime c ≤ t := Nat.findGreatest_spec
    (P := fun i => r.2.cutTime i ≤ t) (Nat.succ_le_of_lt hj) hstamp.le
  have hA : Family.RegularPhase A A.time := by rw [htime]; exact ht
  suffices keep : ∀ k, j + 1 ≤ k → k ≤ c → Family.SameRead A (Reads.atCut r y k) from
    let h := keep c hjc le_rfl
    ⟨h.1.trans htime, h.2⟩
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => exact fun _ => ⟨rfl, rfl, rfl⟩
  | succ k hjk ih =>
    intro hkc
    have h := ih (Nat.le_of_succ_le hkc)
    have hk : k < r.2.events.length := hkc.trans hc
    have hkt : evtTime r k = t := le_antisymm
      ((((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono _ _ hkc hc).trans
        hcstamp) (hstamp ▸ evtTime_mono hv (Nat.le_of_succ_le hjk) hk)
    have horder := List.pairwise_iff_getElem.mp valid.sorted j k hj hk hjk
    refine CallLog.next_cut_cases (I := fun U _ => Family.SameRead A U) h (fun u hu => ?_)
      (fun o u hu => ?_) fun u hu => ?_ <;>
      obtain rfl : u = t := (evtTime_of_getElem hu).symm.trans hkt
    · have := (List.Nodup.getElem_inj_iff valid.nodup (hi := hj) (hj := hk)).mp
        (hje.trans (List.getElem?_eq_some_iff.mp hu).2.symm)
      omega
    · dsimp only
      rw [CallLog.deliverLog_state, r.2.deliver_eq]
      refine sameRead_duties hA _ (fun d hd => ?_) _
        (fun U => Model.gossipCandidates _ U.st u) h
      rcases List.mem_pair.mp (show d ∈ [Duty.receive u, .release] from hd) with rfl | rfl
      exacts [.inr (.inl (htime ▸ rfl)), .inr (.inr (.inl rfl))]
    · rw [hje, (List.getElem?_eq_some_iff.mp hu).2] at horder
      exact (horder.elim (lt_irrefl _) fun h => (by decide : ¬ (1 : Nat) ≤ 0) h.2).elim

/-- At the regular deadline the end cut reads exactly the locks and record
of call zero. The logged frame still describes that call, not the end cut. -/
theorem regularCall_at_endCut (hv : (epbsSystem ep V).Valid r) {y : V} {t : Time}
    (ready : ReadyRead ep r y t)
    (phase : ∀ j, let sp := Family.params (Reads.atCut r y j)
      t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    ∃ j e ℓ, evtTime r j = t ∧ (eventLog r y j)[0]? = some e ∧
      e.origin = .duty (.tick t) ∧ e.cut = .ac ℓ ∧ ℓ.call = .tick ∧
      e.acPost = ((epbsAC (Family.params (Reads.atCut r y j))).step
        (Reads.atCut r y j).key e.acPre ℓ.frame t .tick).1 ∧
      r.2.events[j]? = some (.tick y t) ∧
      e.acPre = {(Reads.atCut r y j).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} ∧
      ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node ∧
      let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)
      L.time = t ∧ L.node.ac.locks = e.acPost.locks ∧
        L.node.ac.latestConfirmed = e.acPost.latestConfirmed := by
  obtain ⟨j, he, ht, hlog⟩ := ready.tick_call hv
  have step : Reads.atCut r y (j + 1) = (r.2.tick (r.2.stateBefore j y) y t).1.st := by
    change (r.2.stateBefore (j + 1) y).st = _
    rw (config := {transparency := .default}) [r.2.stateBefore_succ he]
    rw [Model.Run.step, Function.update_self]
  obtain ⟨hT, hL, hR⟩ := tick_regularPhase_read_fields y (r.2.stateBefore j y) t
    ready.awake (localDuty_selected hv y) (phase j)
  rw [← step] at hT hL hR
  obtain ⟨hT', hL', hR'⟩ := regularPhase_read_fields_to_endCut hv he hT (phase (j + 1))
  exact ⟨j, _, _, ht, hlog, rfl, rfl, rfl, rfl, he, rfl, rfl, hT', hL'.trans hL, hR'.trans hR⟩

/-- The six-delay deadline of batch `s` is the regular phase of slot `s + 1`. -/
theorem batch_regularPhase (y : V) (j s : Nat) :
    let sp := Family.params (Reads.atCut r y j)
    let t := slotStart r s + 6 * r.1.ΔAC
    sp.slot t = s + 1 ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ := by
  let sp := Family.params (Reads.atCut r y j)
  let t := slotStart r s + 6 * r.1.ΔAC
  have hd : 0 < sp.Δ := sp.toParams.hΔ
  have ht : t = sp.ts (s + 1 : Nat) + 2 * sp.Δ := by
    change 4 * sp.Δ * (s : Int) + 6 * sp.Δ = 4 * sp.Δ * ((s + 1 : Nat) : Int) + 2 * sp.Δ
    push_cast
    ring
  have hlo : sp.ts (s + 1 : Nat) ≤ t := by
    rw [ht]
    exact le_add_of_nonneg_right (Int.mul_nonneg (by decide) hd.le)
  have hhi : t < sp.ts (s + 1 + 1 : Nat) := by
    rw [ht]
    simp only [Goldilocks.AC.ACParams.ts, Nat.cast_add, Nat.cast_one]
    linarith only [hd]
  have hslot := ProtocolBlocks.slot_of_mem sp (s + 1) hlo hhi
  exact ⟨hslot, by rw [hslot]; exact ht⟩

/-- A joined reader at the six-delay deadline sees the regular batch's two
stored fields, computed with the actual logged input rather than the end frame. -/
theorem batch_regularCall_at_endCut (hv : (epbsSystem ep V).Valid r) {y : V} {s : Nat}
    (ready : ReadyRead ep r y (slotStart r s + 6 * r.1.ΔAC)) :
    let t := slotStart r s + 6 * r.1.ΔAC
    ∃ j e ℓ, evtTime r j = t ∧ (eventLog r y j)[0]? = some e ∧
      e.origin = .duty (.tick t) ∧ e.cut = .ac ℓ ∧ ℓ.call = .tick ∧
      r.2.events[j]? = some (.tick y t) ∧
      e.acPre = {(Reads.atCut r y j).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} ∧
      ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node ∧
      let sp := Family.params (Reads.atCut r y j)
      let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)
      L.time = t ∧ (AC.joined sp (eraseState e.acPre) t →
        let R := AC.regular sp (eraseState e.acPre) (eraseFrame ℓ.frame) t s
        L.node.ac.locks = R.locks ∧ L.node.ac.latestConfirmed = R.latestConfirmed) := by
  let t := slotStart r s + 6 * r.1.ΔAC
  obtain ⟨j, e, ℓ, hj, he, ho, hc, hcall, hac, hev, hpre, hframe, ht, hl, hr⟩ :=
    regularCall_at_endCut hv ready (fun j => (batch_regularPhase (r := r) y j s).2)
  refine ⟨j, e, ℓ, hj, he, ho, hc, hcall, hev, hpre, hframe, ht, fun joined => ?_⟩
  obtain ⟨hslot, hphase⟩ := batch_regularPhase (r := r) y j s
  have h := AC.tick_regular_read_fields (Φ := eraseFrame ℓ.frame) (Reads.atCut r y j).key
    joined hslot hphase
  rw [hac] at hl hr
  exact ⟨hl.trans h.1, hr.trans h.2⟩

/-- At the regular deadline, a ready reader in a Healthy interval is joined if
the batch starts after GST. A wake strictly after GST contradicts full participation. -/
theorem batch_joined_of_healthy {g : Time} {s : Nat} {y : V} {j : Nat}
    (hv : (epbsSystem ep V).Valid r)
    (healthy : HealthyFor r g)
    (hg : max g 0 ≤ slotStart r s) :
    let L := Reads.atCut r y j
    AC.joined (Family.params L) (eraseState L.node.ac) (slotStart r s + 6 * r.1.ΔAC) := by
  have hr := (restartTime_le_gst hv healthy y j).trans (WithBot.coe_le_coe.mpr hg)
  dsimp only
  unfold AC.joined
  rw [(batch_regularPhase (r := r) y j s).1]
  have ht : 4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) = slotStart r s := by
    unfold slotStart
    push_cast
    ring
  exact (congrArg (fun t : Time => (t : WithBot Time)) ht).symm ▸ hr

end Consensus.EpbsGoldilocks

end
