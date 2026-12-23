module
public import ConsensusLean.Spec.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Lemmas.Model.Truncate
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath

/-! # A run cut short at a time, event by event

`cutAt r T` is the run up to `T`. Its events are a prefix of the events of `r`, so the state of a
node before a kept event, what the event releases, its call log and its time are those of `r`.
A fact about votes, confirmations, locks and stores up to `T` that is proved on the cut run
therefore holds on `r`: `emittedAt_cut`, `slottedConfirmation_cut`, `atCut_cut`,
`runExtends_of_cut`. -/

public section

namespace Consensus.EpbsGoldilocks

open Model CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- The run up to `T`. -/
noncomputable abbrev cutAt (r : (epbsSystem ep V).Run) (T : Time) : (epbsSystem ep V).Run :=
  ⟨r.1, r.2.upTo T⟩

variable {r : (epbsSystem ep V).Run} {T : Time}

private theorem upTo_eq : r.2.upTo T = r.2.truncate T := (r.2.truncate_eq T).symm

/-- The cut run is a valid run. -/
theorem cutAt_valid (hv : (epbsSystem ep V).Valid r) (h0 : 0 ≤ T) (hT : T ≤ r.2.horizon) :
    (epbsSystem ep V).Valid (cutAt r T) := by
  change (r.2.upTo T).ExecutionValid
  rw [upTo_eq]
  exact Run.truncate_valid hv h0 hT

/-- A collision in the cut run is one in the run. -/
theorem cutAt_clean (hc : CleanRun r) (h0 : 0 ≤ T) (hT : T ≤ r.2.horizon) :
    CleanRun (cutAt r T) := by
  refine ⟨cutAt_valid hc.1 h0 hT, fun h => hc.2 ?_⟩
  have := (Run.truncate_prefix (rho := r.2) hc.1 T).2.2.2
  rw [← upTo_eq] at this
  exact this h

/-- The kept events are a prefix. -/
theorem cutAt_split (hv : (epbsSystem ep V).Valid r) (T : Time) :
    ∃ ys, r.2.events = (cutAt r T).2.events ++ ys ∧ ∀ e ∈ ys, T < e.time := by
  have := r.2.truncate_split (show r.2.ExecutionValid from hv).sorted T
  rwa [← upTo_eq] at this

theorem cutAt_length_le (hv : (epbsSystem ep V).Valid r) :
    (cutAt r T).2.events.length ≤ r.2.events.length := by
  obtain ⟨ys, h, -⟩ := cutAt_split hv T
  rw [h, List.length_append]
  exact Nat.le_add_right _ _

theorem cutAt_event (hv : (epbsSystem ep V).Valid r) {i : Nat}
    (hi : i < (cutAt r T).2.events.length) : (cutAt r T).2.events[i]? = r.2.events[i]? := by
  obtain ⟨ys, h, -⟩ := cutAt_split hv T
  conv_rhs => rw [h, List.getElem?_append_left hi]

theorem cutAt_stateBefore (hv : (epbsSystem ep V).Valid r) {i : Nat}
    (hi : i ≤ (cutAt r T).2.events.length) :
    (cutAt r T).2.stateBefore i = r.2.stateBefore i := by
  obtain ⟨ys, h, -⟩ := cutAt_split hv T
  change (r.2.upTo T).stateBefore i = _
  have h' : r.2.events = (r.2.truncate T).events ++ ys := by rw [← upTo_eq]; exact h
  have hi' : i ≤ (r.2.truncate T).events.length := by rw [← upTo_eq]; exact hi
  rw [upTo_eq]
  exact Run.truncate_stateBefore h' hi'

theorem atCut_cut (hv : (epbsSystem ep V).Valid r) {i : Nat}
    (hi : i ≤ (cutAt r T).2.events.length) (y : V) :
    Reads.atCut (cutAt r T) y i = Reads.atCut r y i := by
  unfold Reads.atCut
  rw [cutAt_stateBefore hv hi]

theorem cutTime_cut (hv : (epbsSystem ep V).Valid r) {i : Nat}
    (hi : i ≤ (cutAt r T).2.events.length) : (cutAt r T).2.cutTime i = r.2.cutTime i := by
  cases i with
  | zero => rfl
  | succ k =>
    simp only [Run.cutTime]
    rw [cutAt_event hv (by omega)]

theorem evtTime_cut (hv : (epbsSystem ep V).Valid r) {i : Nat}
    (hi : i < (cutAt r T).2.events.length) : evtTime (cutAt r T) i = evtTime r i :=
  cutTime_cut hv hi

/-- An event by `T` is kept. -/
theorem lt_cutAt_length (hv : (epbsSystem ep V).Valid r) {i : Nat} (hi : i < r.2.events.length)
    (ht : evtTime r i ≤ T) : i < (cutAt r T).2.events.length := by
  obtain ⟨ys, h, hys⟩ := cutAt_split hv T
  by_contra! hn
  have he := List.getElem?_eq_getElem hi
  have hm : r.2.events[i] ∈ ys := by
    have h1 : r.2.events[i]? = ys[i - (cutAt r T).2.events.length]? := by
      conv_lhs => rw [h, List.getElem?_append_right hn]
    exact List.mem_of_getElem? (h1.symm.trans he)
  have h2 := hys _ hm
  simp only [evtTime, Run.cutTime, he] at ht
  exact absurd ht (not_le.mpr h2)

/-- A cut by `T` is kept. -/
theorem le_cutAt_length (hv : (epbsSystem ep V).Valid r) {i : Nat} (hi : i ≤ r.2.events.length)
    (ht : r.2.cutTime i ≤ T) : i ≤ (cutAt r T).2.events.length := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ k => exact lt_cutAt_length hv hi ht

theorem honestAt_cut {v : V} {t : Time} :
    (cutAt r T).2.point.HonestAt v t ↔ r.2.point.HonestAt v t := Iff.rfl

theorem talliesAt_cut (hv : (epbsSystem ep V).Valid r) {i : Nat}
    (hi : i < (cutAt r T).2.events.length) (y : V) :
    Reads.talliesAt (cutAt r T) y i = Reads.talliesAt r y i := by
  unfold Reads.talliesAt
  rw [atCut_cut hv hi.le, atCut_cut hv hi]

/-- **The votes by `T` are the votes of the cut run.** -/
theorem emittedAt_cut (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)} {j : Nat}
    (hj : j < (cutAt r T).2.events.length) : EmittedAt (cutAt r T) a j ↔ EmittedAt r a j := by
  rw [emittedAt_iff, emittedAt_iff]
  change (∃ q ∈ Reads.talliesAt (cutAt r T) (r.2.key a.signer) j, _) ↔ _
  rw [talliesAt_cut hv hj]
  rfl

theorem releasesAt_cut (hv : (epbsSystem ep V).Valid r) {i : Nat}
    (hi : i < (cutAt r T).2.events.length) :
    (cutAt r T).2.releasesAt i = r.2.releasesAt i := by
  unfold Run.releasesAt
  rw [cutAt_event hv hi, cutAt_stateBefore hv hi.le]
  rfl

theorem sendsAt_cut (hv : (epbsSystem ep V).Valid r) {i : Nat} {y : V} {t : Time}
    (hi : i < (cutAt r T).2.events.length) :
    (cutAt r T).2.SendsAt y i t ↔ r.2.SendsAt y i t := by
  unfold Run.SendsAt
  rw [cutAt_event hv hi]

/-! ### Logged calls

The type of a log entry depends on the state before the event. `SlottedAt` states a confirmation
over that state, the event and its time as variables. -/

section Log

variable {E : Env V} (rho : Run (epbsFamily ep) E)

private theorem releaseAllLog_cut : releaseAllLog (rho.upTo T) = releaseAllLog rho := by
  funext y d nd cs
  induction cs generalizing nd with
  | nil => rfl
  | cons c cs ih =>
    unfold releaseAllLog
    simp only [ih]
    rfl

private theorem dutyStepLog_cut : dutyStepLog (rho.upTo T) = dutyStepLog rho := by
  funext y nd d
  unfold dutyStepLog
  rw [releaseAllLog_cut]
  rfl

private theorem runDutiesLog_cut : runDutiesLog (rho.upTo T) = runDutiesLog rho := by
  funext y nd ds
  unfold runDutiesLog
  rw [dutyStepLog_cut]

private noncomputable def logOf (nd : EngineNode ep E)
    (e : Option (Event V (protoOf (epbsFamily ep) E).Object)) (y : V) :
    List (LogEntry (Family.params nd.st)) :=
  match e with
  | some (.tick v t) => if y = v then (tickLog rho nd y t).2 else []
  | some (.deliver v o t) => if y = v then (deliverLog rho nd y o t).2 else []
  | some (.restart v t) => if y = v then (restartLog rho nd y t).2 else []
  | none => []

private theorem logOf_cut : logOf (rho.upTo T) = logOf rho := by
  have ht : tickLog (rho.upTo T) = tickLog rho := by
    funext nd y t
    unfold tickLog
    rw [runDutiesLog_cut, releaseAllLog_cut]
    rfl
  have hd : deliverLog (rho.upTo T) = deliverLog rho := by
    funext nd y o t
    unfold deliverLog
    rw [runDutiesLog_cut, releaseAllLog_cut]
    rfl
  funext nd e y
  rcases e with _ | (_ | _ | _) <;> simp only [logOf, ht, hd]
  rfl

private def SlottedAt (nd : EngineNode ep E)
    (ev : Option (Event V (protoOf (epbsFamily ep) E).Object)) (t : Time) (y : V) (p s : Nat)
    (x : Node) : Prop :=
  ∃ e, (logOf rho nd ev y)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
    ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
      q.kind = .regular ∧ q.slot = s ∧
        Confirmation.getConfirmation q.frame q.slot q.heads = some x) ∨
    let sp := Family.params nd.st
    let Φ := eraseFrame ℓ.frame
    s = sp.slot t ∧ ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
      (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some x)

private theorem slottedAt_cut : SlottedAt (rho.upTo T) = SlottedAt rho := by
  funext nd ev t y p s x
  unfold SlottedAt
  rw [logOf_cut]

private def SignedAt (nd : EngineNode ep E)
    (ev : Option (Event V (protoOf (epbsFamily ep) E).Object)) (y : V)
    (a : Goldilocks.FG.Att (Fintype.card V)) : Prop :=
  ∃ B, ∃ e ∈ logOf rho nd ev y, e.cut = .fg (.attest B (some a))

private theorem signedAt_cut : SignedAt (rho.upTo T) = SignedAt rho := by
  funext nd ev y a
  unfold SignedAt
  rw [logOf_cut]

end Log

private theorem eventLog_eq (r : (epbsSystem ep V).Run) (y : V) (i : Nat) :
    eventLog r y i = logOf r.2 (r.2.stateBefore i y) r.2.events[i]? y := by
  unfold eventLog logOf
  rcases r.2.events[i]? with _ | (_ | _ | _) <;> rfl

private theorem slottedAt_iff {r : (epbsSystem ep V).Run} {y : V} {i p s : Nat} {x : Node} :
    SlottedConfirmation r y i p s x ↔
      SlottedAt r.2 (r.2.stateBefore i y) r.2.events[i]? (evtTime r i) y p s x := by
  rw [slottedConfirmation_iff]
  unfold SlottedAt
  rw [← eventLog_eq]

/-- **The confirmations by `T` are the confirmations of the cut run.** -/
theorem slottedConfirmation_cut (hv : (epbsSystem ep V).Valid r) {y : V} {i p s : Nat} {x : Node}
    (hi : i < (cutAt r T).2.events.length) :
    SlottedConfirmation (cutAt r T) y i p s x ↔ SlottedConfirmation r y i p s x := by
  rw [slottedAt_iff, slottedAt_iff, evtTime_cut hv hi, cutAt_event hv hi,
    cutAt_stateBefore hv hi.le]
  exact Iff.of_eq (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (slottedAt_cut r.2) _) _) _) _) _) _) _)

private theorem signedAt_iff {r : (epbsSystem ep V).Run} {y : V} {i : Nat}
    {a : Goldilocks.FG.Att (Fintype.card V)} : SignAt r y i a ↔
      i < r.2.events.length ∧ SignedAt r.2 (r.2.stateBefore i y) r.2.events[i]? y a := by
  unfold SignAt CallAt SignedAt
  rw [← eventLog_eq]
  exact ⟨fun ⟨B, h, h'⟩ => ⟨h, B, h'⟩, fun ⟨h, B, h'⟩ => ⟨B, h, h'⟩⟩

/-- **The finality votes signed by `T` are those of the cut run.** -/
theorem signAt_cut (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {a : Goldilocks.FG.Att (Fintype.card V)} (hi : i < (cutAt r T).2.events.length) :
    SignAt (cutAt r T) y i a ↔ SignAt r y i a := by
  rw [signedAt_iff, signedAt_iff, cutAt_event hv hi, cutAt_stateBefore hv hi.le]
  exact and_congr ⟨fun _ => hi.trans_le (cutAt_length_le hv), fun _ => hi⟩
    (Iff.of_eq (congrFun (congrFun (congrFun (congrFun (signedAt_cut r.2) _) _) _) _))

/-! ### Stores and ancestry -/

theorem honestBlocks_cut_subset (hv : (epbsSystem ep V).Valid r) :
    HonestBlocks (cutAt r T) ⊆ HonestBlocks r := by
  rintro B ⟨y, i, t, hi, h0, ht, hy, hB⟩
  refine ⟨y, i, t, hi.trans (cutAt_length_le hv), h0, fun k hk => ?_, hy, ?_⟩
  · rw [← evtTime_cut hv (hk.trans_le hi)]
    exact ht k hk
  · rwa [← atCut_cut hv hi]

/-- **Ancestry in the cut run is ancestry in the run.** -/
theorem runExtends_of_cut (hv : (epbsSystem ep V).Valid r) {a b : Node}
    (h : RunExtends (cutAt r T) a b) : RunExtends r a b := by
  obtain ⟨F, hF, h⟩ := h
  have hs := honestBlocks_cut_subset (T := T) hv
  exact ⟨F, hs hF, extends_mono (Ψ := ⟨HonestBlocks r, F, ∅⟩) hs h⟩

theorem highAt_of_cut (hv : (epbsSystem ep V).Valid r) {H ρ : Nat} (h : HighAt (cutAt r T) H ρ) :
    HighAt r H ρ := by
  obtain ⟨x, i, hi, hx, X, hX, hXr, hh⟩ := highAt_iff.mp h
  rw [atCut_cut hv hi] at hX hh
  rw [cutTime_cut hv hi] at hx
  exact highAt_iff.mpr ⟨x, i, hi.trans (cutAt_length_le hv), hx, X, hX, hXr, hh⟩

/-- The proposals by `T` are the proposals of the cut run. -/
theorem proposed_of_cut (hv : (epbsSystem ep V).Valid r) {i : Nat} {B : Beacon (Fintype.card V)}
    (h : Proposed ep (cutAt r T) i B) : Proposed ep r i B := by
  obtain ⟨he, o, ho, hs⟩ := h
  have hi := (List.getElem?_eq_some_iff.mp he).1
  rw [cutAt_event hv hi] at he
  rw [releasesAt_cut hv hi] at ho
  exact ⟨he, o, ho, hs⟩

theorem honestProposal_of_cut (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {B : Beacon (Fintype.card V)} (h : HonestProposal (cutAt r T) i B) : HonestProposal r i B :=
  ⟨proposed_of_cut hv h.1, h.2⟩

end Consensus.EpbsGoldilocks

end
