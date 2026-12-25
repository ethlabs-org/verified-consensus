module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # FG store replay and row carriage at actual calls -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {g : Time}

section Log

open Goldilocks Family Wire

/-- What no write to an FG store undoes: its heights, its blocks with their states, its pooled rows
and its reachability. -/
private structure Grows {P : Goldilocks.Params} {A : Type} (st st' : Store P A) : Prop where
  hmax : st.hmax ≤ st'.hmax
  hj : st.hj ≤ st'.hj
  held : ∀ X ∈ st.tree, X ∈ st'.tree ∧ st'.σ X.root = st.σ X.root
  atts : ∀ a ∈ st.atts, a ∈ st'.atts
  reach : ∀ {g}, st.Reachable g → st'.Reachable g

namespace Grows

variable {P : Goldilocks.Params} {A : Type} {st st' st'' : Store P A}

private theorem refl (st : Store P A) : Grows st st :=
  ⟨le_rfl, le_rfl, fun _ h => ⟨h, rfl⟩, fun _ h => h, id⟩

private theorem trans (h : Grows st st') (k : Grows st' st'') : Grows st st'' where
  hmax := h.hmax.trans k.hmax
  hj := h.hj.trans k.hj
  held X hX :=
    have ⟨h₁, h₂⟩ := h.held X hX
    have ⟨k₁, k₂⟩ := k.held X h₁
    ⟨k₁, k₂.trans h₂⟩
  atts a ha := k.atts a (h.atts a ha)
  reach := k.reach ∘ h.reach

private theorem onAttestation (st : Store P A) (a : FG.Att P.n) :
    Grows st (st.onAttestation a) := by
  obtain ⟨hb, hσ, -⟩ := Store.onAttestation_fields st a
  obtain ⟨atts, h⟩ := st.onAttestation_eq a
  exact ⟨by rw [h], by rw [h], fun X hX => ⟨Store.tree_congr hb ▸ hX, congrFun hσ _⟩,
    fun _ h => Store.mem_onAttestation (.inl h), fun hr => hr.tail (.inr ⟨a, rfl⟩)⟩

private theorem onBlock {B : NodeBlock P A} (h : st.onBlock B = some st') : Grows st st' := by
  obtain ⟨_, _, hn, -, -, -, hb, hσ, -⟩ := Store.onBlock_fields h
  obtain ⟨_, σ, -, -, -, -, -, he⟩ := Store.onBlock_eq_some h
  let mid : Store P A := { st with
    blocks := Function.update st.blocks B.root (some B)
    σ := Function.update st.σ B.root σ }
  obtain ⟨-, -, hp, hm, -⟩ := Store.updateFinality_spec mid σ
  obtain ⟨_, hA⟩ := Store.addAtts_eq (mid.updateFinality σ) B.fgPayload
  refine ⟨?_, ?_, fun X hX => ?_, fun a ha => ?_, fun hr => hr.tail (.inl ⟨B, h⟩)⟩
  · rw [he, hA]
    exact (le_max_left _ _).trans hm.ge
  · rw [he, hA]
    exact ProtocolBlocks.updateFinality_hj_le mid σ
  · change st.blocks X.root = some X at hX
    have hne : X.root ≠ B.root := fun e => by cases (e ▸ hn).symm.trans hX
    change st'.blocks X.root = some X ∧ _
    rw [hb, hσ, Function.update_of_ne hne, Function.update_of_ne hne]
    exact ⟨hX, rfl⟩
  · rw [he]
    exact Store.mem_addAtts (.inl (hp.symm ▸ ha))

end Grows

variable {p : Model.Public}

private noncomputable def replayStep {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) :=
  match e.cut with
  | .fg (.block B true) => (fg.onBlock B).getD fg
  | .fg (.attestation a) => fg.onAttestation a
  | _ => fg

private theorem grows_replay {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (log : List (LogEntry sp)) :
    Grows fg (log.foldl replayStep fg) := by
  induction log generalizing fg with
  | nil => exact .refl fg
  | cons e log ih =>
    refine .trans ?_ (ih (replayStep fg e))
    unfold replayStep
    split
    · rename_i B _
      cases h : fg.onBlock B with
      | none => exact .refl fg
      | some _ => exact .onBlock h
    · exact .onAttestation fg _
    · exact .refl fg

/-- A replay adds only accepted blocks. -/
private theorem mem_replay_tree {sp : Goldilocks.AC.ACParams}
    {fg : Store sp.toParams (epbsAC sp).Payload} {log : List (LogEntry sp)} {B : Beacon sp.n}
    (h : B ∈ (log.foldl replayStep fg).tree) :
    B ∈ fg.tree ∨ ∃ e ∈ log, e.cut = .fg (.block B true) := by
  induction log generalizing fg with
  | nil => exact .inl h
  | cons e log ih =>
    rcases ih h with h | ⟨e', he, hc⟩
    swap
    · exact .inr ⟨e', List.mem_cons_of_mem _ he, hc⟩
    unfold replayStep at h
    split at h
    · rename_i C hC
      cases hs : fg.onBlock C with
      | none => exact .inl (by rwa [hs] at h)
      | some st =>
        obtain ⟨_, _, -, -, -, -, hb, -⟩ := Store.onBlock_fields hs
        rw [hs] at h
        change st.blocks B.root = some B at h
        rw [hb, Function.update_apply] at h
        split at h
        · cases h
          exact .inr ⟨e, List.mem_cons_self, hC⟩
        · exact .inl h
    · exact .inl (by rwa [Store.tree_congr (Store.onAttestation_fields fg _).1] at h)
    · exact .inl h

/-- What a logged call read in the FG store `fg` before it: an AC call its frame, a block call its
answer and a held parent, and a signature its entry. -/
private structure ReadsStore {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) : Prop where
  frame : ∀ ℓ, e.cut = .ac ℓ → ℓ.frame = fg.toFrame
  block : ∀ B acc, e.cut = .fg (.block B acc) →
    (fg.onBlock B).isSome = acc ∧ ∃ pr, B.parent = some pr ∧ (fg.blocks pr).isSome
  sign : ∀ B a, e.cut = .fg (.attest B (some a)) → fg.Reachable (epbsAC sp).genesisPayload →
    ∃ X ∈ fg.tree, X.root = a.T ∧ (fg.σ X.root).h = a.h

/-- Every call of the log read the store replayed up to it. -/
private def ReadsReplay {sp : Goldilocks.AC.ACParams} :
    Store sp.toParams (epbsAC sp).Payload → List (LogEntry sp) → Prop
  | _, [] => True
  | fg, e :: log => ReadsStore fg e ∧ ReadsReplay (replayStep fg e) log

private theorem readsReplay_append {sp : Goldilocks.AC.ACParams}
    {fg : Store sp.toParams (epbsAC sp).Payload} {a b : List (LogEntry sp)} :
    ReadsReplay fg (a ++ b) ↔ ReadsReplay fg a ∧ ReadsReplay (a.foldl replayStep fg) b := by
  induction a generalizing fg with
  | nil => simp [ReadsReplay]
  | cons e a ih => simp [ReadsReplay, ih, and_assoc]

private theorem ReadsReplay.at {sp : Goldilocks.AC.ACParams}
    {fg : Store sp.toParams (epbsAC sp).Payload} {log : List (LogEntry sp)}
    (h : ReadsReplay fg log) {q : Nat} {e} (he : log[q]? = some e) :
    ReadsStore ((log.take q).foldl replayStep fg) e := by
  induction log generalizing fg q with
  | nil => cases he
  | cons x log ih =>
    cases q with
    | zero =>
      cases he
      exact h.1
    | succ q => exact ih h.2 he

/-- The calls `log` from `L` to `U` replay the FG store, and each of them read the store before
it. -/
private def Replayed (L U : Local ep p) (log : List (LogEntry (params L))) : Prop :=
  log.foldl replayStep L.node.fg = U.node.fg ∧ ReadsReplay L.node.fg log

private theorem Replayed.append {L U W : Local ep p} {a : List (LogEntry (params L))}
    {b : List (LogEntry (params U))} (h : Replayed L U a) (k : Replayed U W b) :
    Replayed L W (a ++ b) :=
  ⟨by rw [List.foldl_append, h.1, k.1], readsReplay_append.mpr ⟨h.2, h.1.symm ▸ k.2⟩⟩

/-- An AC call logs one entry and leaves the FG store. -/
private theorem Replayed.call (L : Local ep p) {U : Local ep p} (g) (k) (t : Time)
    (c : (epbsAC (params L)).Call) (h : U.node.fg = L.node.fg) :
    Replayed L U [CallLog.acEntry g k L.node t c] :=
  ⟨h.symm, ⟨fun _ hc => by cases hc; rfl, nofun, nofun⟩, trivial⟩

private theorem Replayed.block (L : Local ep p) (d) {B : Beacon p.n} (g) (o)
    (hs : ¬ (params L).slot L.time < B.slot)
    (hpar : ∃ pr, B.parent = some pr ∧ (L.node.fg.blocks pr).isSome) :
    let r := Node.onBlock L.key (declared L d).node L.time B
    Replayed L (publish (declared L d) o r) (CallLog.entries (declared L d) g r) := by
  rcases CallLog.onBlock_cases (S := declared L d) hs with ⟨hn, h⟩ | ⟨fg, hf, h⟩ <;>
    change _ = _ at h <;> dsimp only <;> rw [h]
  · exact ⟨rfl, ⟨nofun, fun _ _ hc => by cases hc; exact ⟨by rw [hn]; rfl, hpar⟩, nofun⟩, trivial⟩
  · have hr : (L.node.fg.onBlock B).getD L.node.fg = fg := by rw [hf]; rfl
    exact ⟨hr, ⟨nofun, fun _ _ hc => by cases hc; exact ⟨by rw [hf]; rfl, hpar⟩, nofun⟩,
      ⟨fun _ hc => by cases hc; exact congrArg Store.toFrame hr.symm, nofun, nofun⟩, trivial⟩

private theorem replayed_inv (L₀ : Local ep p) (D : Duty → Prop) :
    LogDutyInv L₀ D AnyObj (Replayed L₀) where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h
  start _ _ h := h
  step {L _ _ _} s h := by
    refine h.append ?_
    cases s with
    | message o m _ g => exact .call L g L.key L.time (.message m) rfl
    | attestation o a => exact ⟨rfl, ⟨nofun, nofun, nofun⟩, trivial⟩
    | block o ds B d _ _ hc _ hs g =>
      obtain ⟨i, k, s, dg, -, -, -, rfl, -, -, -, ⟨P, _, hP, -⟩, -⟩ := hc
      exact .block L d g _ hs ⟨_, rfl, by rw [hP]; rfl⟩
    | _ => exact ⟨rfl, trivial⟩
  own {L _ _ _ _} s _ h := by
    refine h.append ?_
    cases s with
    | tick t => exact .call L _ L.key t .tick rfl
    | proposal s => exact .call L _ L.key L.time .proposal rfl
    | toFG => exact .call L _ L.key L.time .toFG rfl
    | record r B =>
      refine ⟨rfl, ⟨nofun, nofun, fun B' a' hc hr => ?_⟩, trivial⟩
      simp only [Cut.fg.injEq, FGLabel.attest.injEq, Option.map_eq_some_iff] at hc
      obtain ⟨_, ⟨a, R⟩, he, rfl⟩ := hc
      exact ProtocolBlocks.exists_entry_of_createAtt hr he
    | offer => exact ⟨rfl, trivial⟩

open Model

section Engine

variable {W : Type} [Fintype W] {E : Env W} (ρ : Model.Run (epbsFamily ep) E)

private theorem replayed_ind (y : W) (nd₀ : CallLog.EngineNode ep E) :
    CallLog.EventInd ρ y (fun _ => True) nd₀ fun nd _ ℓ _ => Replayed nd₀.st nd.st ℓ :=
  (replayed_inv _ _).eventInd ((CallLog.digestsOk_iff _ _).mpr fun _ _ _ => trivial)

/-- The logged calls of one duty step replay its FG store, with the store fold of
`fgBeforeCall`. -/
theorem dutyStepLog_replay (y : W) (nd : CallLog.EngineNode ep E) (d : Duty) :
    (CallLog.dutyStepLog ρ y nd d).2.foldl (fun fg e => match e.cut with
      | .fg (.block B true) => (fg.onBlock B).getD fg
      | .fg (.attestation a) => fg.onAttestation a
      | _ => fg) nd.st.node.fg = (CallLog.dutyStepLog ρ y nd d).1.1.st.node.fg := by
  refine Eq.trans ?_ ((replayed_ind ρ y nd).duty (R := []) (ℓ := []) trivial ⟨rfl, trivial⟩).1
  congr 1
  funext _ ⟨_, c, _, _⟩
  rcases c with (⟨_, _ | _⟩ | _ | _) | _ <;> rfl

/-- The logged calls of a duty sequence replay its FG store, with the store fold of
`fgBeforeCall`. -/
theorem runDutiesLog_replay (y : W) (nd : CallLog.EngineNode ep E) (ds : List Duty) :
    (CallLog.runDutiesLog ρ y nd ds).2.foldl (fun fg e => match e.cut with
      | .fg (.block B true) => (fg.onBlock B).getD fg
      | .fg (.attestation a) => fg.onAttestation a
      | _ => fg) nd.st.node.fg = (CallLog.runDutiesLog ρ y nd ds).1.1.st.node.fg := by
  refine Eq.trans ?_ ((replayed_ind ρ y nd).duties ds (fun _ _ => trivial) ((nd, []), [])
    ⟨rfl, trivial⟩).1
  congr 1
  funext _ ⟨_, c, _, _⟩
  rcases c with (⟨_, _ | _⟩ | _ | _) | _ <;> rfl

end Engine

private theorem replayed_event (y : V) (i : Nat) :
    Replayed (Reads.atCut r y i) (Reads.atCut r y (i + 1)) (eventLog r y i) :=
  (replayed_inv _ _).next_cut ((CallLog.digestsOk_iff _ _).mpr fun _ _ _ => trivial) ⟨rfl, trivial⟩
    (fun _ => ⟨rfl, trivial⟩) (fun _ => ⟨rfl, trivial⟩)
    (.call (Reads.atCut r y i) .restart _ _ .restart rfl)

private theorem fgBeforeCall_eq_replay (y : V) (i p : Nat) :
    fgBeforeCall r y i p = ((eventLog r y i).take p).foldl replayStep
      (Reads.atCut r y i).node.fg := by
  unfold fgBeforeCall
  congr 1
  funext _ ⟨_, c, _, _⟩
  rcases c with (⟨_, _ | _⟩ | _ | _) | _ <;> rfl

private theorem fgBeforeCall_succ {y : V} {i q : Nat} {e} (he : (eventLog r y i)[q]? = some e) :
    fgBeforeCall r y i (q + 1) = replayStep (fgBeforeCall r y i q) e := by
  rw [fgBeforeCall_eq_replay, fgBeforeCall_eq_replay, List.take_add_one, he, List.foldl_append]
  rfl

private theorem readsStore_fgBeforeCall {y : V} {i q : Nat} {e}
    (he : (eventLog r y i)[q]? = some e) : ReadsStore (fgBeforeCall r y i q) e :=
  fgBeforeCall_eq_replay y i q ▸ (replayed_event y i).2.at he

/-- The store before a call lies between the event's endpoint stores. -/
private theorem grows_fgBeforeCall (y : V) (i p : Nat) :
    Grows (Reads.atCut r y i).node.fg (fgBeforeCall r y i p) ∧
      Grows (fgBeforeCall r y i p) (Reads.atCut r y (i + 1)).node.fg := by
  have h := (replayed_event (r := r) y i).1
  rw [← List.take_append_drop p (eventLog r y i), List.foldl_append,
    ← fgBeforeCall_eq_replay] at h
  exact ⟨fgBeforeCall_eq_replay y i p ▸ grows_replay _ _, h ▸ grows_replay _ _⟩

private theorem grows_atCut (y : V) {i j : Nat} (h : i ≤ j) :
    Grows (Reads.atCut r y i).node.fg (Reads.atCut r y j).node.fg := by
  induction h with
  | refl => exact .refl _
  | @step j _ ih =>
    exact ih.trans ((grows_fgBeforeCall y j 0).1.trans (grows_fgBeforeCall y j 0).2)

theorem reachable_atCut (y : V) (i : Nat) :
    (Reads.atCut r y i).node.fg.Reachable (epbsAC (params (Reads.atCut r y i))).genesisPayload :=
  (grows_atCut y (Nat.zero_le i)).reach .refl

/-- Replaying an event's full call log reaches the next cut's FG store. -/
theorem CallReplayFull (y : V) (i : Nat) :
    fgBeforeCall r y i (eventLog r y i).length = (Reads.atCut r y (i + 1)).node.fg := by
  rw [fgBeforeCall_eq_replay, List.take_length]
  exact (replayed_event y i).1

/-- **Every logged AC call reads the replayed frame**: its label's frame is the frame of the FG
store replayed to its log index. -/
theorem acCall_frame_eq_replay {y : V} {i q : Nat} {e : LogEntry (params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y i)))} (he : (eventLog r y i)[q]? = some e)
    (hc : e.cut = .ac ℓ) : ℓ.frame = (fgBeforeCall r y i q).toFrame :=
  (readsStore_fgBeforeCall he).frame ℓ hc

/-- A logged refused block call is refused by the store before it: the FG store replayed to
its log index does not accept the block. -/
theorem fgBeforeCall_of_refused_block {y i p e B} (he : (eventLog r y i)[p]? = some e)
    (hb : e.cut = .fg (.block B false)) : (fgBeforeCall r y i p).onBlock B = none :=
  Option.isSome_eq_false_iff.mp ((readsStore_fgBeforeCall he).block B false hb).1 |>
    Option.isNone_iff_eq_none.mp

/-- A logged block call has its parent stored in the FG store replayed to its log index: every
block call comes from an item whose parent the receiving store already holds. -/
theorem fgBeforeCall_parent_of_blockCall {y i p e B acc} (he : (eventLog r y i)[p]? = some e)
    (hb : e.cut = .fg (.block B acc)) :
    ∃ pr, B.parent = some pr ∧ ((fgBeforeCall r y i p).blocks pr).isSome :=
  ((readsStore_fgBeforeCall he).block B acc hb).2

/-- The accepted-block cut, not the AC proposal or wire release, is the store write. -/
theorem fgBeforeCall_of_accepted_block {y i p e B} (he : (eventLog r y i)[p]? = some e)
    (hb : e.cut = .fg (.block B true)) :
    (fgBeforeCall r y i p).onBlock B = some (fgBeforeCall r y i (p+1)) := by
  obtain ⟨st, hs⟩ := Option.isSome_iff_exists.mp ((readsStore_fgBeforeCall he).block B true hb).1
  simp [fgBeforeCall_succ he, replayStep, hb, hs]

/-- A row processed at an earlier event is in the pool of every call of a later event. -/
theorem mem_atts_of_processed {y k i p a} (hk : k < i) (h : ProcessAttAt r y k a) :
    a ∈ (fgBeforeCall r y i p).atts := by
  suffices ∃ q, a ∈ (fgBeforeCall r y k q).atts from
    have ⟨q, h⟩ := this
    (((grows_fgBeforeCall y k q).2.trans (grows_atCut y hk)).trans
      (grows_fgBeforeCall y i p).1).atts a h
  rcases h with ⟨_, e, he, hc⟩ | ⟨C, ⟨_, e, he, hc⟩, hrow⟩ <;>
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he <;> refine ⟨q + 1, ?_⟩
  · simp only [fgBeforeCall_succ hq, replayStep, hc]
    exact Store.mem_onAttestation (.inr rfl)
  · obtain ⟨_, _, -, -, -, -, -, h⟩ :=
      Store.onBlock_eq_some (fgBeforeCall_of_accepted_block hq hc)
    rw [h]
    exact Store.mem_addAtts (.inr hrow)

theorem reachable_fgBeforeCall (y : V) (i p : Nat) :
    (fgBeforeCall r y i p).Reachable (epbsAC (params (Reads.atCut r y i))).genesisPayload :=
  (grows_fgBeforeCall y i p).1.reach (reachable_atCut y i)

theorem fgBeforeCall_tree_bounds (y : V) (i p : Nat) :
    (Reads.atCut r y i).node.fg.tree ⊆ (fgBeforeCall r y i p).tree ∧
      (fgBeforeCall r y i p).tree ⊆ (Reads.atCut r y (i+1)).node.fg.tree :=
  (grows_fgBeforeCall y i p).imp (fun h X hX => (h.held X hX).1) fun h X hX => (h.held X hX).1

/-- A prefix of the actual call log lies between the engine event's endpoint heights. -/
theorem hmax_bounds_fgBeforeCall (y : V) (i p : Nat) :
    (Reads.atCut r y i).node.fg.hmax ≤ (fgBeforeCall r y i p).hmax ∧
      (fgBeforeCall r y i p).hmax ≤ (Reads.atCut r y (i+1)).node.fg.hmax :=
  (grows_fgBeforeCall y i p).imp Grows.hmax Grows.hmax

/-- A prefix of the actual call log lies between the engine event's endpoint justified
heights. -/
theorem hj_bounds_fgBeforeCall (y : V) (i p : Nat) :
    (Reads.atCut r y i).node.fg.hj ≤ (fgBeforeCall r y i p).hj ∧
      (fgBeforeCall r y i p).hj ≤ (Reads.atCut r y (i+1)).node.fg.hj :=
  (grows_fgBeforeCall y i p).imp Grows.hj Grows.hj

/-- The justified height of a store before a call is at most that of every store before a
call of a later event. -/
theorem hj_le_fgBeforeCall_of_lt (y : V) {k j : Nat} (hkj : k < j) (q p : Nat) :
    (fgBeforeCall r y k q).hj ≤ (fgBeforeCall r y j p).hj :=
  (((grows_fgBeforeCall y k q).2.trans (grows_atCut y hkj)).trans (grows_fgBeforeCall y j p).1).hj

/-- FG height is monotone across engine cuts, even with multiple calls per event. -/
theorem hmax_mono_atCut (y : V) : Monotone fun i => (Reads.atCut r y i).node.fg.hmax :=
  fun _ _ h => (grows_atCut y h).hmax

theorem held_atCut_mono (y : V) {i j : Nat} (h : i ≤ j) {B}
    (hB : B ∈ (Reads.atCut r y i).node.fg.tree) : B ∈ (Reads.atCut r y j).node.fg.tree :=
  ((grows_atCut y h).held B hB).1

theorem isCall_of_log_index {y i p} (hp : p < (eventLog r y i).length) : IsCall r y i := by
  refine ⟨?_, fun he => by simp [he] at hp⟩
  by_contra! hh
  have he := List.getElem?_eq_none hh
  simp [eventLog, he] at hp

/-- A successful block call leaves the accepted block held at the next event cut. -/
theorem accepted_mem_post {y i B} (h : AcceptAt r y i B) :
    B ∈ (Reads.atCut r y (i + 1)).node.fg.tree := by
  obtain ⟨-, e, he, hc⟩ := h
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨_, _, -, -, -, -, hb, -⟩ := Store.onBlock_fields (fgBeforeCall_of_accepted_block hq hc)
  refine ((grows_fgBeforeCall y i (q + 1)).2.held B ?_).1
  change (fgBeforeCall r y i (q + 1)).blocks B.root = some B
  rw [hb]
  exact Function.update_self ..

open Goldilocks in
/-- At an accepting event, the actual child inherits a high parent or crosses a mature
parent's height with a quorum carried by the child and its parent chain. -/
theorem accepted_height_of_parent_or_rows {y i B Pr H} (ha : AcceptAt r y i B)
    (hpar : B.parent = some Pr.root) :
    let st := (Reads.atCut r y (i + 1)).node.fg
    let gp := (params (Reads.atCut r y (i + 1))).toParams.fg
    Pr ∈ st.tree →
    (H + 2 ≤ (st.σ Pr.root).h ∨
      (H + 1 ≤ (st.σ Pr.root).h ∧ (st.σ Pr.root).ThSlot + gp.δt ≤ B.slot ∧
        ∃ S : Finset (Fin (Fintype.card V)),
          gp.quorum.On ((st.σ Pr.root).chain.append [B.fgView]) S ∧
          ∀ v ∈ S, ∃ a : FG.Att (Fintype.card V), a.val = v ∧ a.h = (st.σ Pr.root).h ∧
            a.T = (st.σ Pr.root).Th ∧ (a ∈ B.fgPayload ∨ st.OnChain Pr a))) →
    H + 2 ≤ (st.σ B.root).h := by
  intro st gp hPr hheight
  have hr := reachable_atCut (r := r) y (i + 1)
  have hB := accepted_mem_post ha
  rcases hheight with hhigh | ⟨hlow, hmature, S, hS, hrows⟩
  · exact hhigh.trans (Healing.h_le_of_store_anc hr (.single ⟨hPr, hB, hpar⟩))
  · have hc := ProtocolBlocks.cross_of_rows hr hB hPr hpar S hS hrows hmature
    change (st.σ B.root).h = (st.σ Pr.root).h + 1 at hc
    omega

theorem held_atCut_source (y : V) (i : Nat) {B}
    (hB : B ∈ (Reads.atCut r y i).node.fg.tree) :
    B = (params (Reads.atCut r y i)).toParams.genesisBlock
      (epbsAC (params (Reads.atCut r y i))).genesisPayload ∨ ∃ k < i, AcceptAt r y k B := by
  induction i with
  | zero =>
    left
    change (if B.root = ep.genesisRoot then some _ else none) = some B at hB
    split at hB
    · exact (Option.some.inj hB).symm
    · cases hB
  | succ i ih =>
    rcases mem_replay_tree ((replayed_event (r := r) y i).1 ▸ hB) with hb | ⟨e, he, hc⟩
    · exact (ih hb).imp_right fun ⟨k, hk, ha⟩ => ⟨k, by omega, ha⟩
    · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
      exact .inr ⟨i, Nat.lt_succ_self _,
        (isCall_of_log_index (List.getElem?_eq_some_iff.mp hq).1).1, e, he, hc⟩

/-- The signing event leaves the signed FG entry held, with the height it signed. -/
theorem signAt_entry_post {y i att} (hs : SignAt r y i att) :
    let st := (Reads.atCut r y (i + 1)).node.fg
    ∃ B ∈ st.tree, B.root = att.T ∧ (st.σ B.root).h = att.h := by
  obtain ⟨B, _, e, he, hc⟩ := hs
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨X, hX, hT, hh⟩ :=
    (readsStore_fgBeforeCall hq).sign B att hc (reachable_fgBeforeCall y i q)
  obtain ⟨hX', hσ⟩ := (grows_fgBeforeCall y i q).2.held X hX
  exact ⟨X, hX', hT, (congrArg FG.ChainState.h hσ).trans hh⟩

/-- A logged signature is bounded by the FG height after its enclosing event. -/
theorem signAt_height_le_post {y i att} (hs : SignAt r y i att) :
    att.h ≤ (Reads.atCut r y (i+1)).node.fg.hmax := by
  obtain ⟨B, hB, _, hh⟩ := signAt_entry_post hs
  rw [← hh]
  exact (Store.cache_invariants _ _ _ _ (reachable_atCut (r := r) y (i+1))).2.2.2.2.1 B hB

end Log

open FGProjection.RunCuts in
theorem signed_release_of_held_row (hv : (epbsSystem ep V).Valid r) {y i B row}
    (hB : B ∈ (Reads.atCut r y (i + 1)).node.fg.tree) (ha : row ∈ B.fgPayload)
    (hh : r.2.point.HonestAt (r.2.key row.val) r.2.horizon) :
    ∃ j ≤ i, ∃ (t : Time) (o : Wire.Object (Fintype.card V)),
      r.2.SendsAt (r.2.key row.val) j t ∧ o ∈ r.2.releasesAt j ∧ o.msg = .data (.fg row) := by
  obtain rfl | ⟨O, hO, _, -, -, -, hrows, -⟩ := FGProjection.Calls.prov_iff.mp
    ((FGProjection.Calls.treeFrom_stateBefore r.2 (hn' := Fintype.card_pos_iff.mpr ⟨y⟩)
      (i + 1) y).prov hB)
  · cases ha
  obtain ⟨o, ho, hoauth, homsg⟩ := hrows row ha
  have hparts := (FGProjection.Calls.held_iff.mp (held_stateBefore r.2 (i + 1) y)).1 O hO
  have hheld := (hparts.part ho).self
  rw [src_iff] at hheld
  have findRelease {j t O} (hji : j < i + 1)
      (hc : (r.2.SendsAt y j t ∧ O ∈ r.2.releasesAt j) ∨
        r.2.events[j]? = some (.deliver y O t)) (ho' : o ∈ O.parts) :
      ∃ k ≤ i, ∃ s o', r.2.SendsAt (r.2.key row.val) k s ∧
        o' ∈ r.2.releasesAt k ∧ o'.msg = .data (.fg row) := by
    have ht : evTime r.2 j = t := by
      rcases hc with ⟨hs, -⟩ | he
      · exact sendsAt_time r.2 hs
      · exact evTime_of he
    have hth : t ≤ r.2.horizon := ht ▸ evTime_le_horizon r.2 hv j
    obtain ⟨k, hkj, s, hsend, hrel⟩ := signed_part_released r.2 hv hc ho' hoauth
      (fun hf => hh (r.2.faultyAt_mono hth hf))
    exact ⟨k, by omega, s, o, hsend, hrel, homsg⟩
  rcases hheld with ⟨j, hj, C, t, he, ho'⟩ | ⟨j, hj, t, hsend, hrelease⟩
  · exact findRelease hj (Or.inr he) ho'
  · exact findRelease hj (Or.inl ⟨hsend, hrelease⟩) (Model.Obj.Contains.refl o)

end Consensus.EpbsGoldilocks

end
