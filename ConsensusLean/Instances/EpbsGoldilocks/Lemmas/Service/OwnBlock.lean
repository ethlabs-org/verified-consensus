module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.SameState
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants

public section

/-! # An honest node's own proposal is accepted by its own store

The block call of an own proposal (origin `.own (some (.propose s)) o true`) is logged only by the
propose duty's release of its single candidate, as the first entry of its ingest, right after the
duty's AC proposal call. Its store is the proposal read's store, where the parent is held above
the finalized block (the proposer walk's tip is the finalized block or viable), every block has a
lower slot, and the payload is the store's attestations valid for the parent: `onBlock` accepts. -/

namespace Consensus.EpbsGoldilocks

open Family Wire

namespace CallLog

variable {ep : EpbsParams} {p : Model.Public}

/-- Every entry of a log has a duty, retry or restart origin, or an own origin for `d`. -/
def OwnFor {sp : Goldilocks.AC.ACParams} (d : Option Duty) (log : List (LogEntry sp)) : Prop :=
  ∀ e ∈ log, ∀ d' o b, e.origin = .own d' o b → d' = d

theorem ownFor_iff {sp : Goldilocks.AC.ACParams} (d : Option Duty) (log : List (LogEntry sp)) :
    OwnFor d log ↔ ∀ e ∈ log, ∀ d' o b, e.origin = .own d' o b → d' = d := Iff.rfl

theorem OwnFor.nil {sp : Goldilocks.AC.ACParams} (d : Option Duty) :
    OwnFor (sp := sp) d [] := fun _ h => (by cases h)

theorem OwnFor.append {sp : Goldilocks.AC.ACParams} {d : Option Duty} {l₁ l₂ : List (LogEntry sp)}
    (h₁ : OwnFor d l₁) (h₂ : OwnFor d l₂) : OwnFor d (l₁ ++ l₂) := fun e he =>
  (List.mem_append.mp he).elim (h₁ e) (h₂ e)

theorem ingestLog_ownFor (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n)
    (d : Option Duty) (h : ∀ d' o' b, origin = .own d' o' b → d' = d) :
    OwnFor d (ingestLog L o ds origin).2 := fun e he d' o' b ho =>
  h d' o' b ((ingestLog_origin L o ds origin e he).symm.trans ho)

theorem retryLog_ownFor (d : Option Duty) (k : Nat) (L : Local ep p) :
    OwnFor d (retryLog k L).2 := fun e he _ _ _ ho => by
  obtain ⟨o, h⟩ := retryLog_origin k L e he
  cases h.symm.trans ho

theorem foldLog_ownFor {α β : Type} {sp : Goldilocks.AC.ACParams} (d : Option Duty)
    (f : β → α → β × List (LogEntry sp)) (hf : ∀ u x, OwnFor d (f u x).2) (start : β)
    (xs : List α) : OwnFor d (foldLog f start xs).2 :=
  (foldLog_replay f (fun _ => True) (fun g => ∀ d' o b, g.origin = .own d' o b → d' = d) start
    trivial xs fun u x _ _ => ⟨trivial, hf u x⟩).2

theorem processLog_ownFor (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n)
    (d : Option Duty) (h : ∀ d' o' b, origin = .own d' o' b → d' = d) :
    OwnFor d (processLog L o ds origin).2 :=
  foldLog_ownFor d _ (fun u x => by
    dsimp only
    exact (ingestLog_ownFor _ _ _ _ d h).append (retryLog_ownFor d _ _)) _ _

theorem recordOwnLog_ownFor (L : Local ep p) (o : Object p.n) (ds) (d : Option Duty) :
    OwnFor d (recordOwnLog L o ds d).2 :=
  have ⟨_, h, hr⟩ := recordOwnLog_first L o ds d
  h ▸ (ingestLog_ownFor _ _ _ _ d fun _ _ _ h => by cases h; rfl).append
    fun e he _ _ _ ho => (hr e he _ _ _ ho).1

theorem actLog_ownFor (L : Local ep p) (d : Duty) (d₀ : Option Duty) :
    OwnFor d₀ (actLog L d).2 := by
  classical
  have hent (L' : Local ep p) (d : Duty) (r) : OwnFor d₀ (entries L' (.duty d) r) := by
    intro e he d' o' b he'
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
    cases he'
  cases d with
  | retry => exact retryLog_ownFor d₀ _ _
  | receive t =>
    exact foldLog_ownFor (sp := params L) d₀
      (fun (u : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
        processLog u x.1 x.2 (.duty (.receive t)))
      (fun u x => processLog_ownFor u x.1 x.2 _ d₀ (fun _ _ _ h => by cases h))
      {L with time := t, inbox := []} L.inbox
  | tick t => exact hent _ _ _
  | propose s =>
    simp only [actLog]
    split <;> exact hent _ _ _
  | offer | release => exact OwnFor.nil d₀
  | attest =>
    simp only [actLog]
    repeat' split
    all_goals first
      | exact OwnFor.nil d₀
      | exact hent _ _ _
      | exact (hent _ _ _).append fun e he _ _ _ ho => by
          cases List.mem_singleton.mp he
          cases ho

open Classical in
/-- **A block call of an ingested item** is a call on the item's block, whose ingest checks
passed against `L`'s store; the store accepts it exactly when the call is accepted, and the call
reads `L`'s AC envelopes and observations. -/
theorem ingestLog_block (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n)
    {i : Item p.n} (hm : o.msg = .item i) {e} (he : e ∈ (ingestLog L o ds origin).2)
    {B : Beacon p.n} {acc : Bool} (hc : e.cut = .fg (.block B acc)) :
    ∃ digest k s, ds.lookup i = some digest ∧ o.auth = .signed k (.proposer s) ∧
      B = i.beacon ep.genesisRoot digest k ∧ (L.node.fg.blocks B.root).isNone ∧ i.slot = s ∧
      (∀ a ∈ i.atts, a.WellFormed) ∧
      (∃ P, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧
        (i.header.parentPayload = none ∨ i.header.parentPayload = some P.acPayload.bid.digest)) ∧
      (acc = false → L.node.fg.onBlock B = none) ∧
      (acc = true → (L.node.fg.onBlock B).isSome) ∧
      e.acPre.envelopes = L.node.ac.envelopes ∧ e.acPre.observations = L.node.ac.observations := by
  revert he
  refine ingestLog_ind (Q := fun _ ℓ => e ∈ ℓ → _) nofun (fun _ _ _ _ _ => nofun)
    (fun _ _ => nofun) (fun _ _ _ _ _ _ he => ?_) (fun _ _ _ _ _ _ _ he => ?_)
    fun _ _ _ hB hslot _ _ _ he => ?_
  · cases List.mem_singleton.mp he; cases hc
  · cases List.mem_singleton.mp he; cases hc
  obtain ⟨i, k, s, dg, hi, ha, hl, rfl, hfresh, hs, -, ⟨P, _, hP, hbind, -⟩, hatt, rfl⟩ := hB
  cases hm.symm.trans hi
  rcases onBlock_cases hslot with ⟨hn, h⟩ | ⟨fg, hn, h⟩ <;> rw [h] at he
  · cases List.mem_singleton.mp he
    cases hc
    exact ⟨dg, k, s, hl, ha, rfl, Option.isNone_iff_eq_none.mpr hfresh, hs, hatt, ⟨P, hP, hbind⟩,
      fun _ => hn, nofun, rfl, rfl⟩
  · rcases List.mem_cons.mp he with rfl | he
    · cases hc
      exact ⟨dg, k, s, hl, ha, rfl, Option.isNone_iff_eq_none.mpr hfresh, hs, hatt,
        ⟨P, hP, hbind⟩, nofun, fun _ => Option.isSome_iff_exists.mpr ⟨fg, hn⟩, rfl, rfl⟩
    · cases List.mem_singleton.mp he; cases hc

/-- A block cut of an ingest is its first entry. -/
theorem ingestLog_block_index (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n)
    {q : Nat} {x} (hx : (ingestLog L o ds origin).2[q]? = some x) {B : Beacon p.n} {acc : Bool}
    (hc : x.cut = .fg (.block B acc)) : q = 0 := by
  have single {sp : Goldilocks.AC.ACParams} {a x : LogEntry sp} (h : [a][q]? = some x) : q = 0 :=
    Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp h).1
  revert x
  refine ingestLog_ind (Q := fun _ ℓ => ∀ {x}, ℓ[q]? = some x → x.cut = .fg (.block B acc) → q = 0)
    nofun (fun _ _ _ _ _ => nofun) (fun _ _ => nofun) (fun _ _ _ _ _ _ _ h _ => single h)
    (fun _ _ _ _ _ _ _ _ h _ => single h) fun _ _ _ _ hslot _ _ _ x hx hc => ?_
  rcases onBlock_cases hslot with ⟨-, h⟩ | ⟨fg, -, h⟩ <;> rw [h] at hx
  · exact single hx
  · rcases q with _ | _ | q
    · rfl
    · cases hx; cases hc
    · cases hx

/-- A direct own entry of recording `o` comes from ingesting `o`. -/
theorem recordOwnLog_direct (L : Local ep p) (o : Object p.n) (ds) (d : Option Duty) {e}
    (he : e ∈ (recordOwnLog L o ds d).2) {d' o'} (ho : e.origin = .own d' o' true) :
    e ∈ (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).2 := by
  obtain ⟨_, h, hr⟩ := recordOwnLog_first L o ds d
  rw [h] at he
  exact (List.mem_append.mp he).resolve_right fun he => by cases (hr e he _ _ _ ho).2

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem releaseAllLog_ownFor (y : V) (d : Option Duty) (nd : EngineNode ep E) (cs) :
    OwnFor d (releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact OwnFor.nil d
  | cons c cs ih =>
    unfold releaseAllLog
    dsimp only
    split
    · exact (recordOwnLog_ownFor _ _ _ d).append (ih _)
    · exact ih nd

theorem dutyStepLog_ownFor (y : V) (nd : EngineNode ep E) (d : Duty) :
    OwnFor (some d) (dutyStepLog ρ y nd d).2 := by
  rw (config := {transparency := .default}) [CallLog.dutyStepLog_msgs]
  dsimp only
  split
  · exact (actLog_ownFor _ _ _).append (releaseAllLog_ownFor ρ y _ _ _)
  · exact OwnFor.nil _

theorem releaseAllLog_nil (y : V) (d : Option Duty) (nd : EngineNode ep E) :
    (releaseAllLog ρ y d nd []).2 = [] := rfl

/-- Releasing the signed form of one candidate logs its record, or nothing. -/
theorem releaseAllLog_signed_single (y : V) (d : Option Duty) (nd : EngineNode ep E) (d' : Duty)
    (m cs) {q : Nat} {e}
    (he : (releaseAllLog ρ y d nd (ρ.signedMsgs y d' [(m, cs)])).2[q]? = some e) :
    (recordOwnLog nd.st (.mk (.signed (ρ.ownKey y) (Wire.signRole m)) m cs)
      (Model.digests ρ.hash (.mk (.signed (ρ.ownKey y) (Wire.signRole m)) m cs)) d).2[q]? =
        some e := by
  rw (config := {transparency := .default}) [Model.Run.signedMsgs_eq] at he
  split_ifs at he
  · simp only [List.filterMap_cons, List.filterMap_nil] at he
    split_ifs at he
    · unfold releaseAllLog at he
      dsimp only at he
      split at he
      · exact (congrArg (·[q]?) (List.append_nil _)).symm.trans he
      · cases he
    · cases he
  · cases he

theorem releaseAllLog_signed_nil (y : V) (d : Option Duty) (nd : EngineNode ep E) (d' : Duty)
    {e} (he : e ∈ (releaseAllLog ρ y d nd (ρ.signedMsgs y d' [])).2) : False := by
  have h0 : ρ.signedMsgs y d' [] = [] := by
    rw (config := {transparency := .default}) [Model.Run.signedMsgs_eq]; split_ifs <;> rfl
  rw [h0] at he; cases he

/-- **A refused direct own call of the propose duty** is the call on the duty's item block,
refused by the store the duty read. -/
theorem dutyStepLog_propose_block (y : V) (nd : EngineNode ep E) (s : Nat) {e}
    (he : e ∈ (dutyStepLog ρ y nd (.propose s)).2) {o}
    (ho : e.origin = .own (some (.propose s)) o true) {B : Beacon (Model.pubOf E).n}
    {acc : Bool} (hc : e.cut = .fg (.block B acc)) :
    ∃ n₁ c₁ choice h, Goldilocks.Node.acProposal nd.st.node nd.st.time =
        (n₁, c₁, some (choice, h)) ∧
      ∃ i : Item (Model.pubOf E).n, ∃ digest k,
        i.parent = parentRef ep.genesisRoot choice.head.root ∧
        i.slot = s ∧ i.atts = nd.st.node.fg.proposalAttestations choice.head ∧
        i.header.parentPayload = h.parentPayload ∧
        B = i.beacon ep.genesisRoot digest k ∧ (nd.st.node.fg.blocks B.root).isNone ∧
        (∀ a ∈ i.atts, a.WellFormed) ∧
        (acc = false → nd.st.node.fg.onBlock B = none) ∧
        (acc = true → (nd.st.node.fg.onBlock B).isSome) ∧
        e.acPre.envelopes = n₁.ac.envelopes ∧ e.acPre.observations = n₁.ac.observations := by
  classical
  have hno : ∀ {l : List (LogEntry (params nd.st))}, (∀ d₀, OwnFor d₀ l) → e ∈ l → False := by
    intro l h hl
    cases h none e hl _ _ _ ho
  rw (config := {transparency := .default}) [CallLog.dutyStepLog_msgs] at he
  dsimp only at he
  split at he
  swap
  · cases he
  rcases List.mem_append.mp he with he | he
  · exact (hno (fun d₀ => actLog_ownFor _ _ d₀) he).elim
  simp only [actLog] at he
  generalize hR : Goldilocks.Node.acProposal nd.st.node nd.st.time = R at he
  obtain ⟨n₁, c₁, _ | ⟨choice, h⟩⟩ := R
  · exact (releaseAllLog_signed_nil ρ y _ _ _ he).elim
  dsimp only at he
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
  have hi := recordOwnLog_direct _ _ _ _
    (List.mem_of_getElem? (releaseAllLog_signed_single ρ y _ _ _ _ _ hq)) ho
  obtain ⟨digest, k, s', -, -, hB, hnone, -, hwf, -, hrf, hacc, henv, hobs⟩ :=
    ingestLog_block _ _ _ _ rfl hi hc
  have hn₁ : n₁.fg = nd.st.node.fg := (congrArg (fun x => x.1.fg) hR).symm
  refine ⟨n₁, c₁, choice, h, rfl, _, digest, k, rfl, rfl, rfl, rfl, hB, ?_, hwf, ?_, ?_,
    henv, hobs⟩
  · rw [← hn₁]; exact hnone
  · intro h; rw [← hn₁]; exact hrf h
  · intro h; rw [← hn₁]; exact hacc h

theorem recordOwnLog_block_index {L : Local ep p} {o : Object p.n} {ds} {d : Option Duty}
    {q : Nat} {e} (hq : (recordOwnLog L o ds d).2[q]? = some e)
    {d' o'} (ho : e.origin = .own d' o' true) {B : Beacon p.n}
    {acc : Bool} (hc : e.cut = .fg (.block B acc)) : q = 0 := by
  obtain ⟨_, h2, hr⟩ := recordOwnLog_first L o ds d
  rw [h2] at hq
  by_cases hlt : q < (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).2.length
  · rw [List.getElem?_append_left hlt] at hq
    exact ingestLog_block_index _ _ _ _ hq hc
  · rw [List.getElem?_append_right (by omega)] at hq
    cases (hr e (List.mem_of_getElem? hq) _ _ _ ho).2

theorem actLog_propose_log (nd : EngineNode ep E) (s : Nat) :
    (actLog nd.st (.propose s)).2 = entries nd.st (.duty (.propose s))
      ((Goldilocks.Node.acProposal nd.st.node nd.st.time).1,
        [(Goldilocks.Node.acProposal nd.st.node nd.st.time).2.1]) := by
  simp only [actLog]
  split <;> rfl

/-- **The index of the own block entry of a propose duty**: right after the duty's AC proposal
entry, which comes first. -/
theorem dutyStepLog_propose_index (y : V) (nd : EngineNode ep E) (s : Nat) {q : Nat} {e}
    (hq : (dutyStepLog ρ y nd (.propose s)).2[q]? = some e) {o}
    (ho : e.origin = .own (some (.propose s)) o true) {B : Beacon (Model.pubOf E).n}
    {acc : Bool} (hc : e.cut = .fg (.block B acc)) :
    q = 1 ∧ ∃ e₀, (dutyStepLog ρ y nd (.propose s)).2[0]? = some e₀ ∧
      e₀.origin = .duty (.propose s) ∧
      e₀.cut = .ac ⟨.proposal, Goldilocks.Node.frame nd.st.node, []⟩ := by
  classical
  rw (config := {transparency := .default}) [CallLog.dutyStepLog_msgs] at hq ⊢
  dsimp only at hq ⊢
  split at hq
  swap
  · simp at hq
  rename_i hsel
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)]
  dsimp only at hq ⊢
  rw [actLog_propose_log] at hq ⊢
  have hlen : (entries nd.st (.duty (.propose s))
      ((Goldilocks.Node.acProposal nd.st.node nd.st.time).1,
        [(Goldilocks.Node.acProposal nd.st.node nd.st.time).2.1])).length = 1 := rfl
  refine ⟨?_, _, by rw [List.getElem?_append_left (by omega)]; rfl, rfl, rfl⟩
  rcases q with _ | q
  · rw [List.getElem?_append_left (by omega)] at hq
    simp only [entries, List.map_cons, List.map_nil, List.getElem?_cons_zero,
      Option.some.injEq] at hq
    subst hq; cases ho
  rw [List.getElem?_append_right (by omega), hlen] at hq
  simp only [Nat.add_sub_cancel] at hq
  have hmem := List.mem_of_getElem? hq
  simp only [actLog] at hq hmem
  generalize hR : Goldilocks.Node.acProposal nd.st.node nd.st.time = R at hq hmem
  obtain ⟨n₁, c₁, _ | ⟨choice, h⟩⟩ := R
  · exact (releaseAllLog_signed_nil ρ y _ _ _ hmem).elim
  dsimp only at hq hmem
  have := recordOwnLog_block_index (releaseAllLog_signed_single ρ y _ _ _ _ _ hq) ho hc
  omega

/-- The log of running duties `d :: ds` is `d`'s log, then the rest's (`runDutiesLog_cons`). -/
theorem runDutiesLog_cons' (y : V) (nd : EngineNode ep E) (d : Duty) (ds : List Duty) :
    (runDutiesLog ρ y nd (d :: ds)).2 =
      (dutyStepLog ρ y nd d).2 ++ (runDutiesLog ρ y (dutyStepLog ρ y nd d).1.1 ds).2 :=
  congrArg Prod.snd (runDutiesLog_cons ρ y nd d ds)

theorem runDutiesLog_cons_mem {y : V} {nd : EngineNode ep E} {d : Duty} {ds : List Duty} {e}
    (he : e ∈ (runDutiesLog ρ y nd (d :: ds)).2) :
    e ∈ (dutyStepLog ρ y nd d).2 ∨ e ∈ (runDutiesLog ρ y (dutyStepLog ρ y nd d).1.1 ds).2 := by
  rw [runDutiesLog_cons'] at he
  exact List.mem_append.mp he

theorem dutyStepLog_own_mem {y : V} {nd : EngineNode ep E} {d : Duty} {e}
    (he : e ∈ (dutyStepLog ρ y nd d).2) {d' o b} (ho : e.origin = .own d' o b) : d' = some d :=
  dutyStepLog_ownFor ρ y nd d e he _ _ _ ho

theorem releaseAllLog_own_mem {y : V} {d : Option Duty} {nd : EngineNode ep E} {cs} {e}
    (he : e ∈ (releaseAllLog ρ y d nd cs).2) {d' o b} (ho : e.origin = .own d' o b) : d' = d :=
  releaseAllLog_ownFor ρ y d nd cs e he _ _ _ ho

/-- An own entry logged while running duties is for one of them. -/
theorem runDutiesLog_own_mem {y : V} {nd : EngineNode ep E} {ds : List Duty} {e}
    (he : e ∈ (runDutiesLog ρ y nd ds).2) {d₀ : Duty} {o b}
    (ho : e.origin = .own (some d₀) o b) : d₀ ∈ ds := by
  induction ds generalizing nd with
  | nil => cases he
  | cons d ds ih =>
    rcases runDutiesLog_cons_mem ρ he with he | he
    · cases dutyStepLog_own_mem ρ he ho
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih he ho)

end Engine

end CallLog

theorem duties_propose {ep : EpbsParams} {V : Type} [Fintype V] (E : Env V) {t : Time}
    (ht0 : t > 0) (htm : t % (4 * E.ΔAC) = 0) :
    ∃ rest, (Model.protoOf (epbsFamily ep) E).duties t =
      .tick t :: .propose (t / (4 * E.ΔAC)).toNat :: rest ∧
      ∀ s, Duty.propose s ∉ rest := by
  refine ⟨(if t % (4 * E.ΔAC) = 2 * E.ΔAC then [.offer ((t / (4 * E.ΔAC)).toNat + 1)]
      else []) ++ [.receive t, .release, .attest, .retry], ?_, ?_⟩
  · unfold Model.protoOf epbsFamily
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨ht0, htm⟩)]; rfl
  · intro s h
    rcases List.mem_append.mp h with h | h
    · split_ifs at h
      · rcases h with _ | ⟨_, h⟩
        cases h
      · cases h
    · rcases h with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩⟩
      cases h

section Event

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A direct own entry of a propose duty** is logged at a slot-start tick, inside the propose
duty run on the node after the tick duty. -/
theorem eventLog_own_propose {y : V} {k : Nat} {e} (he : e ∈ eventLog r y k) {s o}
    (ho : e.origin = .own (some (.propose s)) o true) :
    ∃ t, r.2.events[k]? = some (.tick y t) ∧ t > 0 ∧ t % (4 * r.1.ΔAC) = 0 ∧
      s = (t / (4 * r.1.ΔAC)).toNat ∧
      let nd := r.2.stateBefore k y
      let start : CallLog.EngineNode ep r.1 :=
        ⟨(Model.protoOf (epbsFamily ep) r.1).clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
      e ∈ (CallLog.dutyStepLog r.2 y (CallLog.dutyStepLog r.2 y start (.tick t)).1.1
        (.propose s)).2 := by
  classical
  unfold eventLog at he
  split at he
  · rename_i v t hev
    split_ifs at he with hyv
    · subst hyv
      unfold CallLog.tickLog at he
      dsimp only at he
      split_ifs at he with haw
      · rcases List.mem_append.mp he with he | he
        · rcases CallLog.runDutiesLog_cons_mem r.2 he with he | he
          · cases CallLog.dutyStepLog_own_mem r.2 he ho
          · split_ifs at he with hp hq
            all_goals first
              | (have := CallLog.runDutiesLog_own_mem r.2 he ho; simp at this; done)
              | rcases CallLog.runDutiesLog_cons_mem r.2 he with he | he
                · obtain ⟨rfl⟩ := Option.some.inj (CallLog.dutyStepLog_own_mem r.2 he ho)
                  exact ⟨t, hev, hp.1, hp.2, rfl, he⟩
                · have := CallLog.runDutiesLog_own_mem r.2 he ho; simp at this
        · cases CallLog.releaseAllLog_own_mem r.2 he ho
      · cases he
    · cases he
  · rename_i v o' t hev
    split_ifs at he with hyv
    · subst hyv
      unfold CallLog.deliverLog at he
      dsimp only at he
      rcases List.mem_append.mp he with he | he
      · have := CallLog.runDutiesLog_own_mem r.2 he ho
        simp [Model.protoOf, epbsFamily] at this
      · cases CallLog.releaseAllLog_own_mem r.2 he ho
    · cases he
  · rename_i v t hev
    split_ifs at he with hyv
    · subst hyv
      unfold CallLog.restartLog at he
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
      cases ho
    · cases he
  · cases he

/-- **The own block entry of a proposal, against its proposal read.** A direct own entry of a
propose duty that is a block call is logged at a slot-start tick `t`; with `L` the proposal read
(`proposalRead`), the AC proposal returned a head and header, the block is the item built from them
(parent the head's root, payload the store's attestations for the head, the header's parent
payload), new in `L`'s store, which accepts it exactly when the call is accepted; and the call reads
the proposal's post-state envelopes and observations. -/
theorem own_propose_block_entry {y : V} {k : Nat} {e} (he : e ∈ eventLog r y k) {s o}
    (ho : e.origin = .own (some (.propose s)) o true) {B : Beacon (Fintype.card V)}
    {acc : Bool} (hc : e.cut = .fg (.block B acc)) :
    ∃ t, r.2.events[k]? = some (.tick y t) ∧ t > 0 ∧ t % (4 * r.1.ΔAC) = 0 ∧
      s = (t / (4 * r.1.ΔAC)).toNat ∧
      let L := proposalRead ep r k y t
      ∃ n₁ c₁ choice h, Goldilocks.Node.acProposal L.node L.time =
          (n₁, c₁, some (choice, h)) ∧
        ∃ i : Item (Fintype.card V), ∃ digest key,
          i.parent = parentRef ep.genesisRoot choice.head.root ∧
          i.slot = s ∧ i.atts = L.node.fg.proposalAttestations choice.head ∧
          i.header.parentPayload = h.parentPayload ∧
          B = i.beacon ep.genesisRoot digest key ∧ (L.node.fg.blocks B.root).isNone ∧
          (∀ a ∈ i.atts, a.WellFormed) ∧
          (acc = false → L.node.fg.onBlock B = none) ∧
          (acc = true → (L.node.fg.onBlock B).isSome) ∧
          e.acPre.envelopes = n₁.ac.envelopes ∧ e.acPre.observations = n₁.ac.observations := by
  obtain ⟨t, hev, ht0, htm, hs, he'⟩ := eventLog_own_propose he ho
  have hL : (CallLog.dutyStepLog r.2 y ⟨(Model.protoOf (epbsFamily ep) r.1).clock
      (r.2.stateBefore k y).st t (Model.mempool r.2.inbox y t), (r.2.stateBefore k y).seen⟩
      (.tick t)).1.1.st = proposalRead ep r k y t := by
    rw [CallLog.dutyStepLog_state]; rfl
  refine ⟨t, hev, ht0, htm, hs, ?_⟩
  have := CallLog.dutyStepLog_propose_block r.2 y _ s he' ho hc
  rw [hL] at this
  exact this

/-- A node whose tick logged something was awake. -/
theorem awake_of_tick_log {v : V} {i : Nat} {t : Time} (htick : r.2.events[i]? = some (.tick v t))
    {e} (he : e ∈ eventLog r v i) : r.1.awake v t = true := by
  by_contra haw
  unfold eventLog at he
  rw [htick] at he
  simp [CallLog.tickLog, haw] at he

/-- **The log of a tick that proposes**: the tick duty's log, then the propose duty's, then the
other duties' and the gossip records'. -/
theorem eventLog_propose_tick {v : V} {i s : Nat} {t : Time} {rest}
    (htick : r.2.events[i]? = some (.tick v t)) (haw : r.1.awake v t = true)
    (hd : (Model.protoOf (epbsFamily ep) r.1).duties t = .tick t :: .propose s :: rest) :
    let start : CallLog.EngineNode ep r.1 :=
      ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t
        (Model.mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩
    let A := CallLog.dutyStepLog r.2 v start (.tick t)
    let P := CallLog.dutyStepLog r.2 v A.1.1 (.propose s)
    let R := CallLog.runDutiesLog r.2 v P.1.1 rest
    eventLog r v i = A.2 ++ (P.2 ++ (R.2 ++ (CallLog.releaseAllLog r.2 v none R.1.1
      (Model.gossipCandidates (Model.protoOf (epbsFamily ep) r.1) R.1.1.st t)).2)) := by
  intro start A P R
  unfold eventLog
  rw [htick]
  simp only [ite_true]
  unfold CallLog.tickLog
  simp only [haw, ite_true]
  erw [hd, CallLog.runDutiesLog_cons]
  dsimp only
  erw [CallLog.runDutiesLog_cons]
  simp only [List.append_assoc]
  rfl

/-- The store replayed to the end of an event's first duty is the duty's. -/
theorem fgBeforeCall_first_duty {v : V} {i : Nat} {t : Time} {tx} {seen} {d : Duty} {g}
    (hg : eventLog r v i = (CallLog.dutyStepLog r.2 v
      ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t tx, seen⟩ d).2 ++ g) :
    let A := (CallLog.dutyStepLog r.2 v
      ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t tx, seen⟩ d)
    fgBeforeCall r v i A.2.length = A.1.1.st.node.fg := by
  intro A
  unfold fgBeforeCall
  rw [hg, List.take_left]
  convert dutyStepLog_replay r.2 v
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t tx, seen⟩ d using 2
  case e'_4 => rfl
  funext st x
  rcases x with ⟨o', c, pre, post⟩
  rcases c with (⟨_, _ | _⟩ | _ | _) | _ <;> rfl

/-- **The index form of the own block entry of a proposal**: the store replayed to the entry is
the proposal read's store, and the entry right before it is the propose duty's AC proposal call,
on that store's frame. -/
theorem own_propose_index {y : V} {k p : Nat} {e} (hp : (eventLog r y k)[p]? = some e) {s o}
    (ho : e.origin = .own (some (.propose s)) o true) {B : Beacon (Fintype.card V)}
    {acc : Bool} (hc : e.cut = .fg (.block B acc)) :
    fgBeforeCall r y k p = (proposalRead ep r k y (evtTime r k)).node.fg ∧
      ∃ pp eₚ ℓ, pp + 1 = p ∧ (eventLog r y k)[pp]? = some eₚ ∧
        eₚ.origin = .duty (.propose s) ∧ eₚ.cut = .ac ℓ ∧ ℓ.call = .proposal ∧
        ℓ.frame = (proposalRead ep r k y (evtTime r k)).node.fg.toFrame := by
  classical
  obtain ⟨t, hev, ht0, htm, hs, -⟩ := eventLog_own_propose (List.mem_of_getElem? hp) ho
  have hte : evtTime r k = t := by
    simp [evtTime, Model.Run.cutTime, hev, Model.Event.time]
  rw [hte]
  obtain ⟨rest, hd, hnr⟩ := duties_propose (ep := ep) r.1 ht0 htm
  rw [← hs] at hd
  have haw := awake_of_tick_log hev (List.mem_of_getElem? hp)
  let start : CallLog.EngineNode ep r.1 :=
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore k y).st t
      (Model.mempool r.2.inbox y t), (r.2.stateBefore k y).seen⟩
  let A := CallLog.dutyStepLog r.2 y start (.tick t)
  let P := CallLog.dutyStepLog r.2 y A.1.1 (.propose s)
  have hg := eventLog_propose_tick hev haw hd
  have hAr := fgBeforeCall_first_duty hg
  -- the entry is in the propose duty's log, at its index 1
  have hpA : A.2.length ≤ p := by
    by_contra hlt
    rw [hg, List.getElem?_append_left (Nat.lt_of_not_le hlt)] at hp
    cases CallLog.dutyStepLog_own_mem r.2 (List.mem_of_getElem? hp) ho
  rw [hg, List.getElem?_append_right hpA] at hp
  have hqP : P.2[p - A.2.length]? = some e := by
    by_cases hlt : p - A.2.length < P.2.length
    · rwa [List.getElem?_append_left hlt] at hp
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hp
      rcases List.mem_append.mp (List.mem_of_getElem? hp) with hx | hx
      · exact (hnr s (CallLog.runDutiesLog_own_mem r.2 hx ho)).elim
      · cases CallLog.releaseAllLog_own_mem r.2 hx ho
  obtain ⟨hq1, e₀, he₀, he₀o, he₀c⟩ := CallLog.dutyStepLog_propose_index r.2 y A.1.1 s hqP ho hc
  have hL : A.1.1.st = proposalRead ep r k y t := by
    change (CallLog.dutyStepLog r.2 y start (.tick t)).1.1.st = _
    rw [CallLog.dutyStepLog_state]; rfl
  have hpe : (eventLog r y k)[A.2.length]? = some e₀ := by
    rw [hg, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp he₀).1]
    exact he₀
  refine ⟨?_, A.2.length, e₀, _, by omega, hpe, he₀o, he₀c, rfl, ?_⟩
  · rw [show p = A.2.length + 1 by omega, ← hL, ← hAr]
    unfold fgBeforeCall
    rw [List.take_add_one, hpe]
    simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil, he₀c]
    rfl
  · change Goldilocks.Node.frame A.1.1.st.node = _
    rw [hL]; rfl

end Event

section Store

open Goldilocks

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- A stored block's chain-state slot is at most its slot (as `Compose/Reach.lean`). -/
private theorem σ_slot_le {fg : Store P ACP} (hr : fg.Reachable acp₀) {H : NodeBlock P ACP}
    (hH : H ∈ fg.tree) : (fg.σ H.root).s ≤ H.slot := by
  obtain ⟨c, -, -, hlast, hcs⟩ := Store.chain_state_of_chain P _ _ _ hr H hH
  rcases hlast with ⟨rfl, -⟩ | hlast
  · have h := (show P.fg.chainState [] = some (FG.ChainState.init P.fg) from rfl).symm.trans hcs
    rw [← Option.some.inj h]
    exact Nat.zero_le _
  · obtain ⟨c', rfl⟩ := List.getLast?_eq_some_iff.1 hlast
    have e : ∀ l : List (NodeBlock P ACP), (List.map Block.fgView l : List (FG.FGBlock P.fg.n)) =
        l.map (fun B => (Block.fgView B : FG.FGBlock P.n)) := fun l => rfl
    rw [e, List.map_append, List.map_singleton] at hcs
    obtain ⟨σ₀, -, hσ⟩ :=
      Option.bind_eq_some_iff.1 ((FG.FGParams.chainState_append P.fg _ _).symm.trans hcs)
    exact (P.fg.stateTransition_L_s hσ).2.1.le

/-- **A proposal-shaped block is accepted**: a new block whose parent is stored above the
finalized tip at a lower slot, carrying attestations well formed and valid for the parent's
state. -/
theorem onBlock_isSome_of_proposal {st : Store P ACP} (hr : st.Reachable acp₀)
    {B Pr : NodeBlock P ACP} (hPr : Pr ∈ st.tree) (hpar : B.parent = some Pr.root)
    (hFPr : st.Anc st.F Pr) (hslot : Pr.slot < B.slot) (hnew : st.blocks B.root = none)
    (hatts : ∀ a ∈ B.fgPayload, a.WellFormed ∧ (st.σ Pr.root).validAtt a) :
    (st.onBlock B).isSome := by
  have hst : (st.σ Pr.root).s < B.slot := lt_of_le_of_lt (σ_slot_le hr hPr) hslot
  obtain ⟨σ', hσ'⟩ : ∃ σ', P.fg.stateTransition (st.σ Pr.root) B.fgView = some σ' :=
    ⟨_, P.fg.stateTransition_eq_some.2 ⟨⟨hst, hatts⟩, rfl⟩⟩
  have hheld : (st.blocks Pr.root).isSome := by
    have : st.blocks Pr.root = some Pr := hPr
    rw [this]; rfl
  obtain ⟨dst, h⟩ := Store.onBlock_of_transition hpar hnew hheld hσ'
    (Store.anc_insert_of_parent hPr hFPr hpar)
  rw [h]; rfl

end Store

section Own

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks in
/-- **An honest node's own block call is never refused.** The call is the propose duty's item
block, on the store the duty read at a slot start: its parent is the proposal head, held above
the finalized tip; every held block has a lower slot; its payload is the store's attestations
valid for the parent; and the ingest found it new. So `onBlock` accepts. -/
theorem own_call_not_refused (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} {e}
    (he : e ∈ eventLog r y k) {s o} (ho : e.origin = .own (some (.propose s)) o true)
    {B : Beacon (Fintype.card V)} (hc : e.cut = .fg (.block B false)) : False := by
  classical
  obtain ⟨t, hev, ht0, htm, hs, n₁, c₁, choice, h, hprop, i, digest, key, hpar, hislot, hatts, -,
    hB, hnone, hwf, hon, -⟩ := own_propose_block_entry he ho hc
  -- the slot and the proposal read
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hm : t % (4 * r.1.ΔAC) = 0 := htm
  have hs' : s = (t / (4 * r.1.ΔAC)).toNat := hs
  have h4 : (0 : Int) < 4 * r.1.ΔAC := by linarith
  have hq : (0 : Int) < t / (4 * r.1.ΔAC) :=
    Int.ediv_pos_of_pos_of_dvd ht0 h4.le (Int.dvd_of_emod_eq_zero hm)
  have hs'' : (s : Int) = t / (4 * r.1.ΔAC) := by rw [hs']; exact Int.toNat_of_nonneg hq.le
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have ht : t = 4 * r.1.ΔAC * ((s' + 1 : Nat) : Int) := by
    have h1 : t / (4 * r.1.ΔAC) * (4 * r.1.ΔAC) = t :=
      Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hm)
    rw [hs'']; linarith
  obtain ⟨hLS, hNC⟩ := Family.lockSlot_proposalRead r hv (s := s') ht hev
  generalize proposalRead ep r k y t = L at hprop hatts hnone hwf hon hLS hNC
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hNC
  obtain ⟨hT, -⟩ := AC.lockSlot_iff.mp hLS
  -- the proposal head is a stored block above the finalized tip
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  have hinj : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root = C.root → B = C := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    have hB' : L.node.fg.blocks B.root = some B := hB.1
    have hC' : L.node.fg.blocks C.root = some C := hC.1
    change B.root = C.root at he
    rw [he, hC'] at hB'
    rw [Option.some.inj hB']
  have hprop' : (AC.proposal (params L) (eraseState L.node.ac) Φ L.time).2 =
      some (choice, h) := congrArg (fun x => x.2.2) hprop
  obtain ⟨-, -, hhead, -⟩ := AC.proposal_parent_ready (params L) _ _ _ hinj (Prod.ext rfl hprop')
  obtain ⟨Pr, hPr, hFPr, hPe⟩ : ∃ Pr ∈ L.node.fg.tree, L.node.fg.Anc L.node.fg.F Pr ∧
      eraseBlock Pr = choice.head := by
    rcases hhead with ⟨Pr, hPr, h⟩ | he
    · exact ⟨Pr, hPr.1, hPr.2, h⟩
    · exact ⟨L.node.fg.F, (Store.cache_invariants _ _ _ _ hr).1, .refl, he.symm⟩
  have hPr_root : Pr.root = choice.head.root := by rw [← hPe]; rfl
  -- the refused block is accepted
  have hpar' : B.parent = some Pr.root := by
    rw [hB, hPr_root]
    change some (parentRoot ep.genesisRoot i.parent) = _
    rw [hpar, FGProjection.Calls.parentRoot_parentRef]
  have hslot' : Pr.slot < B.slot := by
    have := hT Pr hPr
    rw [hB]; change Pr.slot < i.slot; omega
  have hatts' : ∀ a ∈ B.fgPayload, a.WellFormed ∧ (L.node.fg.σ Pr.root).validAtt a := by
    intro a ha
    rw [hB] at ha
    change a ∈ i.atts at ha
    refine ⟨hwf a ha, ?_⟩
    rw [hatts] at ha
    have := (List.mem_filter.mp ha).2
    simp only [decide_eq_true_eq] at this
    rw [hPr_root]; exact this.1
  have hsome := onBlock_isSome_of_proposal hr hPr hpar' hFPr hslot'
    (Option.isNone_iff_eq_none.mp hnone) hatts'
  rw [hon rfl] at hsome
  cases hsome

/-- **An honest node's own block is accepted at its call**: `OwnBlockAt` is `AcceptAt`. -/
theorem ownBlockAt_accepted (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    {B : Beacon (Fintype.card V)} (h : OwnBlockAt r y k B) : AcceptAt r y k B := by
  obtain ⟨hk, e, he, o, i, s, acc, ho, -, -, hc⟩ := h
  cases acc with
  | true => exact ⟨hk, e, he, hc⟩
  | false => exact (own_call_not_refused hv he ho hc).elim

end Own

end Consensus.EpbsGoldilocks

end
