module
public import ConsensusLeanTest.Layers.Slots.EpbsFinality
public import ConsensusLeanTest.Layers.Slots.EpbsRunObligations
import ConsensusLeanTest.Layers.Slots.EpbsBlocks
import ConsensusLeanTest.Layers.Slots.EpbsCasts
import ConsensusLeanTest.Layers.Slots.EpbsClock
import ConsensusLeanTest.Layers.Slots.EpbsKeeps
import ConsensusLeanTest.Layers.Slots.EpbsLockChain
import ConsensusLeanTest.Layers.Slots.EpbsPath
import ConsensusLeanTest.Layers.Slots.EpbsProposals
import ConsensusLeanTest.Layers.Slots.EpbsSound
import ConsensusLeanTest.Layers.Slots.EpbsViews
import ConsensusLeanTest.Layers.Slots.EpbsVoteCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.EventInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Tick
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring

public section

/-! # The blocks that an ePBS node takes in a tick before it signs

In a tick a node handles only what it makes itself until it has signed: what waits is tried again
after that (`own_only`). So the only block that it takes before is the one that it proposes. If it
votes in this tick, it votes for this block (`vote_block`), so it has the same blocks when it signs
as when it voted (`tree_kept`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Framed TodayEpbs

section Log
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E) (y : V)

/-- All block calls of a log come from the proposals of the node. -/
private def Own {sp : Goldilocks.AC.ACParams} (ℓ : List (LogEntry sp)) : Prop := ∀ e ∈ ℓ, ∀ D acc, e.cut = .fg (.block D acc) → ∃ s o, e.origin = .own (some (.propose s)) o true

/-- A node in a tick, with nothing delivered. -/
private def InTick (nd : EngineNode ep E) : Prop := nd.st.atTick = true ∧ FGProjection.RunCuts.Queues ρ y nd.st

omit [DecidableEq V] in
private theorem release_own {d : Option Duty} {P : Prop} (nd : EngineNode ep E) (cs) (h : nd.st.atTick = true) (hcs : ∀ x ∈ cs, ∀ i, x.msg = .item i → P) :
    (releaseAllLog ρ y d nd cs).1.1.st.atTick = true ∧ ∀ e ∈ (releaseAllLog ρ y d nd cs).2, ∀ D acc, e.cut = .fg (.block D acc) → P ∧ ∃ d' o, e.origin = .own d' o true := by
  have I : EventInd ρ y (fun _ => False) nd fun nd' _ ℓ cs => nd'.st.atTick = true ∧ (∀ x ∈ cs, ∀ i, x.msg = .item i → P) ∧ ∀ e ∈ ℓ, ∀ D acc, e.cut = .fg (.block D acc) → P ∧ ∃ d' o, e.origin = .own d' o true := by
    refine ⟨fun nd' R ℓ c cs d' ⟨h1, h2, h3⟩ => ⟨?_, fun x hx => h2 x (List.mem_cons_of_mem _ hx), fun e he D acc hc => ?_⟩, fun nd' R ℓ c cs _ ⟨h1, h2, h3⟩ => ⟨h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx), h3⟩, fun _ _ _ _ h => h.elim, fun nd' R ℓ t ⟨h1, h2, h3⟩ => ⟨h1, fun x hx i hi => ?_, h3⟩⟩
    · exact (congrArg Family.Local.atTick (recordOwnLog_state _ _ _ _)).trans ((Family.recordOwn_atTick _ _ _).trans h1)
    · rcases List.mem_append.1 he with he | he
      · exact h3 e he D acc hc
      replace he := (congrArg (e ∈ ·) (recordOwnLog_atTick h1 c (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c) d')).mp he
      obtain ⟨i, hi, -⟩ := ingestLog_block_item _ _ _ _ he hc
      exact ⟨h2 c List.mem_cons_self i hi, _, _, ingestLog_origin (Family.noteProposals nd'.st [c] _) _ _ _ e he⟩
    · obtain ⟨mc, hmc, rfl⟩ := Model.mem_gossipCandidates.mp hx
      change mc ∈ (if nd'.st.relay.isEmpty then [] else [(.data .forwarded, nd'.st.relay)]) at hmc
      split at hmc
      · cases hmc
      · obtain rfl := List.mem_singleton.mp hmc
        cases hi
  have := I.releaseAll d cs nd [] [] ⟨h, hcs, List.forall_mem_nil _⟩
  exact ⟨this.1, this.2.2⟩

/-- A duty makes no block call itself, if nothing was delivered. -/
private theorem act_blocks {p : Model.Public} (L : Family.Local ep p) (hL : L.inbox = []) (d : Duty) (hd : d ≠ .retry) : ∀ e ∈ (actLog L d).2, ∀ D acc, e.cut ≠ .fg (.block D acc) := by
  classical
  cases d with
  | retry => exact absurd rfl hd
  | receive t =>
    intro e he
    simp only [actLog, hL, foldLog, List.foldl_nil] at he
    cases he
  | tick t => intro e he; obtain rfl := List.mem_singleton.1 he; exact nofun
  | release => intro e he; cases he
  | propose s =>
    intro e he
    simp only [actLog] at he
    split at he <;> (obtain rfl := List.mem_singleton.1 he; exact nofun)
  | offer s => intro e he; cases he
  | attest =>
    intro e he
    simp only [actLog] at he
    split at he
    · cases he
    split at he
    · obtain rfl := List.mem_singleton.1 he; exact nofun
    split at he <;>
    · rcases List.mem_cons.1 he with rfl | he
      · exact nofun
      · obtain rfl := List.mem_singleton.1 he; exact nofun

omit [DecidableEq V] in
/-- **A duty before the last one** takes only the block that it proposes. -/
private theorem duty_own (hsel : ρ.ownKey y ∈ ρ.sel .localDuty) {nd : EngineNode ep E} (h : InTick ρ y nd) {d : Duty} (hd : d ≠ .retry) : InTick ρ y (dutyStepLog ρ y nd d).1.1 ∧ Own (dutyStepLog ρ y nd d).2 := by
  classical
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hO, hI⟩ := (FGProjection.RunCuts.queues_iff ρ).mp h2
  have hst : (dutyStepLog ρ y nd d).1.1 = (ρ.dutyStep y nd d).1 := congrArg Prod.fst (dutyStepLog_state ρ y nd d)
  have keep := FGProjection.RunCuts.dutyStep_keepsQueues ρ y d nd h2
  rw [← hst] at keep
  suffices key : (dutyStepLog ρ y nd d).1.1.st.atTick = true ∧ Own (dutyStepLog ρ y nd d).2 from ⟨⟨key.1, keep⟩, key.2⟩
  have hown : ∀ e ∈ (dutyStepLog ρ y nd d).2, ∀ d' o b, e.origin = .own d' o b → d' = some d := fun e he d' o b ho => dutyStepLog_own_mem ρ he ho
  suffices key : (dutyStepLog ρ y nd d).1.1.st.atTick = true ∧ ∀ e ∈ (dutyStepLog ρ y nd d).2, ∀ D acc, e.cut = .fg (.block D acc) → (∃ s, d = .propose s) ∧ ∃ d' o, e.origin = .own d' o true by
    refine ⟨key.1, fun e he D acc hc => ?_⟩
    obtain ⟨⟨s, rfl⟩, d', o, ho⟩ := key.2 e he D acc hc
    exact ⟨s, o, hown e he d' o true ho ▸ ho⟩
  clear hown keep hst
  rw (config := {transparency := .default}) [CallLog.dutyStepLog_msgs]
  dsimp only
  split
  swap
  · exact ⟨h1, List.forall_mem_nil _⟩
  have h3 : (actLog nd.st d).1.1.atTick = true := by
    rw [show (actLog nd.st d).1 = Family.act nd.st d from actLog_state _ _]
    exact (Family.act_atTick _ _).trans h1
  obtain ⟨h4, h5⟩ := release_own ρ y (d := some d) (P := ∃ s, d = .propose s) ⟨(actLog nd.st d).1.1, nd.seen⟩ (ρ.signedMsgs y d (actLog nd.st d).1.2) h3 fun x hx i hi => by
    erw [actLog_state] at hx
    obtain ⟨m, cs, hm, -, -, rfl⟩ := ρ.mem_signedMsgs.mp hx
    obtain ⟨s, rfl, -⟩ := FGProjection.Calls.act_items nd.st hO d _ hm i hi
    exact ⟨s, rfl⟩
  refine ⟨h4, fun e he D acc hc => ?_⟩
  rcases List.mem_append.1 he with he | he
  · exact (act_blocks nd.st (hI hsel) d hd e he D acc hc).elim
  · exact h5 e he D acc hc

/-- Before a look for a block to sign for, there are only own blocks in the log. -/
private def OwnUntil {sp : Goldilocks.AC.ACParams} (ℓ : List (LogEntry sp)) : Prop := ∀ (j : Nat) e a, ℓ[j]? = some e → e.cut = .ac a → a.call = .toFG →
  ∀ (q : Nat) e', q < j → ℓ[q]? = some e' → ∀ D acc, e'.cut = .fg (.block D acc) → ∃ s o, e'.origin = .own (some (.propose s)) o true

private theorem OwnUntil.of_none {sp : Goldilocks.AC.ACParams} {ℓ : List (LogEntry sp)} {T : Time → Prop} {D : Duty → Prop} (hD : ¬ D .attest) (h : ∀ e ∈ ℓ, CallEntry T D e) : OwnUntil ℓ := by
  intro j e a he hc hk
  have := h e (List.mem_of_getElem? he)
  cases this with
  | toFG _ _ _ _ hd => exact absurd hd hD
  | _ => first | (cases hc; cases hk) | cases hc

private theorem OwnUntil.append {sp : Goldilocks.AC.ACParams} {ℓ ℓ' : List (LogEntry sp)} (h : Own ℓ) (h' : OwnUntil ℓ') : OwnUntil (ℓ ++ ℓ') := by
  intro j e a he hc hk q e' hq he' D acc hb
  rcases lt_or_ge q ℓ.length with hql | hql
  · rw [List.getElem?_append_left hql] at he'
    exact h e' (List.mem_of_getElem? he') D acc hb
  · rw [List.getElem?_append_right hql] at he'
    rw [List.getElem?_append_right (hql.trans hq.le)] at he
    exact h' _ e a he hc hk _ e' (by omega) he' D acc hb

omit [DecidableEq V] in
private theorem duties_own (hsel : ρ.ownKey y ∈ ρ.sel .localDuty) (g : EngineNode ep E → List (Model.protoOf (epbsFamily ep) E).Object) : ∀ (ds : List Duty) (nd : EngineNode ep E), (∀ d ∈ ds, d ≠ .retry) → InTick ρ y nd →
    OwnUntil ((runDutiesLog ρ y nd (ds ++ [.retry])).2 ++ (releaseAllLog ρ y none (runDutiesLog ρ y nd (ds ++ [.retry])).1.1 (g (runDutiesLog ρ y nd (ds ++ [.retry])).1.1)).2) := by
  intro ds
  induction ds with
  | nil =>
    intro nd _ _
    refine OwnUntil.of_none (T := fun _ => True) (D := (· ∈ [Duty.retry])) (by simp) fun e he => ?_
    rcases List.mem_append.1 he with he | he
    · exact runDutiesLog_entry ρ y _ _ e he
    · have := releaseAllLog_entry ρ y none (runDutiesLog ρ y nd ([] ++ [Duty.retry])).1.1 _ e he
      cases this with
      | tick _ _ _ _ h | proposal _ _ _ _ _ h | toFG _ _ _ _ h | attest _ _ _ h => exact h.elim
      | _ => constructor <;> assumption
  | cons d ds ih =>
    intro nd hds h
    obtain ⟨h1, h2⟩ := duty_own ρ y hsel h (hds d List.mem_cons_self)
    have := ih _ (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) h1
    rw [List.cons_append, runDutiesLog_cons]
    dsimp only
    rw [List.append_assoc]
    exact .append h2 this
end Log

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Before a node signs, it takes only the block that it proposes in this tick.** -/
theorem own_only (hv : (epbsSystem ep V).Valid r) {y : V} {k j : Nat} {e} {a} (he : (eventLog r y k)[j]? = some e) (hc : e.cut = .ac a) (hk : a.call = .toFG)
    {q : Nat} {e'} (hq : q < j) (he' : (eventLog r y k)[q]? = some e') {D acc} (hb : e'.cut = .fg (.block D acc)) : ∃ s o, e'.origin = .own (some (.propose s)) o true := by
  obtain ⟨hev, haw⟩ := toFG_call_tick he hc hk
  set t := evtTime r k
  have hx : r.2.StructuralValid := (show r.2.ExecutionValid from hv).toStructuralValid
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hx.selValid .localDuty]; exact Finset.mem_univ _
  let nd := r.2.stateBefore k y
  let start : EngineNode ep r.1 := ⟨(Model.protoOf (epbsFamily ep) r.1).clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
  let ds := Duty.tick t :: ((if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [Duty.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
      (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [Duty.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++ [Duty.receive t, .release, .attest])
  have hds : ∀ d ∈ ds, d ≠ .retry := by
    intro d hd
    simp only [ds, List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | (⟨-, rfl⟩ | ⟨-, rfl⟩) | rfl | rfl | rfl <;> exact nofun
  have hQ : FGProjection.RunCuts.Queues r.2 y start.st := by
    obtain ⟨hO, hI⟩ := (FGProjection.RunCuts.queues_iff r.2).mp (FGProjection.RunCuts.runQueues r.2 k y)
    exact (FGProjection.RunCuts.queues_iff r.2).mpr ⟨FGProjection.Calls.outAc_iff.mpr fun c hc => FGProjection.Calls.outAc_iff.mp hO c hc, hI⟩
  have key := duties_own r.2 y hsel (fun nd' => Model.gossipCandidates (Model.protoOf (epbsFamily ep) r.1) nd'.st t) ds start hds ⟨rfl, hQ⟩
  have e1 : (Model.protoOf (epbsFamily ep) r.1).duties t = ds ++ [.retry] := by
    change Duty.tick t :: (((if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [Duty.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
      (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [Duty.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else [])) ++ [Duty.receive t, .release, .attest, .retry]) = _
    dsimp only [ds]
    split_ifs <;> rfl
  have e2 : eventLog r y k = (runDutiesLog r.2 y start ((Model.protoOf (epbsFamily ep) r.1).duties t)).2 ++ (releaseAllLog r.2 y none (runDutiesLog r.2 y start ((Model.protoOf (epbsFamily ep) r.1).duties t)).1.1
      (Model.gossipCandidates (Model.protoOf (epbsFamily ep) r.1) (runDutiesLog r.2 y start ((Model.protoOf (epbsFamily ep) r.1).duties t)).1.1.st t)).2 := by
    unfold eventLog
    simp only [hev, ite_true]
    unfold tickLog
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true haw)]
  rw (config := {transparency := .default}) [← e1] at key
  rw [e2] at he he'
  exact key j e a he hc hk q e' hq he' D acc hb

/-! ## The vote in a tick -/

section
variable {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time} {k : Fin sp.n}

private theorem head_block (hΔ : 0 < sp.Δ) (ht : t = sp.ts (sp.slot t)) (hF : Φ.F ∈ Φ.tree) (h1 : A.voted ≠ (sp.slot t : Int)) (h2 : (AC.tryHead sp A Φ t k).1.voted = (sp.slot t : Int)) : sp.slot t ≠ 0 ∧ ∃ B ∈ Φ.tree, B.slot = sp.slot t := by
  classical
  unfold AC.tryHead at h2
  dsimp only at h2
  split at h2
  · exact absurd h2 h1
  split at h2
  · exact absurd h2 h1
  rename_i h
  rw [not_and] at h
  have h := h (by linarith)
  rw [not_or, not_or, not_not] at h
  refine ⟨h.1, _, ?_, h.2.1⟩
  rw [AC.walk_head]
  exact (AC.beacon_mem sp Φ _).elim id fun e => e ▸ hF

/-- **A node that votes at the start of a slot has a block of this slot**, and it is not slot 0. -/
private theorem vote_block (hΔ : 0 < sp.Δ) (ht : t = sp.ts (sp.slot t)) (hF : (eraseFrame Φ).F ∈ (eraseFrame Φ).tree) (c : (epbsAC sp).Call) (hc : c ≠ .restart) (h1 : A.voted ≠ (sp.slot t : Int))
    (h2 : ((epbsAC sp).step k A Φ t c).1.voted = (sp.slot t : Int)) : sp.slot t ≠ 0 ∧ ∃ B ∈ (eraseFrame Φ).tree, B.slot = sp.slot t := by
  cases c with
  | tick =>
    change (AC.tick sp (eraseState A) (eraseFrame Φ) t k).1.voted = _ at h2
    rw [AC.tick_slotStart _ _ _ ht] at h2
    exact absurd h2 h1
  | proposal =>
    obtain ⟨qs, e, -⟩ := AC.proposal_eq sp (A := eraseState A) (Φ := eraseFrame Φ) (t := t)
    change (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.voted = _ at h2
    rw [e] at h2
    exact absurd h2 h1
  | toFG => exact absurd h2 h1
  | restart => exact absurd rfl hc
  | message m => exact head_block hΔ ht hF (fun h => h1 (((optimistic_guards _ _).1.trans (receive_guards (eraseState A) _).1).symm.trans h)) h2
  | block B =>
    refine head_block hΔ ht hF ?_ h2
    rw [(optimistic_guards _ _).1]
    split <;> exact h1
end

/-! ## The state at the vote and at the signature -/

variable [Nonempty V]

private theorem stored_same {sp : Goldilocks.AC.ACParams} {st : Goldilocks.Store sp.toParams (Header sp.n)} {c : Goldilocks.Cut (epbsAC sp)} (h : ∀ D, c ≠ .fg (.block D true)) : (stored st c).tree = st.tree ∧ (stored st c).F = st.F ∧ (stored st c).hj = st.hj ∧ (stored st c).J = st.J := by
  unfold stored
  split
  · rename_i B; exact absurd rfl (h B)
  · unfold Goldilocks.Store.onAttestation
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem take_fold {α β : Type} (f : β → α → β) (x : β) (l : List α) {j : Nat} {e : α} (he : l[j]? = some e) : (l.take (j + 1)).foldl f x = f ((l.take j).foldl f x) e := by
  rw [List.take_add_one, he, Option.toList_some, List.foldl_append]
  rfl

/-- Two stores with the same blocks, the same finalized block and the same justified pair. -/
@[expose] def SameStore (st st' : Goldilocks.Store (params r).toParams (Header (Fintype.card V))) : Prop :=
  st.tree = st'.tree ∧ st.F = st'.F ∧ st.hj = st'.hj ∧ st.J = st'.J

/-- No block is taken in between: then the blocks, the finalized block and the justified pair stay the same. -/
private theorem same_store {v : V} {k i j : Nat} (hij : i ≤ j) (no : ∀ (q : Nat) e, i ≤ q → q < j → (eventLog r v k)[q]? = some e → ∀ D, e.cut ≠ .fg (.block D true)) :
    SameStore (r := r) (before r v k j).fg (before r v k i).fg := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ j hj ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih fun q e a b => no q e a (b.trans (Nat.lt_succ_self j))
    unfold SameStore
    rw [← h1, ← h2, ← h3, ← h4]
    rcases he : (eventLog r v k)[j]? with _ | e
    · have e1 : (before r v k (j + 1)).fg = (before r v k j).fg := by
        unfold before
        dsimp only
        rw [List.take_of_length_le (List.getElem?_eq_none_iff.1 he), List.take_of_length_le ((List.getElem?_eq_none_iff.1 he).trans (Nat.le_succ j))]
      rw [e1]; exact ⟨rfl, rfl, rfl, rfl⟩
    have hn := no j e hj (Nat.lt_succ_self j) he
    have e1 : (before r v k (j + 1)).fg = stored (before r v k j).fg e.cut := take_fold (fun st (e : LogEntry (Family.params (r.2.stateBefore k v).st)) => stored st e.cut) _ _ he
    rw [e1]
    exact stored_same (st := (before r v k j).fg) hn

variable [Ordered r]

/-- **A node that votes in a tick and signs later in it** takes no block between the two. The block that it could take is its proposal, and it voted for a block of this slot. -/
theorem vote_same (hc : Clean r) {u : V} {t k j : Nat} {e ℓ} (L : LooksAt r u t k j e ℓ) {j' n : Nat} {e' ℓ'} (he' : (eventLog r u k)[j']? = some e') (hl' : e'.cut = .ac ℓ') (hr' : ℓ'.call ≠ .restart)
    (hs : (params r).slot (evtTime r k) = n) (hn : t = 4 * n) (h1 : e'.acPre.voted ≠ (n : Int)) (h2 : e'.acPost.voted = (n : Int)) (hj : j' ≤ j) : SameStore (r := r) (before r u k j).fg (before r u k j').fg := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  have hk := (List.getElem?_eq_some_iff.1 L.event).1
  have htk : evtTime r k = time r t := evtTime_of_getElem L.event
  obtain ⟨-, -, -, -, -, hh⟩ := call_event hv L.entry
  refine same_store (r := r) (v := u) (k := k) (i := j') hj ?_
  intro q x hq1 hq2 hx D hD
  -- the block that it takes is its proposal, and it had none of the slot before
  obtain ⟨n', o, ho⟩ := own_only hv L.entry L.call L.kind hq2 hx hD
  obtain ⟨hfg, -⟩ := own_propose_index hx ho hD
  have hs1 : (params r).ts ((params r).slot (evtTime r k)) = evtTime r k := by
    rw [hs, htk, hn]
    change 4 * r.1.ΔAC * (n : Int) = ((4 * n : Nat) : Int) * r.1.ΔAC
    push_cast
    ring
  obtain ⟨g, M, hM, hMfg, hfine⟩ := call_entry hv he' hl'
  have hfr : eraseFrame (Goldilocks.Node.frame M) = M.fg.toFrame := Fine.frame hfine
  have hF : (eraseFrame (Goldilocks.Node.frame M)).F ∈ (eraseFrame (Goldilocks.Node.frame M)).tree := by
    rw [hfr]
    exact ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hfine.reach).1, .refl⟩
  obtain ⟨h0, B, hB, hBs⟩ := vote_block (sp := params r) (k := r.2.ownKey u) (A := M.ac) (Φ := Goldilocks.Node.frame M) hΔ hs1.symm hF ℓ'.call hr'
    (by rw [hs]; rw [hM] at h1; exact h1) (by rw [hs]; rw [hM] at h2; exact h2)
  rw [hfr] at hB
  have hBt : B ∈ (before r u k j').fg.tree := hMfg ▸ hB.1
  have hBq := (before_later hc hk hh hq1).1 hBt
  rw [before_fg, hfg] at hBq
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := Nat.exists_eq_succ_of_ne_zero (hs ▸ h0)
  have ht : evtTime r k = 4 * r.1.ΔAC * (s + 1 : Nat) := by
    rw [htk, hn]
    change ((4 * (s + 1) : Nat) : Int) * r.1.ΔAC = _
    push_cast
    ring
  rw [ht, proposalRead_fg_of_pos r u k (Nat.succ_pos s)] at hBq
  have hev := L.event
  rw [← htk, ht] at hev
  have := (AC.lockSlot_iff.1 (Family.lockSlot_before_slotStart r hv rfl hev)).1 B hBq
  rw [hs] at hBs
  omega

/-- **What a node has when it signs, it has on paper one delay later**, but for the payload that a proposer has just made. -/
theorem tree_kept (hc : Clean r) {u : V} {t k j : Nat} {e ℓ} (L : LooksAt r u t k j e ℓ) :
    (before r u k j).fg.tree ⊆ (EpbsRun.at r u (t + 1)).fg.tree ∧ (before r u k j).root ≤ (EpbsRun.at r u (t + 1)).root := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  have hk := (List.getElem?_eq_some_iff.1 L.event).1
  have htk : evtTime r k = time r t := evtTime_of_getElem L.event
  obtain ⟨-, -, -, -, -, hh⟩ := call_event hv L.entry
  have hend := before_end hc hk hh j
  rcases at_cases (r := r) u (t + 1) with ⟨h4, hE⟩ | ⟨-, hat⟩
  swap
  · have hlt : k < cut r (t + 1) := (lt_cut hv L.event).2 (.inl (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self t) hΔ))
    have h := cut_later hc u (Nat.succ_le_of_lt hlt)
    rw [hat]
    exact ⟨hend.1.trans h.1, hend.2.trans h.2⟩
  obtain ⟨k', j', e', ℓ', E⟩ := early_of hv hE
  have hk' : k' < r.2.events.length := by
    obtain ⟨ev, hev, -⟩ := call_event hv E.entry
    exact (List.getElem?_eq_some_iff.1 hev).1
  have hbe : (EpbsRun.at r u (t + 1)).fg = (before r u k' j').fg := by rw [E.is]
  have hroot : (EpbsRun.at r u (t + 1)).root = (before r u k' j').root := by rw [E.is]; rfl
  rw [hbe, hroot]
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · have h := cut_later hc u (Nat.succ_le_of_lt hlt)
    have h' := before_later hc hk' E.honest (Nat.zero_le j')
    exact ⟨(hend.1.trans h.1).trans h'.1, (hend.2.trans h.2).trans h'.2⟩
  swap
  · -- the tick is the first event of the node at this time
    exfalso
    have hs := List.pairwise_iff_getElem.1 hc.valid.sorted k' k hk' hk hlt
    rw [(List.getElem?_eq_some_iff.1 L.event).2] at hs
    have ht4 : t = 4 * ((t + 1) / 4) := by omega
    have hle : time r t ≤ evtTime r k' := ht4 ▸ E.start
    rcases E.sends with h | ⟨o, h⟩
    · have h1 := evtTime_of_getElem h
      rcases (List.getElem?_eq_some_iff.1 h).2 ▸ hs with hs | ⟨hs, -⟩
      · exact absurd hle (not_le.2 hs)
      · have := (hc.valid.nodup.getElem_inj_iff (hi := hk) (hj := hk')).1 ((List.getElem?_eq_some_iff.1 L.event).2.trans ((congrArg _ hs.symm).trans (List.getElem?_eq_some_iff.1 h).2.symm))
        omega
    · rw [(List.getElem?_eq_some_iff.1 h).2] at hs
      rcases hs with hs | ⟨-, hs⟩
      · exact absurd hle (not_le.2 hs)
      · exact absurd (show 2 ≤ 1 from hs) (by omega)
  rcases le_total j j' with hj | hj
  · exact before_later hc hk hh hj
  -- it voted in this tick, before it signs
  have key := vote_same hc L E.entry E.call E.move E.slot (by omega) E.fresh E.noted hj
  exact ⟨key.1.le, (congrArg (fun F => (⟨⟨Goldilocks.Block.root F⟩, .open⟩ : Spot r)) key.2.1).le⟩

end Consensus.Layers.Slots.EpbsRun
end
