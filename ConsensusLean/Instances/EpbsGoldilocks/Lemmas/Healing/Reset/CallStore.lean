module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.ChainRows
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.UpdateFinality
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

public section

/-! # FG store replay and row carriage at actual calls -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {g : Time}

private theorem hmax_le_of_onBlock {P : Goldilocks.Params} {A : Type}
    {st st' : Goldilocks.Store P A} {B : Goldilocks.NodeBlock P A}
    (h : st.onBlock B = some st') : st.hmax ≤ st'.hmax := by
  obtain ⟨parent, σ, _, _, _, _, _, rfl⟩ := Goldilocks.Store.onBlock_eq_some h
  let inserted : Goldilocks.Store P A := { st with
    blocks := Function.update st.blocks B.root (some B)
    σ := Function.update st.σ B.root σ }
  change st.hmax ≤ ((inserted.updateFinality σ).addAtts B.fgPayload).hmax
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq (inserted.updateFinality σ) B.fgPayload
  rw [he]
  change st.hmax ≤ (inserted.updateFinality σ).hmax
  rw [(Goldilocks.Store.updateFinality_spec inserted σ).2.2.2.1]
  exact le_max_left _ _

private theorem hmax_le_of_onAttestation {P : Goldilocks.Params} {A : Type}
    (st : Goldilocks.Store P A) (a : Goldilocks.FG.Att P.n) :
    st.hmax ≤ (st.onAttestation a).hmax := by
  obtain ⟨atts, h⟩ := st.onAttestation_eq a
  rw [h]

private theorem hj_le_of_onBlock {P : Goldilocks.Params} {A : Type}
    {st st' : Goldilocks.Store P A} {B : Goldilocks.NodeBlock P A}
    (h : st.onBlock B = some st') : st.hj ≤ st'.hj := by
  obtain ⟨parent, σ, _, _, _, _, _, rfl⟩ := Goldilocks.Store.onBlock_eq_some h
  let inserted : Goldilocks.Store P A := { st with
    blocks := Function.update st.blocks B.root (some B)
    σ := Function.update st.σ B.root σ }
  change st.hj ≤ ((inserted.updateFinality σ).addAtts B.fgPayload).hj
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq (inserted.updateFinality σ) B.fgPayload
  rw [he]
  exact ProtocolBlocks.updateFinality_hj_le inserted σ

private theorem hj_le_of_onAttestation {P : Goldilocks.Params} {A : Type}
    (st : Goldilocks.Store P A) (a : Goldilocks.FG.Att P.n) :
    st.hj ≤ (st.onAttestation a).hj := by
  obtain ⟨atts, h⟩ := st.onAttestation_eq a
  rw [h]

section Log

open Goldilocks Family Wire

variable {p : Model.Public}

private noncomputable def replayStep {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) :=
  match e.cut with
  | .fg (.block B true) => (fg.onBlock B).getD fg
  | .fg (.attestation a) => fg.onAttestation a
  | _ => fg

private noncomputable def checkedStep {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) :
    Option (Store sp.toParams (epbsAC sp).Payload) :=
  match e.cut with
  | .fg (.block B true) => fg.onBlock B
  | _ => some (replayStep fg e)

private theorem foldlM_checked_eq {sp : Goldilocks.AC.ACParams}
    (log : List (LogEntry sp)) (fg post : Store sp.toParams (epbsAC sp).Payload)
    (h : log.foldlM checkedStep fg = some post) : log.foldl replayStep fg = post := by
  induction log generalizing fg with
  | nil => exact Option.some.inj h
  | cons e es ih =>
    rw [List.foldlM_cons] at h
    cases hc : checkedStep fg e with
    | none => simp [hc] at h
    | some next =>
      have hn : replayStep fg e = next := by
        unfold checkedStep at hc
        split at hc
        · rename_i B he
          simp [replayStep, he, hc]
        · exact Option.some.inj hc
      rw [List.foldl_cons, hn]
      exact ih next (by simpa [hc] using h)

private theorem replayStep_height {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) :
    fg.hmax ≤ (replayStep fg e).hmax := by
  unfold replayStep
  split
  · rename_i B _
    cases hb : fg.onBlock B with
    | none => exact le_rfl
    | some st => exact hmax_le_of_onBlock hb
  · exact hmax_le_of_onAttestation _ _
  · exact le_rfl

private theorem replay_height {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (log : List (LogEntry sp)) :
    fg.hmax ≤ (log.foldl replayStep fg).hmax := by
  induction log generalizing fg with
  | nil => exact le_rfl
  | cons e log ih => exact (replayStep_height fg e).trans (ih (replayStep fg e))

private theorem replayStep_hj {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) :
    fg.hj ≤ (replayStep fg e).hj := by
  unfold replayStep
  split
  · rename_i B _
    cases hb : fg.onBlock B with
    | none => exact le_rfl
    | some st => exact hj_le_of_onBlock hb
  · exact hj_le_of_onAttestation _ _
  · exact le_rfl

private theorem replay_hj {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (log : List (LogEntry sp)) :
    fg.hj ≤ (log.foldl replayStep fg).hj := by
  induction log generalizing fg with
  | nil => exact le_rfl
  | cons e log ih => exact (replayStep_hj fg e).trans (ih (replayStep fg e))

private theorem mem_replay_atts {sp : Goldilocks.AC.ACParams}
    (fg : Store sp.toParams (epbsAC sp).Payload) (log : List (LogEntry sp)) {a : FG.Att sp.n}
    (ha : a ∈ fg.atts) : a ∈ (log.foldl replayStep fg).atts := by
  induction log generalizing fg with
  | nil => exact ha
  | cons e log ih =>
    apply ih
    unfold replayStep
    split
    · rename_i B _
      cases hb : fg.onBlock B with
      | none => exact ha
      | some post =>
        obtain ⟨parent, σ, _, _, _, _, _, rfl⟩ := Store.onBlock_eq_some hb
        apply Store.mem_addAtts
        left
        rwa [(Store.updateFinality_spec _ _).2.2.1]
    · exact Store.mem_onAttestation (Or.inl ha)
    · exact ha

private def RowsBacked (L : Local ep p) : Prop :=
  ∀ X ∈ L.node.fg.tree, ∀ a ∈ X.fgPayload,
    ∃ o ∈ L.seen, ∃ w ∈ o.parts, w.auth = .signed a.val .fg ∧ w.msg = .data (.fg a)

private theorem RowsBacked.of {L U : Local ep p} (h : RowsBacked L)
    (ht : U.node.fg.tree ⊆ L.node.fg.tree) (hs : L.seen ⊆ U.seen) : RowsBacked U := by
  intro X hX a ha
  obtain ⟨o, ho, hw⟩ := h X (ht hX) a ha
  exact ⟨o, hs ho, hw⟩

/-- Every AC call of the fragment reads the frame of the store replayed to its index. -/
private def ACFramed {sp : Goldilocks.AC.ACParams} (fg₀ : Store sp.toParams (epbsAC sp).Payload)
    (log : List (LogEntry sp)) : Prop :=
  ∀ q e ℓ, log[q]? = some e → e.cut = .ac ℓ →
    ℓ.frame = ((log.take q).foldl replayStep fg₀).toFrame

private theorem acFramed_of_none {sp : Goldilocks.AC.ACParams}
    {fg₀ : Store sp.toParams (epbsAC sp).Payload} {log : List (LogEntry sp)}
    (h : ∀ e ∈ log, ∀ ℓ, e.cut ≠ .ac ℓ) : ACFramed fg₀ log :=
  fun _ e ℓ he hc => absurd hc (h e (List.mem_of_getElem? he) ℓ)

private theorem acFramed_head {sp : Goldilocks.AC.ACParams}
    {fg₀ : Store sp.toParams (epbsAC sp).Payload} {e : LogEntry sp} {rest : List (LogEntry sp)}
    (h₀ : ∀ ℓ, e.cut = .ac ℓ → ℓ.frame = fg₀.toFrame) (hrest : ∀ e' ∈ rest, ∀ ℓ, e'.cut ≠ .ac ℓ) :
    ACFramed fg₀ (e :: rest) := by
  intro q e' ℓ he hc
  cases q with
  | zero =>
    obtain rfl := Option.some.inj he
    exact h₀ ℓ hc
  | succ q => exact absurd hc (hrest e' (List.mem_of_getElem? he) ℓ)

/-- A logged fragment replays the FG store and, from a reachable store, bounds
every signature by the store at the end of the fragment. Its signed entries are still
held there with the same chain states. -/
private structure ShareFrame (L U : Local ep p) (log : List (LogEntry (params L))) : Prop where
  replay : log.foldl replayStep L.node.fg = U.node.fg
  reach : L.node.fg.Reachable (epbsAC (params L)).genesisPayload →
    U.node.fg.Reachable (epbsAC (params L)).genesisPayload
  held : ∀ X ∈ L.node.fg.tree, X ∈ U.node.fg.tree ∧ U.node.fg.σ X.root = L.node.fg.σ X.root
  backed : RowsBacked L → RowsBacked U
  sign : L.node.fg.Reachable (epbsAC (params L)).genesisPayload →
    ∀ e ∈ log, ∀ B a, e.cut = .fg (.attest B (some a)) →
      ∃ X ∈ U.node.fg.tree, X.root = a.T ∧ (U.node.fg.σ X.root).h = a.h
  tree : ∀ B, B ∈ U.node.fg.tree ↔
    B ∈ L.node.fg.tree ∨ ∃ e ∈ log, e.cut = .fg (.block B true)
  checked : log.foldlM checkedStep L.node.fg = some U.node.fg
  blocks : ∀ q e B acc, log[q]? = some e → e.cut = .fg (.block B acc) →
    (acc = false → ((log.take q).foldl replayStep L.node.fg).onBlock B = none) ∧
      ∃ pr, B.parent = some pr ∧ (((log.take q).foldl replayStep L.node.fg).blocks pr).isSome
  acFrame : ACFramed L.node.fg log

private theorem blocks_of_none {L : Local ep p} {log : List (LogEntry (params L))}
    (h : ∀ e ∈ log, ∀ B acc, e.cut ≠ .fg (.block B acc)) :
    ∀ q e B acc, log[q]? = some e → e.cut = .fg (.block B acc) →
      (acc = false → ((log.take q).foldl replayStep L.node.fg).onBlock B = none) ∧
        ∃ pr, B.parent = some pr ∧ (((log.take q).foldl replayStep L.node.fg).blocks pr).isSome :=
  fun _ e B acc he hc => absurd hc (h e (List.mem_of_getElem? he) B acc)

private theorem ShareFrame.empty {L U : Local ep p} (h : L.node.fg = U.node.fg)
    (hs : L.seen ⊆ U.seen := by exact fun _ hm => hm) :
    ShareFrame L U [] := by
  exact ⟨h, fun hr => h ▸ hr,
    fun X hX => ⟨h ▸ hX, congrArg (fun st => st.σ X.root) h.symm⟩,
    fun hb => hb.of (fun _ hx => h.symm ▸ hx) hs, by simp, by simp [h], by simp [h], by simp,
    acFramed_of_none (by simp)⟩

private theorem ShareFrame.append {L U W : Local ep p} {pre : List (LogEntry (params L))}
    {post : List (LogEntry (params U))} (h : ShareFrame L U pre) (k : ShareFrame U W post) :
    ShareFrame L W (pre ++ post) := by
  refine ⟨by rw [List.foldl_append, h.replay, k.replay],
    fun hr => k.reach (h.reach hr), ?_, k.backed ∘ h.backed, ?_, ?_, by
      rw [List.foldlM_append, h.checked]; exact k.checked, ?_, ?_⟩
  · intro X hX
    obtain ⟨hU, hσ⟩ := h.held X hX
    obtain ⟨hW, hσ'⟩ := k.held X hU
    exact ⟨hW, hσ'.trans hσ⟩
  · intro hr e he B a ha
    rcases List.mem_append.mp he with he | he
    · obtain ⟨X, hX, hT, hh⟩ := h.sign hr e he B a ha
      obtain ⟨hX', hσ⟩ := k.held X hX
      exact ⟨X, hX', hT, (congrArg FG.ChainState.h hσ).trans hh⟩
    · exact k.sign (h.reach hr) e he B a ha
  · intro B
    rw [k.tree, h.tree]
    simp only [List.mem_append, or_and_right, exists_or, or_assoc]
  · intro q e B acc he hc
    by_cases hq : q < pre.length
    · rw [List.getElem?_append_left hq] at he
      rw [List.take_append_of_le_length hq.le]
      exact h.blocks q e B acc he hc
    · rw [not_lt] at hq
      rw [List.getElem?_append_right hq] at he
      rw [List.take_append, List.take_of_length_le hq, List.foldl_append, h.replay]
      exact k.blocks (q - pre.length) e B acc he hc
  · intro q e ℓ he hc
    by_cases hq : q < pre.length
    · rw [List.getElem?_append_left hq] at he
      rw [List.take_append_of_le_length hq.le]
      exact h.acFrame q e ℓ he hc
    · rw [not_lt] at hq
      rw [List.getElem?_append_right hq] at he
      rw [List.take_append, List.take_of_length_le hq, List.foldl_append, h.replay]
      exact k.acFrame (q - pre.length) e ℓ he hc

/-- The frame reads only the FG store and the seen objects of its end state. -/
private theorem ShareFrame.congr {L U W : Local ep p} {log : List (LogEntry (params L))}
    (h : ShareFrame L U log) (hn : W.node = U.node) (hs : W.seen = U.seen) :
    ShareFrame L W log := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  refine ⟨hn ▸ h₁, hn ▸ h₂, hn ▸ h₃, fun hb => ?_, hn ▸ h₅, hn ▸ h₆, hn ▸ h₇, h₈, h₉⟩
  intro X hX a ha
  rw [hn] at hX
  rw [hs]
  exact h₄ hb X hX a ha

private theorem ShareFrame.block (L M : Local ep p) (hfg : M.node.fg = L.node.fg)
    (B : Beacon p.n) (origin : Origin p.n) (hs : L.seen ⊆ M.seen)
    (hB : ∀ a ∈ B.fgPayload,
      ∃ o ∈ M.seen, ∃ w ∈ o.parts, w.auth = .signed a.val .fg ∧ w.msg = .data (.fg a))
    (hpar : ∃ pr, B.parent = some pr ∧ (L.node.fg.blocks pr).isSome) :
    let result := Node.onBlock M.key M.node M.time B
    ShareFrame L (transition M result) (CallLog.entries M origin result) := by
  unfold Node.onBlock
  split
  · exact ShareFrame.empty hfg.symm hs
  · split
    · rename_i hnone
      refine ⟨?_, ?_, ?_, fun h => h.of (fun _ hx => hfg ▸ hx) hs, by simp [CallLog.entries], ?_, by
        simp [CallLog.entries, checkedStep, replayStep, hfg, transition], ?_,
        acFramed_of_none (by simp [CallLog.entries])⟩
      · exact hfg.symm
      · intro hr
        exact hfg.symm ▸ hr
      · intro X hX
        change X ∈ M.node.fg.tree ∧ M.node.fg.σ X.root = L.node.fg.σ X.root
        rw [hfg]
        exact ⟨hX, rfl⟩
      · intro X
        simp [CallLog.entries, ← hfg]
        exact ⟨Or.inl, fun h => h.elim id (by intro he; cases he)⟩
      · intro q e B' acc he hc
        match q, he with
        | 0, he =>
          simp only [CallLog.entries, List.map_cons, List.map_nil, List.getElem?_cons_zero,
            Option.some.injEq] at he
          subst he
          simp only [Cut.fg.injEq] at hc
          injection hc with hc1 hc2
          subst hc1
          exact ⟨fun _ => by simpa [← hfg] using hnone, by simpa using hpar⟩
    · rename_i st hst
      refine ⟨?_, ?_, ?_, ?_, by simp [CallLog.entries, Node.acCall], ?_, by
        simp [CallLog.entries, Node.acCall, checkedStep, replayStep, ← hfg, hst, transition], ?_,
        ?_⟩
      · simp [CallLog.entries, Node.acCall, replayStep, ← hfg, hst, transition]
      · intro hr
        change st.Reachable (epbsAC (params L)).genesisPayload
        rw [← hfg] at hr
        exact hr.tail (Or.inl ⟨B, hst⟩)
      · intro X hX
        change st.blocks X.root = some X ∧ st.σ X.root = L.node.fg.σ X.root
        obtain ⟨_, _, hfree, _, _, _, hb, hσ, _⟩ := Store.onBlock_fields hst
        change L.node.fg.blocks X.root = some X at hX
        rw [← hfg] at hX ⊢
        have hne : X.root ≠ B.root := by
          intro he
          rw [he, hfree] at hX
          cases hX
        rw [hb, hσ, Function.update_of_ne hne, Function.update_of_ne hne]
        exact ⟨hX, rfl⟩
      · intro h X hX a ha
        change st.blocks X.root = some X at hX
        obtain ⟨_, _, _, _, _, _, hb, _, _⟩ := Store.onBlock_fields hst
        rw [hb, Function.update_apply] at hX
        split at hX
        · cases Option.some.inj hX
          exact hB a ha
        · obtain ⟨o, ho, hw⟩ := h X (hfg ▸ hX) a ha
          exact ⟨o, hs ho, hw⟩
      · intro X
        obtain ⟨_, _, hfree, _, _, _, hb, _, _⟩ := Store.onBlock_fields hst
        change st.blocks X.root = some X ↔ _
        rw [hb]
        by_cases he : X.root = B.root
        · rw [he, Function.update_self]
          simp [← hfg, CallLog.entries, Node.acCall, Store.tree, he, hfree]
          exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
        · rw [Function.update_of_ne he]
          have hn : X ≠ B := fun h => he (congrArg Block.root h)
          simp [← hfg, CallLog.entries, Node.acCall, Store.tree]
          intro h
          cases h
          exact (hn rfl).elim
      · intro q e B' acc he hc
        match q, he with
        | 0, he =>
          simp only [CallLog.entries, List.map_cons, List.getElem?_cons_zero,
            Option.some.injEq] at he
          subst he
          simp only [Cut.fg.injEq] at hc
          injection hc with hc1 hc2
          subst hc1 hc2
          exact ⟨fun h => absurd h (by decide), by simpa using hpar⟩
        | 1, he =>
          simp only [CallLog.entries, List.map_cons, List.map_nil, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.some.injEq] at he
          subst he
          simp [Node.acCall] at hc
      · intro q e ℓ he hc
        match q, he with
        | 0, he =>
          simp only [CallLog.entries, List.map_cons, List.getElem?_cons_zero,
            Option.some.injEq] at he
          subst he
          simp at hc
        | 1, he =>
          simp only [CallLog.entries, List.map_cons, List.map_nil, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.some.injEq] at he
          subst he
          simp only [Node.acCall, Cut.ac.injEq] at hc
          subst hc
          simp [CallLog.entries, replayStep, ← hfg, hst, Node.frame]

/-- An AC call logs one entry and leaves the FG store. -/
private theorem ShareFrame.call (L : Local ep p) {U : Local ep p} (g) (k) (t : Time)
    (c : (epbsAC (params L)).Call) (h : U.node.fg = L.node.fg) (hs : L.seen ⊆ U.seen) :
    ShareFrame L U [CallLog.acEntry g k L.node t c] := by
  have hc : ∀ e ∈ [CallLog.acEntry g k L.node t c], ∃ ℓ, e.cut = .ac ℓ :=
    List.forall_mem_singleton.mpr ⟨_, rfl⟩
  have hfg (e) (he : e ∈ [CallLog.acEntry g k L.node t c]) (x) : e.cut ≠ .fg x := fun h => by
    obtain ⟨ℓ, hℓ⟩ := hc e he
    cases hℓ.symm.trans h
  exact ⟨h.symm, h.symm ▸ id, fun _ hX => h.symm ▸ ⟨hX, rfl⟩, fun hb => hb.of (h ▸ fun _ h => h) hs,
    fun _ e he _ _ h => (hfg e he _ h).elim,
    fun _ => h ▸ ⟨.inl, fun h => h.elim id fun ⟨e, he, h⟩ => (hfg e he _ h).elim⟩,
    congrArg some h.symm,
    blocks_of_none fun e he _ _ h => hfg e he _ h,
    acFramed_head (fun ℓ hc => by cases hc; rfl) (by simp)⟩

private theorem shareFrame_inv (L₀ : Local ep p) (D : Duty → Prop) :
    LogDutyInv L₀ D AnyObj (ShareFrame L₀) where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h.congr rfl rfl
  start _ _ h := h.congr rfl rfl
  step {L _ _ _} s h := by
    refine h.append ?_
    cases s with
    | take => exact ShareFrame.empty rfl fun _ => List.mem_cons_of_mem _
    | message o m _ _ _ _ _ _ _ g =>
      exact ShareFrame.call L g L.key L.time (.message m) rfl fun _ h => h
    | attestation o a =>
      refine ⟨rfl, fun hr => hr.tail (Or.inr ⟨a, rfl⟩),
        ?_, ?_, ?_, ?_, rfl, blocks_of_none (by simp [CallLog.entries, Node.onAttestation]),
        acFramed_of_none (by simp [CallLog.entries, Node.onAttestation])⟩
      · intro X hX
        change (L.node.fg.onAttestation a).blocks X.root = some X ∧ _
        obtain ⟨hb, hσ, _⟩ := Store.onAttestation_fields L.node.fg a
        exact ⟨hb.symm ▸ hX, congrFun hσ X.root⟩
      · intro h
        refine h.of (fun X hX => ?_) fun _ h => h
        change (L.node.fg.onAttestation a).blocks X.root = some X at hX
        rw [(Store.onAttestation_fields L.node.fg a).1] at hX
        exact hX
      · simp [CallLog.entries, Node.onAttestation]
      · intro B
        simp [CallLog.entries, Node.onAttestation]
        change (L.node.fg.onAttestation a).blocks B.root = some B ↔
          L.node.fg.blocks B.root = some B
        rw [(Store.onAttestation_fields L.node.fg a).1]
    | block o ds B d ho _ hc _ _ g =>
      obtain ⟨i, k, s, dg, -, -, -, rfl, -, -, -, ⟨P, _, hP, -, -, hcar, -⟩, -⟩ := hc
      exact (ShareFrame.block L (declared L d) rfl (i.beacon ep.genesisRoot dg k) g (fun _ h => h)
        (fun a ha => ⟨o, ho, _, attObj_mem_parts hcar ha, rfl, rfl⟩)
        ⟨_, rfl, by rw [hP]; rfl⟩).congr rfl rfl
    | _ => exact ShareFrame.empty rfl
  own {L _ _ _ _} s _ h := by
    refine h.append ?_
    cases s with
    | tick t => exact ShareFrame.call L _ L.key t .tick rfl fun _ h => h
    | proposal s => exact ShareFrame.call L _ L.key L.time .proposal rfl fun _ h => h
    | toFG => exact ShareFrame.call L _ L.key L.time .toFG rfl fun _ h => h
    | record r B =>
      refine ⟨by simp [replayStep], id, fun _ hX => ⟨hX, rfl⟩, id, ?_, by simp,
        by simp [checkedStep, replayStep], blocks_of_none (by simp), acFramed_of_none (by simp)⟩
      intro hr e hm B' a' ha
      obtain rfl := List.mem_singleton.mp hm
      simp only [Cut.fg.injEq, FGLabel.attest.injEq, Option.map_eq_some_iff] at ha
      obtain ⟨_, ⟨a, R⟩, he, rfl⟩ := ha
      exact ProtocolBlocks.exists_entry_of_createAtt hr he
    | offer => exact ShareFrame.empty rfl

open Model

section Engine

variable {W : Type} [Fintype W] {E : Env W} (ρ : Model.Run (epbsFamily ep) E)

private theorem shareFrame_ind (y : W) (nd₀ : CallLog.EngineNode ep E) :
    CallLog.EventInd ρ y (fun _ => True) nd₀ fun nd _ ℓ _ => ShareFrame nd₀.st nd.st ℓ :=
  (shareFrame_inv _ _).eventInd ((CallLog.digestsOk_iff _ _).mpr fun _ _ _ => trivial)

private theorem ShareFrame.dutyStep (y : W) (nd : CallLog.EngineNode ep E) (d : Duty) :
    ShareFrame nd.st (CallLog.dutyStepLog ρ y nd d).1.1.st
      (CallLog.dutyStepLog ρ y nd d).2 :=
  (shareFrame_ind ρ y nd).duty (R := []) (ℓ := []) trivial (.empty rfl)

private theorem ShareFrame.runDuties (y : W) (nd : CallLog.EngineNode ep E) (ds : List Duty) :
    ShareFrame nd.st (CallLog.runDutiesLog ρ y nd ds).1.1.st
      (CallLog.runDutiesLog ρ y nd ds).2 :=
  (shareFrame_ind ρ y nd).duties ds (fun _ _ => trivial) ((nd, []), []) (.empty rfl)

/-- The logged calls of one duty step replay its FG store, with the store fold of
`fgBeforeCall`. -/
theorem dutyStepLog_replay (y : W) (nd : CallLog.EngineNode ep E) (d : Duty) :
    (CallLog.dutyStepLog ρ y nd d).2.foldl (fun fg e => match e.cut with
      | .fg (.block B true) => (fg.onBlock B).getD fg
      | .fg (.attestation a) => fg.onAttestation a
      | _ => fg) nd.st.node.fg = (CallLog.dutyStepLog ρ y nd d).1.1.st.node.fg := by
  rw [← (ShareFrame.dutyStep ρ y nd d).replay]
  congr 1
  funext st e
  cases h : e.cut with
  | ac ℓ => simp [replayStep, h]
  | fg l =>
    cases l with
    | block B accepted => cases accepted <;> simp [replayStep, h]
    | attest B a => simp [replayStep, h]
    | attestation a => simp [replayStep, h]

/-- The logged calls of a duty sequence replay its FG store, with the store fold of
`fgBeforeCall`. -/
theorem runDutiesLog_replay (y : W) (nd : CallLog.EngineNode ep E) (ds : List Duty) :
    (CallLog.runDutiesLog ρ y nd ds).2.foldl (fun fg e => match e.cut with
      | .fg (.block B true) => (fg.onBlock B).getD fg
      | .fg (.attestation a) => fg.onAttestation a
      | _ => fg) nd.st.node.fg = (CallLog.runDutiesLog ρ y nd ds).1.1.st.node.fg := by
  rw [← (ShareFrame.runDuties ρ y nd ds).replay]
  congr 1
  funext st e
  cases h : e.cut with
  | ac ℓ => simp [replayStep, h]
  | fg l =>
    cases l with
    | block B accepted => cases accepted <;> simp [replayStep, h]
    | attest B a => simp [replayStep, h]
    | attestation a => simp [replayStep, h]

end Engine

private theorem ShareFrame.event (y : V) (i : Nat) :
    ShareFrame (Reads.atCut r y i) (Reads.atCut r y (i+1)) (eventLog r y i) :=
  (shareFrame_inv _ _).next_cut ((CallLog.digestsOk_iff _ _).mpr fun _ _ _ => trivial) (.empty rfl)
    (fun _ => .empty rfl) (fun _ => .empty rfl)
    (ShareFrame.call (Reads.atCut r y i) .restart _ _ .restart rfl fun _ h => h)

theorem reachable_atCut (y : V) (i : Nat) :
    (Reads.atCut r y i).node.fg.Reachable (epbsAC (params (Reads.atCut r y i))).genesisPayload := by
  induction i with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact (ShareFrame.event (r := r) y i).reach ih

private theorem rowsBacked_atCut (y : V) (i : Nat) : RowsBacked (Reads.atCut r y i) := by
  induction i with
  | zero =>
    intro X hX a ha
    have hg : X = (params (Reads.atCut r y 0)).toParams.genesisBlock
        (epbsAC (params (Reads.atCut r y 0))).genesisPayload := by
      change (if X.root = ep.genesisRoot then some _ else none) = some X at hX
      split at hX
      · exact (Option.some.inj hX).symm
      · cases hX
    subst X
    cases ha
  | succ i ih => exact (ShareFrame.event (r := r) y i).backed ih

private theorem fgBeforeCall_eq_replay (y : V) (i p : Nat) :
    fgBeforeCall r y i p = ((eventLog r y i).take p).foldl replayStep
      (Reads.atCut r y i).node.fg := by
  unfold fgBeforeCall
  congr 1
  funext st e
  cases h : e.cut with
  | ac ℓ => simp [replayStep, h]
  | fg l =>
    cases l with
    | block B accepted => cases accepted <;> simp [replayStep, h]
    | attest B a => simp [replayStep, h]
    | attestation a => simp [replayStep, h]

/-- Replaying an event's full call log reaches the next cut's FG store. -/
theorem CallReplayFull (y : V) (i : Nat) :
    fgBeforeCall r y i (eventLog r y i).length = (Reads.atCut r y (i + 1)).node.fg := by
  rw [fgBeforeCall_eq_replay, List.take_length]
  exact (ShareFrame.event (r := r) y i).replay

/-- **Every logged AC call reads the replayed frame**: its label's frame is the frame of the FG
store replayed to its log index. -/
theorem acCall_frame_eq_replay {y : V} {i q : Nat} {e : LogEntry (params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y i)))} (he : (eventLog r y i)[q]? = some e)
    (hc : e.cut = .ac ℓ) : ℓ.frame = (fgBeforeCall r y i q).toFrame := by
  rw [fgBeforeCall_eq_replay]
  exact (ShareFrame.event (r := r) y i).acFrame q e ℓ he hc

/-- A logged refused block call is refused by the store before it: the FG store replayed to
its log index does not accept the block. -/
theorem fgBeforeCall_of_refused_block {y i p e B} (he : (eventLog r y i)[p]? = some e)
    (hb : e.cut = .fg (.block B false)) : (fgBeforeCall r y i p).onBlock B = none := by
  rw [fgBeforeCall_eq_replay]
  exact ((ShareFrame.event (r := r) y i).blocks p e B false he hb).1 rfl

/-- A logged block call has its parent stored in the FG store replayed to its log index: every
block call comes from an item whose parent the receiving store already holds. -/
theorem fgBeforeCall_parent_of_blockCall {y i p e B acc} (he : (eventLog r y i)[p]? = some e)
    (hb : e.cut = .fg (.block B acc)) :
    ∃ pr, B.parent = some pr ∧ ((fgBeforeCall r y i p).blocks pr).isSome := by
  rw [fgBeforeCall_eq_replay]
  exact ((ShareFrame.event (r := r) y i).blocks p e B acc he hb).2

/-- The accepted-block cut, not the AC proposal or wire release, is the store write. -/
theorem fgBeforeCall_of_accepted_block {y i p e B} (he : (eventLog r y i)[p]? = some e)
    (hb : e.cut = .fg (.block B true)) :
    (fgBeforeCall r y i p).onBlock B = some (fgBeforeCall r y i (p+1)) := by
  have hp := List.getElem?_eq_some_iff.mp he
  have hfull := (ShareFrame.event (r := r) y i).checked
  rw [← List.take_append_drop (p+1) (eventLog r y i), List.foldlM_append] at hfull
  cases hpost : ((eventLog r y i).take (p+1)).foldlM checkedStep (Reads.atCut r y i).node.fg with
  | none => simp [hpost] at hfull
  | some post =>
    have hpost' := hpost
    rw [List.take_succ_eq_append_getElem hp.1, List.foldlM_append, hp.2] at hpost'
    cases hpre : ((eventLog r y i).take p).foldlM checkedStep (Reads.atCut r y i).node.fg with
    | none => simp [hpre] at hpost'
    | some pre =>
      simp [hpre, checkedStep, hb] at hpost'
      rw [fgBeforeCall_eq_replay, fgBeforeCall_eq_replay,
        foldlM_checked_eq _ _ _ hpre, foldlM_checked_eq _ _ _ hpost]
      exact hpost'

private theorem mem_atts_fgBeforeCall_of_le {y i k p a} (hk : k ≤ p)
    (ha : a ∈ (fgBeforeCall r y i k).atts) : a ∈ (fgBeforeCall r y i p).atts := by
  rw [fgBeforeCall_eq_replay] at ha ⊢
  have hl := List.take_append_drop k ((eventLog r y i).take p)
  rw [List.take_take, min_eq_left hk] at hl
  rw [← hl, List.foldl_append]
  exact mem_replay_atts _ _ ha

private theorem mem_atts_fgBeforeCall_of_attestation {y i k e a}
    (he : (eventLog r y i)[k]? = some e) (hcut : e.cut = .fg (.attestation a)) :
    a ∈ (fgBeforeCall r y i (k+1)).atts := by
  have hp := List.getElem?_eq_some_iff.mp he
  rw [fgBeforeCall_eq_replay, List.take_succ_eq_append_getElem hp.1, List.foldl_append, hp.2]
  simp only [List.foldl_cons, List.foldl_nil, replayStep, hcut]
  exact Store.mem_onAttestation (Or.inr rfl)

private theorem mem_atts_atCut_of_call {y i p a}
    (ha : a ∈ (fgBeforeCall r y i p).atts) :
    a ∈ (Reads.atCut r y (i+1)).node.fg.atts := by
  rw [fgBeforeCall_eq_replay] at ha
  have hr := (ShareFrame.event (r := r) y i).replay
  rw [← List.take_append_drop p (eventLog r y i), List.foldl_append] at hr
  exact hr ▸ mem_replay_atts _ _ ha

private theorem mem_atts_fgBeforeCall_of_earlier {y j k i p a} (h : Earlier j k i p)
    (ha : a ∈ (fgBeforeCall r y j (k + 1)).atts) : a ∈ (fgBeforeCall r y i p).atts := by
  rcases h with h | ⟨rfl, h⟩
  · have hcarry : ∀ l, j+1 ≤ l → a ∈ (Reads.atCut r y l).node.fg.atts := by
      intro l hl
      induction hl with
      | refl => exact mem_atts_atCut_of_call ha
      | @step l _ ih =>
        rw [← (ShareFrame.event (r := r) y l).replay]
        exact mem_replay_atts _ _ ih
    rw [fgBeforeCall_eq_replay]
    exact mem_replay_atts _ _ (hcarry i h)
  · exact mem_atts_fgBeforeCall_of_le h ha

/-- A row processed at an earlier event is in the pool of every call of a later event. -/
theorem mem_atts_of_processed {y k i p a} (hk : k < i) (h : ProcessAttAt r y k a) :
    a ∈ (fgBeforeCall r y i p).atts := by
  rcases h with ⟨_, e, he, hc⟩ | ⟨C, ⟨_, e, he, hc⟩, hrow⟩
  · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
    exact mem_atts_fgBeforeCall_of_earlier (Or.inl hk) (mem_atts_fgBeforeCall_of_attestation hq hc)
  · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
    refine mem_atts_fgBeforeCall_of_earlier (k := q) (Or.inl hk) ?_
    obtain ⟨parent, σ, _, _, _, _, _, hpost⟩ :=
      Goldilocks.Store.onBlock_eq_some (fgBeforeCall_of_accepted_block hq hc)
    rw [hpost]
    exact Goldilocks.Store.mem_addAtts (Or.inr hrow)

private theorem replay_reach_held {sp : Goldilocks.AC.ACParams} {genesis : (epbsAC sp).Payload}
    (fg : Store sp.toParams (epbsAC sp).Payload) (log : List (LogEntry sp)) :
    (fg.Reachable genesis → (log.foldl replayStep fg).Reachable genesis) ∧
    fg.tree ⊆ (log.foldl replayStep fg).tree := by
  induction log generalizing fg with
  | nil => exact ⟨id, fun _ h => h⟩
  | cons e log ih =>
    obtain ⟨hr, ht⟩ := ih (replayStep fg e)
    refine ⟨fun h => hr ?_, fun B h => ht ?_⟩ <;> unfold replayStep
    · split
      · rename_i C _
        cases he : fg.onBlock C with
        | none => exact h
        | some post => exact h.tail (Or.inl ⟨C, he⟩)
      · exact h.tail (Or.inr ⟨_, rfl⟩)
      · exact h
    · split
      · rename_i C _
        cases he : fg.onBlock C with
        | none => exact h
        | some post =>
          obtain ⟨_, _, hfree, _, _, _, hb, _, _⟩ := Store.onBlock_fields he
          change post.blocks B.root = some B
          change fg.blocks B.root = some B at h
          have hn : B.root ≠ C.root := by
            intro heq
            rw [heq, hfree] at h
            cases h
          rw [hb, Function.update_of_ne hn]
          exact h
      · rename_i a _
        change (fg.onAttestation a).blocks B.root = some B
        rw [(Store.onAttestation_fields fg a).1]
        exact h
      · exact h

theorem reachable_fgBeforeCall (y : V) (i p : Nat) :
    (fgBeforeCall r y i p).Reachable (epbsAC (params (Reads.atCut r y i))).genesisPayload := by
  rw [fgBeforeCall_eq_replay]
  exact (replay_reach_held _ _).1 (reachable_atCut y i)

theorem fgBeforeCall_tree_bounds (y : V) (i p : Nat) :
    (Reads.atCut r y i).node.fg.tree ⊆ (fgBeforeCall r y i p).tree ∧
      (fgBeforeCall r y i p).tree ⊆ (Reads.atCut r y (i+1)).node.fg.tree := by
  rw [fgBeforeCall_eq_replay]
  have hr := (ShareFrame.event (r := r) y i).replay
  rw [← List.take_append_drop p (eventLog r y i), List.foldl_append] at hr
  let genesis := (epbsAC (params (Reads.atCut r y i))).genesisPayload
  exact ⟨(replay_reach_held _ _ (genesis := genesis)).2,
    hr ▸ (replay_reach_held _ _ (genesis := genesis)).2⟩

/-- A prefix of the actual call log lies between the engine event's endpoint heights. -/
theorem hmax_bounds_fgBeforeCall (y : V) (i p : Nat) :
    (Reads.atCut r y i).node.fg.hmax ≤ (fgBeforeCall r y i p).hmax ∧
      (fgBeforeCall r y i p).hmax ≤ (Reads.atCut r y (i+1)).node.fg.hmax := by
  let log := eventLog r y i
  let fg := (Reads.atCut r y i).node.fg
  rw [fgBeforeCall_eq_replay]
  change fg.hmax ≤ ((log.take p).foldl replayStep fg).hmax ∧
    ((log.take p).foldl replayStep fg).hmax ≤ (Reads.atCut r y (i+1)).node.fg.hmax
  refine ⟨replay_height fg _, ?_⟩
  have hr : log.foldl replayStep fg = (Reads.atCut r y (i+1)).node.fg :=
    (ShareFrame.event (r := r) y i).replay
  rw [← List.take_append_drop p log, List.foldl_append] at hr
  rw [← hr]
  exact replay_height _ _

/-- A prefix of the actual call log lies between the engine event's endpoint justified
heights. -/
theorem hj_bounds_fgBeforeCall (y : V) (i p : Nat) :
    (Reads.atCut r y i).node.fg.hj ≤ (fgBeforeCall r y i p).hj ∧
      (fgBeforeCall r y i p).hj ≤ (Reads.atCut r y (i+1)).node.fg.hj := by
  let log := eventLog r y i
  let fg := (Reads.atCut r y i).node.fg
  rw [fgBeforeCall_eq_replay]
  change fg.hj ≤ ((log.take p).foldl replayStep fg).hj ∧
    ((log.take p).foldl replayStep fg).hj ≤ (Reads.atCut r y (i+1)).node.fg.hj
  refine ⟨replay_hj fg _, ?_⟩
  have hr : log.foldl replayStep fg = (Reads.atCut r y (i+1)).node.fg :=
    (ShareFrame.event (r := r) y i).replay
  rw [← List.take_append_drop p log, List.foldl_append] at hr
  rw [← hr]
  exact replay_hj _ _

/-- The justified height is monotone across engine cuts. -/
theorem hj_mono_atCut (y : V) : Monotone fun i => (Reads.atCut r y i).node.fg.hj :=
  monotone_nat_of_le_succ (fun i => by
    simpa [fgBeforeCall] using (hj_bounds_fgBeforeCall y i 0).2)

/-- The justified height of a store before a call is at most that of every store before a
call of a later event. -/
theorem hj_le_fgBeforeCall_of_lt (y : V) {k j : Nat} (hkj : k < j) (q p : Nat) :
    (fgBeforeCall r y k q).hj ≤ (fgBeforeCall r y j p).hj :=
  (hj_bounds_fgBeforeCall y k q).2.trans
    ((hj_mono_atCut y (Nat.succ_le_of_lt hkj)).trans (hj_bounds_fgBeforeCall y j p).1)

/-- FG height is monotone across engine cuts, even with multiple calls per event. -/
theorem hmax_mono_atCut (y : V) : Monotone fun i => (Reads.atCut r y i).node.fg.hmax :=
  monotone_nat_of_le_succ (fun i => by
    simpa [fgBeforeCall] using (hmax_bounds_fgBeforeCall y i 0).2)

theorem held_atCut_mono (y : V) {i j : Nat} (h : i ≤ j) {B}
    (hB : B ∈ (Reads.atCut r y i).node.fg.tree) : B ∈ (Reads.atCut r y j).node.fg.tree := by
  induction h with
  | refl => exact hB
  | @step k _ ih => exact ((ShareFrame.event (r := r) y k).held B ih).1

theorem isCall_of_log_index {y i p} (hp : p < (eventLog r y i).length) : IsCall r y i := by
  refine ⟨?_, fun he => by simp [he] at hp⟩
  by_contra! hh
  have he := List.getElem?_eq_none hh
  simp [eventLog, he] at hp

/-- A successful block call leaves the accepted block held at the next event cut. -/
theorem accepted_mem_post {y i B} (h : AcceptAt r y i B) :
    B ∈ (Reads.atCut r y (i + 1)).node.fg.tree :=
  ((ShareFrame.event (r := r) y i).tree B).mpr (Or.inr h.2)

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
        ∃ S : Finset (Fin (Fintype.card V)), gp.quorum.On (st.σ Pr.root).chain S ∧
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
    rcases ((ShareFrame.event (r := r) y i).tree B).mp hB with hb | ⟨e, he, hc⟩
    · rcases ih hb with hg | ⟨k, hk, ha⟩
      · exact Or.inl hg
      · exact Or.inr ⟨k, by omega, ha⟩
    · have hi : i < r.2.events.length := by
        by_contra! h
        have hn := List.getElem?_eq_none_iff.mpr h
        simp [eventLog, hn] at he
      exact Or.inr ⟨i, Nat.lt_succ_self _, hi, e, he, hc⟩

/-- The signing event leaves the signed FG entry held, with the height it signed. -/
theorem signAt_entry_post {y i att} (hs : SignAt r y i att) :
    let st := (Reads.atCut r y (i + 1)).node.fg
    ∃ B ∈ st.tree, B.root = att.T ∧ (st.σ B.root).h = att.h := by
  obtain ⟨B, _, e, he, hc⟩ := hs
  exact (ShareFrame.event (r := r) y i).sign (reachable_atCut (r := r) y i) e he B att hc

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
  obtain ⟨O, hO, o, ho, hoauth, homsg⟩ := rowsBacked_atCut y (i + 1) B hB row ha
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
