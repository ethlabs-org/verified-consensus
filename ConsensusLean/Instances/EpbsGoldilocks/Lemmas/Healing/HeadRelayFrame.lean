module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

public section

/-! # AC steps and call-log frames behind the head relay

The ePBS AC step keeps or grows the HEAD pool, the envelopes, the tallies and the block log
(`HeadStep`, `HeadIn`, the tally and envelope step lemmas). `HeadFrame` follows a node's local
actions through its call log: what the pool, envelopes, tallies, store and `seen` keep, and which
logged call admits each new entry. Part of `Lemmas/Healing/HeadRelay.lean`'s proof. -/

namespace Consensus.EpbsGoldilocks
namespace AC

variable {sp : Goldilocks.AC.ACParams}

/-- The pool holds `v` stamped at or before `T`, or two other ballots of its signer and slot so
stamped. -/
def HeadIn {n : Nat} (v : HeadVote n) (T : Time) (A : State n) : Prop :=
  (∃ u ≤ T, (v, u) ∈ A.heads) ∨ ∃ v₁ v₂ : HeadVote n, v₁ ≠ v₂ ∧ v₁ ≠ v ∧ v₂ ≠ v ∧
    v₁.signer = v.signer ∧ v₂.signer = v.signer ∧ v₁.slot = v.slot ∧ v₂.slot = v.slot ∧
    (∃ u ≤ T, (v₁, u) ∈ A.heads) ∧ ∃ u ≤ T, (v₂, u) ∈ A.heads

theorem headIn_iff {n : Nat} {v : HeadVote n} {T : Time} {A : State n} : HeadIn v T A ↔
    ((∃ u ≤ T, (v, u) ∈ A.heads) ∨ ∃ v₁ v₂ : HeadVote n, v₁ ≠ v₂ ∧ v₁ ≠ v ∧ v₂ ≠ v ∧
      v₁.signer = v.signer ∧ v₂.signer = v.signer ∧ v₁.slot = v.slot ∧ v₂.slot = v.slot ∧
      (∃ u ≤ T, (v₁, u) ∈ A.heads) ∧ ∃ u ≤ T, (v₂, u) ∈ A.heads) := Iff.rfl

theorem HeadIn.mono {n : Nat} {v : HeadVote n} {T : Time} {A B : State n} (h : HeadIn v T A)
    (hs : ∀ x ∈ A.heads, x ∈ B.heads) : HeadIn v T B :=
  h.imp (fun ⟨u, hu, hm⟩ => ⟨u, hu, hs _ hm⟩)
    fun ⟨v₁, v₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, hu₁, hm₁⟩, u₂, hu₂, hm₂⟩ =>
      ⟨v₁, v₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, hu₁, hs _ hm₁⟩, u₂, hu₂, hs _ hm₂⟩

/-- What a receipt does to a pool: it grows; a new entry is the received ballot, stamped at the
call, of a slot at most the call's and not held before; distinct ballots stay distinct, and then a
ballot received in its window counts. -/
theorem receive_pool {α : Type} (P : Pool sp.n α) (t : Time) (v : Ballot sp.n α) :
    (∀ x ∈ P, x ∈ P.receive sp t (fun _ => True) v) ∧
      (∀ x ∈ P.receive sp t (fun _ => True) v, x ∉ P →
        x = (v, t) ∧ v.slot ≤ sp.slot t ∧ v ∉ P.map Prod.fst) ∧
      ((P.map Prod.fst).Nodup → ((P.receive sp t (fun _ => True) v).map Prod.fst).Nodup ∧
        (v.slot ≤ sp.slot t → sp.slot t ≤ v.slot + 1 →
          (P.receive sp t (fun _ => True) v).counts v)) := by
  classical
  unfold Pool.receive
  dsimp only
  split_ifs with hc
  · have hv : v ∉ P.map Prod.fst := fun h => hc.2.2.2.1 (List.mem_filter.mpr ⟨h, by simp⟩)
    exact ⟨fun _ => List.mem_cons_of_mem _,
      fun x hx hn => ⟨(List.mem_cons.mp hx).resolve_right hn, hc.2.1, hv⟩,
      fun hn => ⟨List.nodup_cons.mpr ⟨hv, hn⟩, fun _ _ => .inl List.mem_cons_self⟩⟩
  · refine ⟨fun _ => id, fun _ hx hn => absurd hx hn, fun hn => ⟨hn, fun h₁ h₂ => ?_⟩⟩
    by_cases hv : v ∈ P.map Prod.fst
    · exact .inl hv
    -- two other ballots of the signer and slot fill the pool
    have hl := not_lt.mp fun hl => hc ⟨trivial, h₁, h₂, fun h => hv (List.mem_filter.mp h).1, hl⟩
    rw [← List.toFinset_card_of_nodup (hn.filter _)] at hl
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hl
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha hb
    exact .inr ⟨a, ha.1, b, hb.1, hab, ha.2.1, hb.2.1, ha.2.2, hb.2.2⟩

/-- The pool's ballots are distinct. -/
def HeadsNodup {n : Nat} (A : State n) : Prop := (A.heads.map Prod.fst).Nodup

theorem headsNodup_iff {n : Nat} {A : State n} : HeadsNodup A ↔ (A.heads.map Prod.fst).Nodup :=
  Iff.rfl

/-- One AC step at time `t` from `A` to `B`: the pool grows; a new entry is stamped `t` with a
ballot of a slot at most `t`'s; distinctness is kept. -/
def HeadStep (t : Time) (A B : State sp.n) : Prop :=
  (∀ x ∈ A.heads, x ∈ B.heads) ∧
    (∀ x ∈ B.heads, x ∈ A.heads ∨ (x.2 = t ∧ x.1.slot ≤ sp.slot t)) ∧
    (HeadsNodup A → HeadsNodup B)

theorem headStep_iff {t : Time} {A B : State sp.n} : HeadStep (sp := sp) t A B ↔
    (∀ x ∈ A.heads, x ∈ B.heads) ∧
      (∀ x ∈ B.heads, x ∈ A.heads ∨ (x.2 = t ∧ x.1.slot ≤ sp.slot t)) ∧
      (HeadsNodup A → HeadsNodup B) := Iff.rfl

private theorem HeadStep.of_eq {t : Time} {A B : State sp.n} (h : B.heads = A.heads) :
    HeadStep (sp := sp) t A B :=
  ⟨fun x hx => h ▸ hx, fun x hx => Or.inl (h ▸ hx), fun hn => by
    unfold HeadsNodup at hn ⊢; rw [h]; exact hn⟩

private theorem HeadStep.trans {t : Time} {A B C : State sp.n} (h : HeadStep (sp := sp) t A B)
    (h' : HeadStep (sp := sp) t B C) : HeadStep (sp := sp) t A C :=
  ⟨fun x hx => h'.1 x (h.1 x hx), fun x hx => (h'.2.1 x hx).elim (h.2.1 x) Or.inr,
    fun hn => h'.2.2 (h.2.2 hn)⟩

/-- A receipt: a HEAD enters stamped `t` with its slot window; other messages keep the pool. -/
private theorem headStep_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    HeadStep (sp := sp) t A (receive sp A t m) := by
  cases m with
  | head v =>
    obtain ⟨hg, hn, hd⟩ := receive_pool A.heads t v
    refine headStep_iff.mpr
      ⟨hg, fun x hx => or_iff_not_imp_left.mpr fun h => ?_, fun h => (hd h).1⟩
    obtain ⟨rfl, hs, -⟩ := hn x hx h
    exact ⟨rfl, hs⟩
  | _ =>
    refine .of_eq ?_
    dsimp only [receive]
    try split
    all_goals rfl

/-- **A HEAD receipt in its window leaves it pooled or capped.** -/
theorem headIn_receive {A : State sp.n} {T t : Time} (hA : ∀ x ∈ A.heads, x.2 ≤ T) (ht : t ≤ T)
    (hn : HeadsNodup A) {v : HeadVote sp.n} (h1 : v.slot ≤ sp.slot t)
    (h2 : sp.slot t ≤ v.slot + 1) : HeadIn v T (receive sp A t (.head v)) := by
  obtain ⟨-, hnew, hd⟩ := receive_pool A.heads t v
  have hT : ∀ x ∈ (receive sp A t (.head v)).heads, x.2 ≤ T := fun x hx => by
    by_cases h : x ∈ A.heads
    · exact hA x h
    · rwa [(hnew x hx h).1]
  by_cases hv : v ∈ (receive sp A t (.head v)).heads.map Prod.fst
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact .inl ⟨x.2, hT x hx, hx⟩
  · obtain ⟨a, ha, b, hb, hab, has, hbs, hai, hbi⟩ := ((hd hn).2 h1 h2).resolve_left hv
    refine .inr ⟨a, b, hab, fun h => hv (h ▸ ha), fun h => hv (h ▸ hb), hai, hbi, has, hbs, ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact ⟨x.2, hT x hx, hx⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      exact ⟨x.2, hT x hx, hx⟩

/-- A HEAD attempt keeps the pool and emits nothing, or it receives the one HEAD it emits, of the
clock's slot. -/
private theorem tryHead_heads (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    ((tryHead sp A Φ t i).1.heads = A.heads ∧ (tryHead sp A Φ t i).2 = []) ∨
      ∃ v em, v.slot = sp.slot t ∧ (tryHead sp A Φ t i).2 = [em] ∧ em.msg = .head v ∧
        (tryHead sp A Φ t i).1.heads = A.heads.receive sp t (fun _ => True) v := by
  unfold tryHead
  dsimp only
  split
  · exact .inl ⟨rfl, rfl⟩
  split
  · exact .inl ⟨rfl, rfl⟩
  split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, _, rfl, rfl, rfl, optimistic_heads ..⟩

/-- A HEAD attempt: the walk keeps the pool; the own ballot, if any, is received. Every emitted
HEAD is the received one, of the clock's slot. -/
theorem headStep_tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    HeadStep (sp := sp) t A (tryHead sp A Φ t i).1 ∧
      ∀ em ∈ (tryHead sp A Φ t i).2, ∀ v, em.msg = .head v → v.slot = sp.slot t ∧
        ∃ U : State sp.n, U.heads = A.heads ∧
          (tryHead sp A Φ t i).1.heads = (receive sp U t (.head v)).heads := by
  rcases tryHead_heads A Φ t i with ⟨h, he⟩ | ⟨v, em, hs, he, hm, h⟩ <;> rw [he]
  · exact ⟨.of_eq h, List.forall_mem_nil _⟩
  · refine ⟨(headStep_receive A t (.head v)).trans (.of_eq h), fun _ he' w hw => ?_⟩
    obtain rfl := List.mem_singleton.mp he'
    cases hm.symm.trans hw
    exact ⟨hs, A, rfl, h⟩

/-- **What a non-restart AC call does to the HEAD pool**: it takes the HEAD it receives, if any, and
then makes a HEAD attempt or keeps the pool and emits no HEAD. -/
private theorem step_heads (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    let R := (epbsAC sp).step i A Φ t call
    ∃ W : State sp.n, (W.heads = A.heads ∨ ∃ a, call = .message (.head a) ∧
        W.heads = A.heads.receive sp t (fun _ => True) a) ∧
      (R = tryHead sp W (eraseFrame Φ) t i ∨
        R.1.heads = W.heads ∧ ∀ em ∈ R.2, ∀ v, em.msg ≠ .head v) := by
  classical
  cases call with
  | tick =>
    change ∃ W : State sp.n, _ ∧ (tick sp (eraseState A) (eraseFrame Φ) t i = _ ∨
      (tick sp (eraseState A) (eraseFrame Φ) t i).1.heads = _ ∧
        ∀ em ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).2, _)
    unfold tick
    dsimp only
    split
    · exact ⟨A, .inl rfl, .inr ⟨rfl, List.forall_mem_nil _⟩⟩
    split
    · exact ⟨eraseState A, .inl rfl, .inl rfl⟩
    split
    · refine ⟨A, .inl rfl, .inr ?_⟩
      have hU : (if sp.slot t = 0 then eraseState A else
          regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).heads = A.heads := by
        unfold regular record
        dsimp only
        split_ifs <;> (try split) <;> (try split_ifs) <;> rfl
      generalize (if sp.slot t = 0 then eraseState A else
        regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU ⊢
      split
      · refine ⟨hU, fun em hem v hv => ?_⟩
        rw [List.mem_singleton.mp hem] at hv
        cases hv
      · exact ⟨hU, List.forall_mem_nil _⟩
    · exact ⟨A, .inl rfl, .inr ⟨rfl, List.forall_mem_nil _⟩⟩
  | proposal =>
    refine ⟨A, .inl rfl, .inr ⟨?_, List.forall_mem_nil _⟩⟩
    change (proposal sp (eraseState A) (eraseFrame Φ) t).1.heads = A.heads
    unfold proposal
    dsimp only
    split <;> rfl
  | toFG => exact ⟨A, .inl rfl, .inr ⟨rfl, List.forall_mem_nil _⟩⟩
  | message m =>
    refine ⟨_, ?_, .inl rfl⟩
    rw [optimistic_heads]
    cases m with
    | head a => exact .inr ⟨a, rfl, rfl⟩
    | _ =>
      left
      dsimp only [receive]
      try split
      all_goals rfl
  | block B =>
    refine ⟨_, .inl ?_, .inl rfl⟩
    rw [optimistic_heads]
    split <;> rfl
  | restart => exact absurd rfl hc

/-- **Every AC call other than a restart** is a `HeadStep` at its time; its emitted HEADs are
received at that time, from a pool with the call's input pool. -/
theorem headStep_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    HeadStep (sp := sp) t A ((epbsAC sp).step i A Φ t call).1 ∧
      ∀ em ∈ ((epbsAC sp).step i A Φ t call).2, ∀ v, em.msg = .head v → v.slot = sp.slot t ∧
        ∃ U : State sp.n, (∀ x ∈ A.heads, x ∈ U.heads) ∧ HeadStep (sp := sp) t A U ∧
          ((epbsAC sp).step i A Φ t call).1.heads = (receive sp U t (.head v)).heads := by
  obtain ⟨W, hW, h⟩ := step_heads A Φ t i call hc
  have hAW : HeadStep (sp := sp) t A W := hW.elim .of_eq fun ⟨a, _, h⟩ =>
    (headStep_receive A t (.head a)).trans (.of_eq h)
  rcases h with h | ⟨h, he⟩
  · rw [h]
    obtain ⟨h1, h2⟩ := headStep_tryHead W (eraseFrame Φ) t i
    refine ⟨hAW.trans h1, fun em hem v hv => ?_⟩
    obtain ⟨hs, U, hU, he⟩ := h2 em hem v hv
    have hAU := hAW.trans (.of_eq hU)
    exact ⟨hs, U, hAU.1, hAU, he⟩
  · exact ⟨hAW.trans (.of_eq h), fun em hem v hv => (he em hem v hv).elim⟩

/-- **A non-restart AC call adds to the pool only its received HEAD or an emitted one.** -/
private theorem step_new_heads (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ∀ x ∈ ((epbsAC sp).step i A Φ t call).1.heads, x ∉ A.heads →
      call = .message (.head x.1) ∨
        ∃ em ∈ ((epbsAC sp).step i A Φ t call).2, em.msg = .head x.1 := by
  intro x hx hn
  obtain ⟨W, hW, h⟩ := step_heads A Φ t i call hc
  by_cases hxW : x ∈ W.heads
  · rcases hW with hW | ⟨a, rfl, hW⟩
    · exact absurd (hW ▸ hxW) hn
    · obtain ⟨rfl, -⟩ := (receive_pool A.heads t a).2.1 x (hW ▸ hxW) hn
      exact .inl rfl
  · rcases h with h | ⟨h, -⟩
    · rw [h] at hx ⊢
      rcases tryHead_heads W (eraseFrame Φ) t i with ⟨h, -⟩ | ⟨v, em, -, he, hm, h⟩
      · exact absurd (h ▸ hx) hxW
      · obtain ⟨rfl, -⟩ := (receive_pool W.heads t v).2.1 x (h ▸ hx) hxW
        exact .inr ⟨em, he ▸ List.mem_singleton_self _, hm⟩
    · exact absurd (h ▸ hx) hxW

/-- `step_message`: the pool a message call leaves contains the pool its receipt leaves. -/
theorem step_message_heads (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (m : Message sp.n) :
    ∀ x ∈ (receive sp (eraseState A) t m).heads,
      x ∈ ((epbsAC sp).step i A Φ t (.message m)).1.heads := by
  intro x hx
  have h := (headStep_tryHead (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Φ) t)
    (eraseFrame Φ) t i).1.1 x
  rw [optimistic_heads _] at h
  exact h hx

/-- An AC call other than a message's keeps the envelopes. -/
private theorem step_envelopes (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) :
    ((epbsAC sp).step i A Φ t call).1.envelopes = A.envelopes ∨ ∃ m, call = .message m ∧
      ((epbsAC sp).step i A Φ t call).1.envelopes =
        (receive sp (eraseState A) t m).envelopes := by
  cases call with
  | tick => exact .inl (tick_envelopes ..)
  | proposal =>
    left
    change (proposal sp (eraseState A) (eraseFrame Φ) t).1.envelopes = _
    unfold proposal
    dsimp only
    split <;> rfl
  | toFG | restart => exact .inl rfl
  | message m => exact .inr ⟨m, rfl, (tryHead_envelopes ..).trans (optimistic_envelopes ..)⟩
  | block B =>
    refine .inl ((tryHead_envelopes ..).trans ((optimistic_envelopes ..).trans ?_))
    split <;> rfl

/-- **Every AC call other than a restart keeps the envelope receipts**; a received envelope is
held after the call unless it is rooted at genesis (which carries no payload, so its envelope is
dropped); no call emits an envelope. -/
theorem envelopes_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    (∀ x ∈ A.envelopes, x ∈ ((epbsAC sp).step i A Φ t call).1.envelopes) ∧
      (∀ P, call = .message (.envelope P) →
        (∃ u, (P, u) ∈ ((epbsAC sp).step i A Φ t call).1.envelopes) ∨ P.root = sp.genesisRoot) ∧
      ∀ em ∈ ((epbsAC sp).step i A Φ t call).2, ∀ P, em.msg ≠ .envelope P := by
  refine ⟨fun _ hx => (step_payload_mono i A Φ t call).1 hx, ?_, fun em hem P hP => ?_⟩
  · rintro P rfl
    refine or_iff_not_imp_right.mpr fun hg => ?_
    rw [show ((epbsAC sp).step i A Φ t (.message (.envelope P))).1.envelopes = _ from
      (tryHead_envelopes ..).trans (optimistic_envelopes ..)]
    exact receive_envelope_holds sp (eraseState A) t P hg
  · rcases (Family.step_emits A Φ t i call hc).2 em hem with ⟨_, h, -⟩ | ⟨_, h, -⟩ <;>
      cases h.symm.trans hP

/-- **A call adds only envelopes not rooted at genesis**: every envelope the call leaves was
held before it or is rooted away from genesis (genesis carries no payload, so its envelope is
dropped on receipt). -/
theorem envelopes_step_new (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) :
    ∀ x ∈ ((epbsAC sp).step i A Φ t call).1.envelopes,
      x ∈ A.envelopes ∨ x.1.root ≠ sp.genesisRoot := by
  intro x hx
  rcases step_envelopes A Φ t i call with h | ⟨m, -, h⟩ <;> rw [h] at hx
  · exact .inl hx
  · cases m <;> dsimp only [receive] at hx <;> (try split at hx) <;> (try exact .inl hx)
    rename_i hn
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr fun hg => hn (.inr hg)
    · exact .inl hx

/-- **An emitted HEAD's target is in the frame** when the frame holds its root `F`, and a held
envelope binds the payload of a FULL target. -/
private theorem tryHead_full_ready (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hF : Φ.F ∈ Φ.tree) {e : Em sp} (he : e ∈ (tryHead sp A Φ t self).2) {h : HeadVote sp.n}
    (hm : e.msg = .head h) (hfull : h.target.status = .full) :
    ∃ B ∈ Φ.tree, B.root = h.target.root ∧ ∃ p, A.holds p ∧ p.Binds B id := by
  classical
  have hW : ∃ B ∈ Φ.tree, B.root = (walk sp A Φ t false).2.1.root := by
    have hb := fun x => (beacon_mem (sp := sp) (Φ := Φ) x).elim id (fun h => h ▸ hF)
    exact root_of_extends ⟨_, hb _, rfl⟩ (headWalk_extends _ _ _ _ _ _ _ _ _ _ (hb _))
  unfold tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  rw [List.mem_singleton.mp he] at hm
  cases hm
  -- a FULL ready node in the frame
  have use (x : Node) (hx : x.status = .full) (hroot : ∃ B ∈ Φ.tree, B.root = x.root)
      (hready : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ x → ReadyPayload C A.holds
        (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
          (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) :
      ∃ B ∈ Φ.tree, B.root = x.root ∧ ∃ p, A.holds p ∧ p.Binds B id := by
    obtain ⟨B, hB, hr⟩ := hroot
    have hxe : (⟨B.root, .full⟩ : Node) = x := by rw [hr, ← hx]
    obtain ⟨p, hp, hb, -⟩ := hready B hB (hxe ▸ .refl)
    exact ⟨B, hB, hr, p, hp, hb⟩
  dsimp only at hfull ⊢
  split_ifs at hfull ⊢ with hready
  · exact use _ hfull hW hready
  · generalize hy : Confirmation.deepest Φ _ = y at hfull ⊢
    cases y with
    | none => cases hfull
    | some y =>
      have hspec := (Confirmation.deepest_spec hy).1
      exact use y hfull (root_of_extends ⟨Φ.F, hF, rfl⟩ hspec.1) hspec.2.2

/-- An emitted HEAD `h` of the tally `q` with a FULL target names a block of the tally's frame
whose payload an envelope held in `U` binds, when the frame holds its root. -/
def FullReady (q : Tally sp.n) (h : HeadVote sp.n) (U : State sp.n) : Prop :=
  q.frame.F ∈ q.frame.tree → h.target.status = .full →
    ∃ B ∈ q.frame.tree, B.root = h.target.root ∧ ∃ p, U.holds p ∧ p.Binds B id

theorem fullReady_iff {q : Tally sp.n} {h : HeadVote sp.n} {U : State sp.n} :
    FullReady q h U ↔ q.frame.F ∈ q.frame.tree → h.target.status = .full →
    ∃ B ∈ q.frame.tree, B.root = h.target.root ∧ ∃ p, U.holds p ∧ p.Binds B id := Iff.rfl

private theorem FullReady.mono {q : Tally sp.n} {h : HeadVote sp.n} {U W : State sp.n}
    (hr : FullReady q h U) (hUW : ∀ x ∈ U.envelopes, x ∈ W.envelopes) : FullReady q h W :=
  fun hF hf => let ⟨B, hB, hBr, p, ⟨u, hu⟩, hb⟩ := hr hF hf; ⟨B, hB, hBr, p, ⟨u, hUW _ hu⟩, hb⟩

/-- The regular tally of the tick at `ts(s+1) + 2Δ` on `A`: it reads exactly `A`'s slot-`s`
pool, and supports exactly the entries stamped before the early cut `ts s + 2Δ` whose target is
resolved before it; `A` is joined then. -/
def RegTally (A : State sp.n) (q : Tally sp.n) : Prop :=
  q.time = sp.ts (q.slot + 1 : Nat) + 2 * sp.Δ ∧ joined sp A q.time ∧
    (∀ a u, (a, u) ∈ A.heads → a.slot = q.slot → a ∈ q.heads.held) ∧
    (∀ a ∈ q.heads.support, ∃ u < sp.ts q.slot + 2 * sp.Δ,
      (a, u) ∈ A.heads ∧ a.slot = q.slot) ∧
    (∀ a ∈ q.heads.held, ∃ u, (a, u) ∈ A.heads ∧ a.slot = q.slot) ∧
    ∀ a u, (a, u) ∈ A.heads → a.slot = q.slot → u < sp.ts q.slot + 2 * sp.Δ →
      (eraseState A).headStamp q.frame a < Goldilocks.AC.ETime.of (sp.ts q.slot + 2 * sp.Δ) →
      a ∈ q.heads.support

theorem regTally_iff {A : State sp.n} {q : Tally sp.n} :
    RegTally A q ↔ q.time = sp.ts (q.slot + 1 : Nat) + 2 * sp.Δ ∧ joined sp A q.time ∧
      (∀ a u, (a, u) ∈ A.heads → a.slot = q.slot → a ∈ q.heads.held) ∧
      (∀ a ∈ q.heads.support, ∃ u < sp.ts q.slot + 2 * sp.Δ,
        (a, u) ∈ A.heads ∧ a.slot = q.slot) ∧
      (∀ a ∈ q.heads.held, ∃ u, (a, u) ∈ A.heads ∧ a.slot = q.slot) ∧
      ∀ a u, (a, u) ∈ A.heads → a.slot = q.slot → u < sp.ts q.slot + 2 * sp.Δ →
        (eraseState A).headStamp q.frame a < Goldilocks.AC.ETime.of (sp.ts q.slot + 2 * sp.Δ) →
        a ∈ q.heads.support :=
  Iff.rfl

private theorem regular_tallies_eq (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (regular sp A Φ t s).tallies = ⟨.regular, Φ, t, s,
      {A.headView Φ s ⊤ with support :=
        (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support},
      none, none, none⟩ :: A.tallies := by
  unfold regular record
  dsimp only
  split <;> (try split_ifs) <;> rfl

private theorem regTally_of (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (hj : joined sp A t) (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) (h0 : sp.slot t ≠ 0) :
    RegTally (sp := sp) A ⟨.regular, Φ, t, sp.slot t - 1,
      {(eraseState A).headView Φ (sp.slot t - 1) ⊤ with support :=
        ((eraseState A).headView Φ (sp.slot t - 1)
          (Goldilocks.AC.ETime.of (sp.ts (sp.slot t - 1 : Nat) + 2 * sp.Δ))).support},
      none, none, none⟩ := by
  have hs : sp.slot t - 1 + 1 = sp.slot t := by omega
  refine ⟨by dsimp only; rw [hs]; exact ht, hj, fun a u hu ha => ?_, fun a ha => ?_,
    fun a ha => ?_, fun a u hu ha hut hst => ?_⟩
  · exact (mem_read_held (stamp := (eraseState A).headStamp Φ)).mpr
      ⟨u, hu, ha, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top u)⟩
  · obtain ⟨u, hm, hs, hu⟩ := mem_read_held.mp (mem_read_support.mp ha).1
    exact ⟨u, WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hu), hm, hs⟩
  · obtain ⟨u, hm, hs, -⟩ := (mem_read_held (stamp := (eraseState A).headStamp Φ)).mp ha
    exact ⟨u, hm, hs⟩
  · exact mem_read_support.mpr ⟨mem_read_held.mpr ⟨u, hu, ha,
      WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hut)⟩, hst⟩

/-- New tallies on top of `A`'s, each with `P`. -/
private def NewWith (P : Tally sp.n → Prop) (A U : State sp.n) : Prop :=
  ∃ qs, U.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, P q

private theorem NewWith.of_eq {P : Tally sp.n → Prop} {A U : State sp.n}
    (h : U.tallies = A.tallies) : NewWith P A U :=
  ⟨[], h, List.forall_mem_nil _⟩

private theorem NewWith.one {P : Tally sp.n → Prop} {A U : State sp.n} {q : Tally sp.n}
    (h : U.tallies = q :: A.tallies) (hq : P q) : NewWith P A U :=
  ⟨[q], h, List.forall_mem_singleton.mpr hq⟩

private theorem NewWith.trans {P : Tally sp.n → Prop} {A U W : State sp.n} (h : NewWith P A U)
    (k : NewWith P U W) : NewWith P A W := by
  obtain ⟨xs, hx, hxs⟩ := h
  obtain ⟨ys, hy, hys⟩ := k
  exact ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], List.forall_mem_append.mpr ⟨hys, hxs⟩⟩

private theorem NewWith.mono {P Q : Tally sp.n → Prop} {A U : State sp.n} (h : NewWith P A U)
    (hPQ : ∀ q, P q → Q q) : NewWith Q A U :=
  let ⟨qs, hq, h⟩ := h; ⟨qs, hq, fun q hm => hPQ q (h q hm)⟩

/-- An optimistic tally read in its slot before `ts s + 2Δ`, whose supporters are pooled in
`P`. -/
def OptTally (P : State sp.n) (q : Tally sp.n) : Prop :=
  q.slot = sp.slot q.time ∧ q.time < sp.ts q.slot + 2 * sp.Δ ∧
    ∀ a ∈ q.heads.support, ∃ u, (a, u) ∈ P.heads ∧ a.slot = q.slot

theorem optTally_iff {P : State sp.n} {q : Tally sp.n} :
    OptTally P q ↔ q.slot = sp.slot q.time ∧ q.time < sp.ts q.slot + 2 * sp.Δ ∧
    ∀ a ∈ q.heads.support, ∃ u, (a, u) ∈ P.heads ∧ a.slot = q.slot := Iff.rfl

/-- An optimistic tally at `t` on `Φ`, with its supporters in the pool of `P`. -/
private def OptAt (Φ : Frame sp.n) (t : Time) (P : State sp.n) (q : Tally sp.n) : Prop :=
  q.frame = Φ ∧ q.time = t ∧ q.kind = .optimistic ∧ q.emittedHead = none ∧ OptTally (sp := sp) P q

private theorem OptAt.mono {Φ : Frame sp.n} {t : Time} {P U : State sp.n} {q : Tally sp.n}
    (h : OptAt Φ t P q) (hU : ∀ x ∈ P.heads, x ∈ U.heads) : OptAt Φ t U q :=
  let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, fun a ha => let ⟨u, hu, hs⟩ := h7 a ha; ⟨u, hU _ hu, hs⟩⟩

private theorem optimistic_new (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    NewWith (OptAt Φ t A) A (optimistic sp A Φ t) := by
  classical
  have record (U : State sp.n) (x : Node) : (record sp U Φ x).tallies = U.tallies := by
    unfold record
    split <;> rfl
  have hO (h : joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ) : OptAt Φ t A
      ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none, none, none⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, h.2.2, fun a ha =>
      mem_headView_held (Φ := Φ) (Finset.mem_of_mem_filter _ ha)⟩
  unfold optimistic
  dsimp only
  split <;> split_ifs with hc <;> first
    | exact .of_eq rfl
    | exact .of_eq (record _ _)
    | exact .one rfl (hO hc)
    | exact .one (record _ _) (hO hc)

/-- A voter tally `q` read by a walk on `W`: its heads are `W`'s voter views at its time and
frame, of the slot before its time's, where `W` is joined. -/
def VoterTally (W : State sp.n) (q : Tally sp.n) : Prop :=
  q.heads = views sp W q.frame q.time false ∧ q.slot = sp.slot q.time - 1 ∧ joined sp W q.time

theorem voterTally_iff {W : State sp.n} {q : Tally sp.n} : VoterTally (sp := sp) W q ↔
    q.heads = views sp W q.frame q.time false ∧ q.slot = sp.slot q.time - 1 ∧
      joined sp W q.time := Iff.rfl

/-- **The new tallies of a HEAD attempt**: its walk's voter tally, which carries the ballot it
emits, and then an optimistic one. -/
private theorem tryHead_new (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    NewWith (fun q => OptAt Φ t (tryHead sp A Φ t i).1 q ∨ q.frame = Φ ∧ q.time = t ∧
      q.kind = .voter ∧ VoterTally (sp := sp) A q ∧ ∀ h, q.emittedHead = some h →
        ∃ em ∈ (tryHead sp A Φ t i).2, em.msg = .head h) A (tryHead sp A Φ t i).1 := by
  classical
  unfold tryHead
  dsimp only
  split
  · exact .of_eq rfl
  rename_i hgate
  have hj : joined sp A t := not_not.mp (not_or.mp hgate).1
  split
  · exact .of_eq rfl
  split
  · exact .one rfl (.inr ⟨rfl, rfl, rfl, ⟨rfl, rfl, hj⟩, nofun⟩)
  · refine .trans (.one rfl (.inr ⟨rfl, rfl, rfl, ⟨rfl, rfl, hj⟩, ?_⟩))
      ((optimistic_new _ Φ t).mono fun q h => .inl (h.mono fun x hx => ?_))
    · rintro h ⟨⟩
      exact ⟨_, List.mem_singleton_self _, rfl⟩
    · rwa [optimistic_heads]

/-- What a new tally `q` says of the call `c` that adds it, made at `t` on the frame `Φ`, from `A`
to `P` with the emissions `es`. An emitted HEAD is one of `es`; an optimistic tally reads the pool
of `P`, a regular one that of `A`; a voter tally is read by a walk on a state `W` with `A`'s pool,
envelopes, erased blocks and restart time, whose pool `P` keeps. -/
private structure StepTally (A : State sp.n) (Φ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call)
    (P : State sp.n) (es : List (Em sp)) (q : Tally sp.n) : Prop where
  frame : q.frame = Φ
  time : q.time = t
  cast : ∀ h, q.emittedHead = some h → (∃ em ∈ es, em.msg = .head h) ∧ joined sp A q.time ∧
    FullReady q h P
  opt : q.kind = .optimistic → OptTally (sp := sp) P q
  reg : q.kind = .regular → c = .tick ∧ RegTally (sp := sp) A q
  voter : q.kind = .voter → ∃ W : State sp.n, VoterTally (sp := sp) W q ∧
    W.restartTime = A.restartTime ∧ (∀ x ∈ A.heads, x ∈ W.heads) ∧ (∀ x ∈ W.heads, x ∈ P.heads) ∧
    (∀ x ∈ A.envelopes, x ∈ W.envelopes) ∧ ∀ x ∈ (eraseState A).blocks, x ∈ W.blocks

private theorem StepTally.of_opt {A P : State sp.n} {Φ : Frame sp.n} {t : Time}
    {c : (epbsAC sp).Call} {es : List (Em sp)} {q : Tally sp.n} (h : OptAt Φ t P q) :
    StepTally A Φ t c P es q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, by simp [h4], fun _ => h5, by simp [h3], by simp [h3]⟩

/-- **Every new tally of a non-restart AC call.** -/
private theorem step_tallies (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    let R := (epbsAC sp).step i A Φ t call
    NewWith (StepTally A (eraseFrame Φ) t call R.1 R.2) A R.1 := by
  classical
  -- a HEAD attempt on `W`
  have attempt (W : State sp.n) (hr : W.restartTime = A.restartTime)
      (hh : ∀ x ∈ A.heads, x ∈ W.heads) (he : ∀ x ∈ A.envelopes, x ∈ W.envelopes)
      (hb : ∀ x ∈ (eraseState A).blocks, x ∈ W.blocks) :
      let R := tryHead sp W (eraseFrame Φ) t i
      NewWith (StepTally A (eraseFrame Φ) t call R.1 R.2) W R.1 := by
    refine (tryHead_new W (eraseFrame Φ) t i).mono fun q h => h.elim .of_opt ?_
    rintro ⟨hf, ht, hk, hV, hm⟩
    refine ⟨hf, ht, fun h hh => ⟨hm h hh, ?_, fun hF hfull => ?_⟩, by simp [hk], by simp [hk],
      fun _ => ⟨W, hV, hr, hh, (headStep_tryHead W (eraseFrame Φ) t i).1.1, he, hb⟩⟩
    · have hj := hV.2.2
      unfold joined at hj ⊢
      rwa [← hr]
    · obtain ⟨em, hem, hm⟩ := hm h hh
      rw [hf] at hF ⊢
      unfold State.holds
      rw [tryHead_envelopes]
      exact tryHead_full_ready W _ t i hF hem hm hfull
  -- an optimistic read of `U` and then a HEAD attempt
  have inbound (U : State sp.n) (ht : U.tallies = A.tallies) (hr : U.restartTime = A.restartTime)
      (hh : ∀ x ∈ A.heads, x ∈ U.heads) (he : ∀ x ∈ A.envelopes, x ∈ U.envelopes)
      (hb : ∀ x ∈ (eraseState A).blocks, x ∈ U.blocks) :
      let R := tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t i
      NewWith (StepTally A (eraseFrame Φ) t call R.1 R.2) A R.1 := by
    refine ((NewWith.of_eq ht).trans ((optimistic_new U _ t).mono fun q h => .of_opt <| h.mono
      fun x hx => (headStep_tryHead _ (eraseFrame Φ) t i).1.1 x (by rwa [optimistic_heads]))).trans
      (attempt _ ((optimistic_restartTime ..).trans hr) (by rwa [optimistic_heads])
        (by rwa [optimistic_envelopes]) (by rwa [optimistic_blocks]))
  cases call with
  | tick =>
    let R := tick sp (eraseState A) (eraseFrame Φ) t i
    change NewWith (StepTally A (eraseFrame Φ) t .tick R.1 R.2) A R.1
    dsimp only [R]
    unfold tick
    dsimp only
    split
    · exact .of_eq rfl
    rename_i hj
    split
    · exact attempt (eraseState A) rfl (fun _ => id) (fun _ => id) fun _ => id
    split
    · rename_i ht
      have hU {P es} : NewWith (StepTally A (eraseFrame Φ) t .tick P es) A
          (if sp.slot t = 0 then eraseState A else
            regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) := by
        split
        · exact .of_eq rfl
        · rename_i h0
          exact .one (regular_tallies_eq ..) ⟨rfl, rfl, nofun, nofun,
            fun _ => ⟨rfl, regTally_of A _ t (not_not.mp hj) ht h0⟩, nofun⟩
      have hK : let U := if sp.slot t = 0 then eraseState A else
            regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)
          U.heads = A.heads ∧ U.envelopes = A.envelopes ∧ U.blocks = (eraseState A).blocks ∧
            U.restartTime = A.restartTime := by
        unfold regular record
        dsimp only
        split_ifs <;> (try split) <;> (try split_ifs) <;> exact ⟨rfl, rfl, rfl, rfl⟩
      generalize (if sp.slot t = 0 then eraseState A else
        regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU hK ⊢
      obtain ⟨hh, he, hb, hr⟩ := hK
      split
      · refine hU.trans (.one rfl ⟨rfl, rfl, nofun, nofun, nofun, fun _ => ⟨U, ⟨rfl, rfl, ?_⟩, hr,
          fun x hx => hh ▸ hx, fun x => id, fun x hx => he ▸ hx, fun x hx => hb ▸ hx⟩⟩)
        unfold joined
        rw [hr]
        exact not_not.mp hj
      · exact hU
    · exact .of_eq rfl
  | proposal =>
    let R := proposal sp (eraseState A) (eraseFrame Φ) t
    change NewWith (StepTally A (eraseFrame Φ) t .proposal R.1 []) A R.1
    dsimp only [R]
    unfold proposal
    dsimp only
    split
    · exact .of_eq rfl
    · exact .one rfl ⟨rfl, rfl, nofun, nofun, nofun, nofun⟩
  | toFG => exact .of_eq rfl
  | message m =>
    refine inbound _ (receive_tallies ..) (receive_restartTime ..)
      (headStep_receive (eraseState A) t m).1 (fun x hx => ?_)
      fun x => Eq.mpr (congrArg (x ∈ ·) (receive_blocks ..))
    cases m <;> dsimp only [receive] <;> (try split) <;>
      first | exact hx | exact List.mem_cons_of_mem _ hx
  | block B =>
    refine inbound _ ?_ ?_ ?_ ?_ ?_ <;> split <;> first
      | rfl
      | exact fun _ => id
      | exact fun _ => List.mem_cons_of_mem _
  | restart => exact absurd rfl hc

/-- A non-restart AC call keeps the restart time. -/
private theorem step_restartTime (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ((epbsAC sp).step i A Φ t call).1.restartTime = A.restartTime := by
  cases call with
  | tick =>
    change (tick sp (eraseState A) (eraseFrame Φ) t i).1.restartTime = _
    unfold tick
    dsimp only
    split
    · rfl
    split
    · exact tryHead_restartTime ..
    split
    · unfold regular record
      dsimp only
      split_ifs <;> (try split) <;> (try split_ifs) <;> rfl
    · rfl
  | proposal =>
    change (proposal sp (eraseState A) (eraseFrame Φ) t).1.restartTime = _
    unfold proposal
    dsimp only
    split <;> rfl
  | toFG => rfl
  | message m =>
    exact (tryHead_restartTime ..).trans
      ((optimistic_restartTime ..).trans (receive_restartTime ..))
  | block B =>
    refine (tryHead_restartTime ..).trans ((optimistic_restartTime ..).trans ?_)
    split <;> rfl
  | restart => exact absurd rfl hc

/-- A regular tally added by an AC call reads the pre-call pool and records the call's frame. -/
theorem regular_step_with_frame (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ∃ qs, ((epbsAC sp).step i A Φ t call).1.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.kind = .regular → call = .tick ∧ q.time = t ∧ RegTally (sp := sp) A q ∧
        q.frame = eraseFrame Φ := by
  obtain ⟨qs, hq, h⟩ := step_tallies A Φ t i call hc
  exact ⟨qs, hq, fun q hm hk => let ⟨h1, h2⟩ := (h q hm).reg hk
    ⟨h1, (h q hm).time, h2, (h q hm).frame⟩⟩

/-- **The regular tallies of an AC call** are its tick's at `ts(s+1) + 2Δ`, read from the
pre-call pool (`RegTally`). -/
theorem regular_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ∃ qs, ((epbsAC sp).step i A Φ t call).1.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.kind = .regular → call = .tick ∧ q.time = t ∧ RegTally (sp := sp) A q := by
  obtain ⟨qs, hq, h⟩ := regular_step_with_frame A Φ t i call hc
  exact ⟨qs, hq, fun q hm hk => let ⟨h1, h2, h3, _⟩ := h q hm hk; ⟨h1, h2, h3⟩⟩

theorem eraseState_blocks {A : State sp.n} (hE : ∀ x ∈ A.blocks, eraseBlock x.1 = x.1) :
    (eraseState A).blocks = A.blocks := by
  change A.blocks.map (Prod.map eraseBlock id) = A.blocks
  conv_rhs => rw [← List.map_id A.blocks]
  exact List.map_congr_left fun x hx => Prod.ext (hE x hx) rfl

set_option linter.unusedVariables false in
/-- A non-restart AC call keeps the observations. -/
theorem obs_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ∀ x ∈ A.observations, x ∈ ((epbsAC sp).step i A Φ t call).1.observations :=
  fun _ hx => (step_payload_mono i A Φ t call).2 hx

/-- **A non-restart AC call keeps the observations and, on erased blocks, the blocks**; a new
block entry is erased and stamped at the call. -/
theorem ob_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) (hE : ∀ x ∈ A.blocks, eraseBlock x.1 = x.1) :
    (∀ x ∈ A.observations, x ∈ ((epbsAC sp).step i A Φ t call).1.observations) ∧
      (∀ x ∈ A.blocks, x ∈ ((epbsAC sp).step i A Φ t call).1.blocks) ∧
      ∀ x ∈ ((epbsAC sp).step i A Φ t call).1.blocks, eraseBlock x.1 = x.1 ∧
        (x ∈ A.blocks ∨ x.2 = t) := by
  refine ⟨obs_step A Φ t i call hc, ?_⟩
  have hEB := eraseState_blocks hE
  have same {l} (h : l = (eraseState A).blocks) : (∀ x ∈ A.blocks, x ∈ l) ∧
      ∀ x ∈ l, eraseBlock x.1 = x.1 ∧ (x ∈ A.blocks ∨ x.2 = t) := by
    rw [h, hEB]
    exact ⟨fun _ => id, fun x hx => ⟨hE x hx, .inl hx⟩⟩
  by_cases hB : ∃ B, call = .block B
  · obtain ⟨(B : Beacon sp.n), rfl⟩ := hB
    by_cases h : ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = B.root
    · refine same ((tryHead_blocks ..).trans ((optimistic_blocks ..).trans ?_))
      rw [ite_eq_left (by rwa [eraseBlock_root])]
    · rw [step_block_blocks sp i A Φ t B h, hEB]
      refine ⟨fun _ => List.mem_cons_of_mem _, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [⟨rfl, .inr rfl⟩, ⟨hE x hx, .inl hx⟩]
  · exact same (step_blocks sp i A Φ t call fun B h => hB ⟨B, h⟩)

/-- **New tallies of an AC call carry its emissions.** A non-restart call keeps the restart
time, and every new tally with an emitted HEAD has it among the call's emissions, at a time
where the pre-call state is joined. -/
theorem tallies_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ((epbsAC sp).step i A Φ t call).1.restartTime = A.restartTime ∧
      ∃ qs, ((epbsAC sp).step i A Φ t call).1.tallies = qs ++ A.tallies ∧
        ∀ q ∈ qs, ∀ h, q.emittedHead = some h →
          (∃ em ∈ ((epbsAC sp).step i A Φ t call).2, em.msg = .head h) ∧
            joined sp A q.time ∧ FullReady q h ((epbsAC sp).step i A Φ t call).1 ∧
              q.frame = eraseFrame Φ := by
  obtain ⟨qs, hq, h⟩ := step_tallies A Φ t i call hc
  exact ⟨step_restartTime A Φ t i call hc, qs, hq, fun q hm v hv =>
    let ⟨h1, h2, h3⟩ := (h q hm).cast v hv; ⟨h1, h2, h3, (h q hm).frame⟩⟩

/-- **The voter tallies of an AC call** are read by a walk on a state `W` with the pre-call
pool, envelopes, erased blocks and restart time, whose pool the call keeps; at the call's time,
on its erased frame. -/
theorem voter_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ∃ qs, ((epbsAC sp).step i A Φ t call).1.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.kind = .voter → q.frame = eraseFrame Φ ∧ q.time = t ∧
        ∃ W : State sp.n, VoterTally (sp := sp) W q ∧ W.restartTime = A.restartTime ∧
          (∀ x ∈ A.heads, x ∈ W.heads) ∧
          (∀ x ∈ W.heads, x ∈ ((epbsAC sp).step i A Φ t call).1.heads) ∧
          (∀ x ∈ A.envelopes, x ∈ W.envelopes) ∧ (∀ x ∈ (eraseState A).blocks, x ∈ W.blocks) := by
  obtain ⟨qs, hq, h⟩ := step_tallies A Φ t i call hc
  exact ⟨qs, hq, fun q hm hk => ⟨(h q hm).frame, (h q hm).time, (h q hm).voter hk⟩⟩

end AC

namespace Family

open AC Model Wire

variable {ep : EpbsParams} {p : Public}

/-- The node's clock is in `[0, t]`, and every stamp of its pool is at most `t`. -/
def PoolBound (t : Time) (L : Local ep p) : Prop :=
  0 ≤ L.time ∧ L.time ≤ t ∧ ∀ x ∈ L.node.ac.heads, x.2 ≤ t

theorem poolBound_iff {t : Time} {L : Local ep p} :
    PoolBound t L ↔ 0 ≤ L.time ∧ L.time ≤ t ∧ ∀ x ∈ L.node.ac.heads, x.2 ≤ t := Iff.rfl

/-- Every pooled ballot has a stamp from time `0` on, and a slot at most its stamp's. -/
def SlotOk (L : Local ep p) : Prop :=
  ∀ x ∈ L.node.ac.heads, 0 ≤ x.2 ∧ x.1.slot ≤ (params L).slot x.2

theorem slotOk_iff {L : Local ep p} :
    SlotOk L ↔ ∀ x ∈ L.node.ac.heads, 0 ≤ x.2 ∧ x.1.slot ≤ (params L).slot x.2 := Iff.rfl

/-- A logged AC call that receives or emits the ballot `a`. -/
def HeadEntry {sp : Goldilocks.AC.ACParams} (a : HeadVote sp.n) (e : LogEntry sp) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message (.head a) ∨ ∃ em ∈ ℓ.emits, em.msg = .head a)

theorem headEntry_iff {sp : Goldilocks.AC.ACParams} {a : HeadVote sp.n} {e : LogEntry sp} :
    HeadEntry a e ↔
      ∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message (.head a) ∨ ∃ em ∈ ℓ.emits, em.msg = .head a) :=
  Iff.rfl

/-- A logged AC call that receives or emits the envelope `P`. -/
def EnvEntry {sp : Goldilocks.AC.ACParams} (P : Envelope sp.n) (e : LogEntry sp) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message (.envelope P) ∨ ∃ em ∈ ℓ.emits, em.msg = .envelope P)

theorem envEntry_iff {sp : Goldilocks.AC.ACParams} {P : Envelope sp.n} {e : LogEntry sp} :
    EnvEntry P e ↔
      ∃ ℓ, e.cut = .ac ℓ ∧
        (ℓ.call = .message (.envelope P) ∨ ∃ em ∈ ℓ.emits, em.msg = .envelope P) :=
  Iff.rfl

/-- A logged entry that is no AC message call and emits nothing. -/
def Silent {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) : Prop :=
  ∀ ℓ, e.cut = .ac ℓ → (∀ m, ℓ.call ≠ .message m) ∧ ℓ.emits = []

theorem silent_iff {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} :
    Silent e ↔ ∀ ℓ, e.cut = .ac ℓ → (∀ m, ℓ.call ≠ .message m) ∧ ℓ.emits = [] := Iff.rfl

theorem Silent.head {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} (h : Silent e) (a) :
    ¬ HeadEntry a e := by
  rintro ⟨ℓ, hℓ, hcall | ⟨em, hem, -⟩⟩
  · exact (h ℓ hℓ).1 _ hcall
  · rw [(h ℓ hℓ).2] at hem; cases hem

theorem Silent.env {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} (h : Silent e) (P) :
    ¬ EnvEntry P e := by
  rintro ⟨ℓ, hℓ, hcall | ⟨em, hem, -⟩⟩
  · exact (h ℓ hℓ).1 _ hcall
  · rw [(h ℓ hℓ).2] at hem; cases hem

theorem silent_ac {sp : Goldilocks.AC.ACParams} {e : LogEntry sp}
    {ℓ : Goldilocks.ACLabel (epbsAC sp)} (he : e.cut = .ac ℓ)
    (hc : ∀ m, ℓ.call ≠ .message m) (hm : ℓ.emits = []) : Silent e :=
  fun ℓ' hℓ' => by rw [he] at hℓ'; cases hℓ'; exact ⟨hc, hm⟩

/-- A logged AC call that emits the HEAD `a`, or admits it: a non-restart call after which the
pool holds `a`, which it did not before (`SendOrAdmitAt`'s entry). -/
def AdmitEntry {sp : Goldilocks.AC.ACParams} (a : HeadVote sp.n) (e : LogEntry sp) :
    Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = .head a) ∨ (ℓ.call ≠ .restart ∧
    ¬ (∃ u, (a, u) ∈ e.acPre.heads) ∧ ∃ u, (a, u) ∈ e.acPost.heads))

theorem admitEntry_iff {sp : Goldilocks.AC.ACParams} {a : HeadVote sp.n} {e : LogEntry sp} :
    AdmitEntry a e ↔ ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = .head a) ∨ (ℓ.call ≠ .restart ∧
    ¬ (∃ u, (a, u) ∈ e.acPre.heads) ∧ ∃ u, (a, u) ∈ e.acPost.heads)) := Iff.rfl

/-- A logged AC call, other than a restart, that admits the envelope `P`: not held before it,
held after it (`SendOrAdmitAt`'s entry). -/
def EnvAdmit {sp : Goldilocks.AC.ACParams} (P : Envelope sp.n) (e : LogEntry sp) :
    Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call ≠ .restart ∧ ¬ e.acPre.holds P ∧ e.acPost.holds P

theorem envAdmit_iff {sp : Goldilocks.AC.ACParams} {P : Envelope sp.n} {e : LogEntry sp} :
    EnvAdmit P e ↔
      ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call ≠ .restart ∧ ¬ e.acPre.holds P ∧ e.acPost.holds P := Iff.rfl

/-- The tally `q` reads the erased frame of a store whose blocks `U` holds, whose finalized
block descends, in `U`'s store, from `L`'s, whose block map extends `L`'s, and which is
reachable when `L`'s store is. -/
def FrameAbove (L U : Local ep p) (q : Tally (params L).n) : Prop :=
  ∃ st : Goldilocks.Store (params L).toParams (epbsAC (params L)).Payload,
    q.frame = eraseFrame st.toFrame ∧ (∀ X ∈ st.tree, X ∈ U.node.fg.tree) ∧
      Goldilocks.Anc U.node.fg.tree L.node.fg.F st.F ∧
      (∀ ρ X, L.node.fg.blocks ρ = some X → st.blocks ρ = some X) ∧
      ∀ g, L.node.fg.Reachable g → st.Reachable g

theorem frameAbove_iff {L U : Local ep p} {q : Tally (params L).n} : FrameAbove L U q ↔
    ∃ st : Goldilocks.Store (params L).toParams (epbsAC (params L)).Payload,
      q.frame = eraseFrame st.toFrame ∧ (∀ X ∈ st.tree, X ∈ U.node.fg.tree) ∧
        Goldilocks.Anc U.node.fg.tree L.node.fg.F st.F ∧
        (∀ ρ X, L.node.fg.blocks ρ = some X → st.blocks ρ = some X) ∧
        ∀ g, L.node.fg.Reachable g → st.Reachable g := Iff.rfl

/-- A regular tally `q` read on `A`, from `L` to `U`: `A` keeps `L`'s envelopes and erased AC
block entries, and `q`'s frame is the erased frame of a store holding `L`'s tree whose finalized
block is below `U`'s. -/
def RegFrame (L U : Local ep p) (A : State (params L).n) (q : Tally (params L).n) : Prop :=
  (∀ x ∈ L.node.ac.envelopes, x ∈ A.envelopes) ∧
  ((∀ x ∈ L.node.ac.blocks, eraseBlock x.1 = x.1) → ∀ x ∈ L.node.ac.blocks, x ∈ A.blocks) ∧
  ∃ st : Goldilocks.Store (params L).toParams (epbsAC (params L)).Payload,
    q.frame = eraseFrame st.toFrame ∧ (∀ X ∈ L.node.fg.tree, X ∈ st.tree) ∧
      Goldilocks.Anc U.node.fg.tree st.F U.node.fg.F

theorem regFrame_iff {L U : Local ep p} {A : State (params L).n} {q : Tally (params L).n} :
    RegFrame L U A q ↔ (∀ x ∈ L.node.ac.envelopes, x ∈ A.envelopes) ∧
      ((∀ x ∈ L.node.ac.blocks, eraseBlock x.1 = x.1) → ∀ x ∈ L.node.ac.blocks, x ∈ A.blocks) ∧
      ∃ st : Goldilocks.Store (params L).toParams (epbsAC (params L)).Payload,
        q.frame = eraseFrame st.toFrame ∧ (∀ X ∈ L.node.fg.tree, X ∈ st.tree) ∧
          Goldilocks.Anc U.node.fg.tree st.F U.node.fg.F := Iff.rfl

/-- What a fragment from `L` to `U` with log `log` says of a tally `q` that it adds: an AC call is
logged. If `q` carries an emitted HEAD, a logged call on whose erased frame `q` reads emits it, at a
time where `L` is joined, and a FULL target is ready. An optimistic `q` reads `U`'s pool; a regular
or voter one reads a state `W` whose pool lies between `L`'s and `U`'s, with `L`'s restart time,
envelopes and erased block entries. `q`'s frame is the erased frame of a store between `L`'s and
`U`'s. -/
structure NewTally (t : Time) (L : Local ep p) (U : Goldilocks.NodeState (epbsAC (params L)))
    (log : List (LogEntry (params L))) (q : Tally (params L).n) : Prop where
  logged : log ≠ []
  cast : ∀ h, q.emittedHead = some h → (∃ e ∈ log, ∃ ℓ, e.cut = .ac ℓ ∧
    (∃ em ∈ ℓ.emits, em.msg = .head h) ∧ q.frame = eraseFrame ℓ.frame) ∧
      AC.joined (params L) L.node.ac q.time ∧ AC.FullReady q h U.ac
  opt : q.kind = .optimistic → AC.OptTally (sp := params L) U.ac q
  time : PoolBound t L → q.time ≤ t
  read : ∃ W : State (params L).n, (q.kind = .regular → AC.RegTally (sp := params L) W q) ∧
    (q.kind = .voter → AC.VoterTally (sp := params L) W q) ∧
    (∀ x ∈ L.node.ac.heads, x ∈ W.heads) ∧ (∀ x ∈ W.heads, x ∈ U.ac.heads) ∧
    W.restartTime = L.node.ac.restartTime ∧ (∀ x ∈ L.node.ac.envelopes, x ∈ W.envelopes) ∧
    ((∀ x ∈ L.node.ac.blocks, eraseBlock x.1 = x.1) → ∀ x ∈ L.node.ac.blocks, x ∈ W.blocks)
  store : ∃ st : Goldilocks.Store (params L).toParams (epbsAC (params L)).Payload,
    q.frame = eraseFrame st.toFrame ∧
      (∀ ρ X, L.node.fg.blocks ρ = some X → st.blocks ρ = some X) ∧
      (∀ X ∈ st.tree, X ∈ U.fg.tree) ∧ Goldilocks.Anc U.fg.tree L.node.fg.F st.F ∧
      Goldilocks.Anc U.fg.tree st.F U.fg.F ∧ ∀ g, L.node.fg.Reachable g → st.Reachable g

/-- The store and AC block log from `L` to `U`: the store's block map grows; each new block is
accepted by a logged entry, its parent is stored, and when the block binds it FULL its payload is
ready, in the entry's pre-state and in `U`; each logged acceptance is stored; and erased AC block
entries are kept, new ones erased, with stamps at most `t`. -/
structure StoreLog (t : Time) (L : Local ep p) (U : Goldilocks.NodeState (epbsAC (params L)))
    (log : List (LogEntry (params L))) : Prop where
  grow : ∀ ρ X, L.node.fg.blocks ρ = some X → U.fg.blocks ρ = some X
  accept : ∀ D ∈ U.fg.tree, D ∉ L.node.fg.tree → ∃ e ∈ log, e.cut = .fg (.block D true) ∧
    ∃ ρ C, D.parent = some ρ ∧ U.fg.blocks ρ = some C ∧
      (D.acPayload.parentPayload = some C.acPayload.bid.digest →
        ReadyPayload C e.acPre.holds e.acPre.sampled id ∧
          ReadyPayload C U.ac.holds U.ac.sampled id)
  stored : ∀ D, (∃ e ∈ log, e.cut = .fg (.block D true)) → D ∈ U.fg.tree
  blocks : (∀ x ∈ L.node.ac.blocks, eraseBlock x.1 = x.1) →
    (∀ x ∈ L.node.ac.blocks, x ∈ U.ac.blocks) ∧
    (∀ x ∈ U.ac.blocks, eraseBlock x.1 = x.1) ∧
    (PoolBound t L → (∀ x ∈ L.node.ac.blocks, x.2 ≤ t) → ∀ x ∈ U.ac.blocks, x.2 ≤ t)

/-- **Readiness at acceptance, per entry**: every block new in the fragment is accepted by a
logged entry, and a FULL-binding parent's payload is ready in that entry's own pre-state. -/
def AcceptLog (L U : Local ep p) (log : List (LogEntry (params L))) : Prop :=
  ∀ D ∈ U.node.fg.tree, D ∉ L.node.fg.tree → ∃ e ∈ log, e.cut = .fg (.block D true) ∧
    ∃ ρ C, D.parent = some ρ ∧ U.node.fg.blocks ρ = some C ∧
      (D.acPayload.parentPayload = some C.acPayload.bid.digest →
        ReadyPayload C e.acPre.holds e.acPre.sampled id)

theorem acceptLog_iff {L U : Local ep p} {log : List (LogEntry (params L))} :
    AcceptLog L U log ↔ ∀ D ∈ U.node.fg.tree, D ∉ L.node.fg.tree →
      ∃ e ∈ log, e.cut = .fg (.block D true) ∧ ∃ ρ C, D.parent = some ρ ∧
        U.node.fg.blocks ρ = some C ∧ (D.acPayload.parentPayload = some C.acPayload.bid.digest →
          ReadyPayload C e.acPre.holds e.acPre.sampled id) := Iff.rfl

theorem StoreLog.of_eq {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
    (hf : U.node.fg.blocks = L.node.fg.blocks)
    (hb : (∀ x ∈ L.node.ac.blocks, eraseBlock x.1 = x.1) → U.node.ac.blocks = L.node.ac.blocks)
    (hlog : ∀ e ∈ log, ∀ D, e.cut ≠ .fg (.block D true)) : StoreLog t L U.node log where
  grow ρ X h := hf ▸ h
  accept D hD hn := absurd ((congrFun hf D.root).symm.trans hD) hn
  stored := fun D ⟨e, he, hc⟩ => absurd hc (hlog e he D)
  blocks hE := by
    rw [hb hE]
    exact ⟨fun _ => id, hE, fun _ => id⟩

/-- `x` is a signed proposal object whose beacon is `D`: the object an acceptance of `D`
ingests. -/
def AcceptSource (e : EpbsParams) (D : Beacon p.n) (x : Object p.n) : Prop :=
  ∃ i k s digest, x.msg = .item i ∧ x.auth = .signed k (.proposer s) ∧
    i.beacon e.genesisRoot digest k = D

/-- A logged fragment from `L` to `U`: the pool grows with stamps and slots in bound and stays
distinct, and every logged receipt or emission of a ballot leaves it pooled or capped; likewise for
the envelopes; new tallies are `NewTally`, and the stores are as in `StoreLog`. -/
structure HeadFrame (t : Time) (L U : Local ep p) (log : List (LogEntry (params L))) :
    Prop where
  grow : ∀ x ∈ L.node.ac.heads, x ∈ U.node.ac.heads
  bound : PoolBound t L → PoolBound t U
  slot : PoolBound t L → SlotOk L → SlotOk U
  nodup : HeadsNodup L.node.ac → HeadsNodup U.node.ac
  hit : PoolBound t L → HeadsNodup L.node.ac → ∀ a : HeadVote p.n, (params L).slot t ≤ a.slot + 1 →
    ∀ e ∈ log, HeadEntry a e → HeadIn a t U.node.ac
  logged : HeadsNodup L.node.ac → ∀ x ∈ U.node.ac.heads, x ∉ L.node.ac.heads →
    ∃ e ∈ log, AdmitEntry x.1 e
  egrow : ∀ x ∈ L.node.ac.envelopes, x ∈ U.node.ac.envelopes
  ehit : ∀ P : Envelope p.n, ∀ e ∈ log, EnvEntry P e →
    (∃ u, (P, u) ∈ U.node.ac.envelopes) ∨ P.root = ep.genesisRoot
  eadm : ∀ P, U.node.ac.holds P → ¬ L.node.ac.holds P → ∃ e ∈ log, EnvAdmit P e
  ogrow : ∀ x ∈ L.node.ac.observations, x ∈ U.node.ac.observations
  rst : U.node.ac.restartTime = L.node.ac.restartTime
  nores : ∀ e ∈ log, ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart
  tallies : ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies ∧ ∀ q ∈ qs, NewTally t L U.node log q
  store : StoreLog t L U.node log
  sgrow : ∀ z ∈ L.seen, z ∈ U.seen
  asrc : ∀ D, (∃ e ∈ log, e.cut = .fg (.block D true)) → ∃ x ∈ U.seen, AcceptSource ep D x
  fmono : Goldilocks.Anc U.node.fg.tree L.node.fg.F U.node.fg.F
  reach : ∀ g, L.node.fg.Reachable g → U.node.fg.Reachable g

private theorem HeadFrame.treeSub {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : HeadFrame t L U log) : ∀ X ∈ L.node.fg.tree, X ∈ U.node.fg.tree :=
  fun X hX => h.store.grow X.root X hX

/-- A tally of a later fragment. -/
private theorem NewTally.after {t : Time} {L U W : Local ep p} {pre : List (LogEntry (params L))}
    {post : List (LogEntry (params U))} {q : Tally (params L).n} (h : HeadFrame t L U pre)
    (k : NewTally t U W.node post q) : NewTally t L W.node (pre ++ post) q where
  logged := by simp [k.logged]
  cast v hv := by
    obtain ⟨⟨e, he, hE⟩, hj, hr⟩ := k.cast v hv
    refine ⟨⟨e, List.mem_append_right _ he, hE⟩, ?_, hr⟩
    unfold AC.joined at hj ⊢
    rwa [← h.rst]
  opt := k.opt
  time := k.time ∘ h.bound
  read := by
    obtain ⟨A, h1, h2, h3, h4, h5, h6, h7⟩ := k.read
    exact ⟨A, h1, h2, fun x hx => h3 x (h.grow x hx), h4, h5.trans h.rst,
      fun x hx => h6 x (h.egrow x hx),
      fun hE x hx => h7 (h.store.blocks hE).2.1 x ((h.store.blocks hE).1 x hx)⟩
  store := by
    obtain ⟨st, h1, h2, h3, h4, h5, h6⟩ := k.store
    exact ⟨st, h1, fun ρ X hX => h2 ρ X (h.store.grow ρ X hX), h3,
      (h.fmono.mono fun X hX => h3 X (h2 X.root X hX)).trans h4, h5,
      fun g hg => h6 g (h.reach g hg)⟩

/-- A tally of an earlier fragment. -/
private theorem NewTally.before {t : Time} {L U W : Local ep p} {pre : List (LogEntry (params L))}
    {post : List (LogEntry (params U))} {q : Tally (params L).n} (h : NewTally t L U.node pre q)
    (k : HeadFrame t U W post) : NewTally t L W.node (pre ++ post) q where
  logged := by simp [h.logged]
  cast v hv :=
    let ⟨⟨e, he, hE⟩, hj, hr⟩ := h.cast v hv
    ⟨⟨e, List.mem_append_left _ he, hE⟩, hj, hr.mono k.egrow⟩
  opt hk :=
    let ⟨h1, h2, h3⟩ := h.opt hk
    ⟨h1, h2, fun a ha => let ⟨u, hu, hs⟩ := h3 a ha; ⟨u, k.grow _ hu, hs⟩⟩
  time := h.time
  read :=
    let ⟨A, h1, h2, h3, h4, h5⟩ := h.read
    ⟨A, h1, h2, h3, fun x hx => k.grow x (h4 x hx), h5⟩
  store :=
    let ⟨st, h1, h2, h3, h4, h5, h6⟩ := h.store
    ⟨st, h1, h2, fun X hX => k.treeSub X (h3 X hX), h4.mono k.treeSub,
      (h5.mono k.treeSub).trans k.fmono, h6⟩

private theorem HeadFrame.append {t : Time} {L U W : Local ep p}
    {pre : List (LogEntry (params L))} {post : List (LogEntry (params U))}
    (h : HeadFrame t L U pre) (k : HeadFrame t U W post) : HeadFrame t L W (pre ++ post) := by
  have left {P : LogEntry (params L) → Prop} : (∃ e ∈ pre, P e) → ∃ e ∈ pre ++ post, P e :=
    fun ⟨e, he, h⟩ => ⟨e, List.mem_append_left _ he, h⟩
  have right {P : LogEntry (params L) → Prop} : (∃ e ∈ post, P e) → ∃ e ∈ pre ++ post, P e :=
    fun ⟨e, he, h⟩ => ⟨e, List.mem_append_right _ he, h⟩
  exact {
    grow := fun x hx => k.grow x (h.grow x hx)
    bound := k.bound ∘ h.bound
    slot := fun hb hs => k.slot (h.bound hb) (h.slot hb hs)
    nodup := k.nodup ∘ h.nodup
    hit := fun hb hn a ha => List.forall_mem_append.mpr
      ⟨fun e he hE => (h.hit hb hn a ha e he hE).mono k.grow,
        k.hit (h.bound hb) (h.nodup hn) a ha⟩
    logged := fun hn x hx hxL => by
      by_cases hxU : x ∈ U.node.ac.heads
      · exact left (h.logged hn x hxU hxL)
      · exact right (k.logged (h.nodup hn) x hx hxU)
    egrow := fun x hx => k.egrow x (h.egrow x hx)
    ehit := fun P => List.forall_mem_append.mpr
      ⟨fun e he hE => (h.ehit P e he hE).imp_left fun ⟨u, hu⟩ => ⟨u, k.egrow _ hu⟩, k.ehit P⟩
    eadm := fun P hP hn => by
      by_cases hU : U.node.ac.holds P
      · exact left (h.eadm P hU hn)
      · exact right (k.eadm P hP hU)
    ogrow := fun x hx => k.ogrow x (h.ogrow x hx)
    rst := k.rst.trans h.rst
    nores := List.forall_mem_append.mpr ⟨h.nores, k.nores⟩
    tallies := by
      obtain ⟨xs, hx, hxs⟩ := h.tallies
      obtain ⟨ys, hy, hys⟩ := k.tallies
      exact ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], List.forall_mem_append.mpr
        ⟨fun q hq => (hys q hq).after h, fun q hq => (hxs q hq).before k⟩⟩
    store := {
      grow := fun ρ X hX => k.store.grow ρ X (h.store.grow ρ X hX)
      accept := fun D hD hn => by
        by_cases hU : D ∈ U.node.fg.tree
        · obtain ⟨e, he, hc, ρ, C, hp, hC, hr⟩ := h.store.accept D hU hn
          exact ⟨e, List.mem_append_left _ he, hc, ρ, C, hp, k.store.grow ρ C hC,
            fun hf => (hr hf).imp_right (readyPayload_mono · k.egrow k.ogrow)⟩
        · exact right (k.store.accept D hD hU)
      stored := fun D ⟨e, he, hc⟩ => (List.mem_append.mp he).elim
        (fun he => k.treeSub D (h.store.stored D ⟨e, he, hc⟩))
        fun he => k.store.stored D ⟨e, he, hc⟩
      blocks := fun hE => by
        obtain ⟨g1, e1, s1⟩ := h.store.blocks hE
        obtain ⟨g2, e2, s2⟩ := k.store.blocks e1
        exact ⟨fun x hx => g2 x (g1 x hx), e2, fun hb hs => s2 (h.bound hb) (s1 hb hs)⟩ }
    sgrow := fun z hz => k.sgrow z (h.sgrow z hz)
    asrc := fun D ⟨e, he, hc⟩ => (List.mem_append.mp he).elim
      (fun he => let ⟨x, hx, hs⟩ := h.asrc D ⟨e, he, hc⟩; ⟨x, k.sgrow x hx, hs⟩)
      fun he => k.asrc D ⟨e, he, hc⟩
    fmono := (h.fmono.mono k.treeSub).trans k.fmono
    reach := fun g hg => k.reach g (h.reach g hg) }

/-- A fragment without an AC call, which may change the store. -/
private theorem HeadFrame.fg {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
    (hac : ∃ d r x, U.node.ac =
      { L.node.ac with declarations := d, proposalReceipts := r, input := x })
    (ht : U.time = L.time) (hlog : ∀ e ∈ log, ∀ ℓ, e.cut ≠ .ac ℓ) (store : StoreLog t L U.node log)
    (sgrow : ∀ z ∈ L.seen, z ∈ U.seen)
    (asrc : ∀ D, (∃ e ∈ log, e.cut = .fg (.block D true)) → ∃ x ∈ U.seen, AcceptSource ep D x)
    (fmono : Goldilocks.Anc U.node.fg.tree L.node.fg.F U.node.fg.F)
    (reach : ∀ g, L.node.fg.Reachable g → U.node.fg.Reachable g) : HeadFrame t L U log := by
  obtain ⟨d, r, x, hac⟩ := hac
  have hh : U.node.ac.heads = L.node.ac.heads := by rw [hac]
  have he : U.node.ac.envelopes = L.node.ac.envelopes := by rw [hac]
  exact {
    grow := fun x hx => hh ▸ hx
    bound := fun hb => ⟨ht ▸ hb.1, ht ▸ hb.2.1, fun x hx => hb.2.2 x (hh ▸ hx)⟩
    slot := fun _ hs x hx => hs x (hh ▸ hx)
    nodup := fun hn => by unfold HeadsNodup; rwa [hh]
    hit := fun _ _ _ _ e he ⟨ℓ, hℓ, _⟩ => (hlog e he ℓ hℓ).elim
    logged := fun _ x hx hn => absurd (hh ▸ hx) hn
    egrow := fun x hx => he ▸ hx
    ehit := fun _ e he ⟨ℓ, hℓ, _⟩ => (hlog e he ℓ hℓ).elim
    eadm := fun P ⟨u, hu⟩ hn => absurd ⟨u, he ▸ hu⟩ hn
    ogrow := fun x hx => by rwa [hac]
    rst := by rw [hac]
    nores := fun e he ℓ hℓ => (hlog e he ℓ hℓ).elim
    tallies := ⟨[], by rw [hac]; rfl, List.forall_mem_nil _⟩
    store, sgrow, asrc, fmono, reach }

/-- A fragment that keeps the store's blocks and, up to three fields that no call reads here, the
AC state. -/
private theorem HeadFrame.quiet {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
    (hac : ∃ d r x, U.node.ac =
      { L.node.ac with declarations := d, proposalReceipts := r, input := x })
    (hlog : ∀ e ∈ log, ∃ f, e.cut = .fg f ∧ ∀ D, f ≠ .block D true)
    (hs : ∀ z ∈ L.seen, z ∈ U.seen := by exact fun _ => id) (ht : U.time = L.time := by rfl)
    (hb : U.node.fg.blocks = L.node.fg.blocks := by rfl) (hF : U.node.fg.F = L.node.fg.F := by rfl)
    (reach : ∀ g, L.node.fg.Reachable g → U.node.fg.Reachable g := by exact fun _ => id) :
    HeadFrame t L U log := by
  have hc : ∀ e ∈ log, ∀ D, e.cut ≠ .fg (.block D true) := fun e he D h => by
    obtain ⟨f, hf, hn⟩ := hlog e he
    exact hn D (Goldilocks.Cut.fg.inj (hf.symm.trans h))
  refine .fg hac ht (fun e he ℓ h => ?_) (.of_eq hb (fun _ => ?_) hc) hs
    (fun D ⟨e, he, h⟩ => absurd h (hc e he D)) (hF ▸ .refl) reach
  · obtain ⟨f, hf, -⟩ := hlog e he
    cases hf.symm.trans h
  · obtain ⟨d, r, x, hac⟩ := hac
    rw [hac]

/-- An AC call other than a restart, at a time `τ` in `[0, t]`. -/
private theorem HeadFrame.acCall {t τ : Time} {L U : Local ep p} (g : Origin p.n)
    (c : (epbsAC (params L)).Call) (hc : c ≠ .restart) (hτ : PoolBound t L → 0 ≤ τ ∧ τ ≤ t)
    (hwin : ∀ a, c = .message (.head a) → a.slot ≤ (params L).slot τ)
    (hU : U.node = (Goldilocks.Node.acCall L.key L.node τ c).1 := by rfl)
    (ht : U.time = L.time := by rfl) (hs : U.seen = L.seen := by rfl) :
    HeadFrame t L U [CallLog.acEntry g L.key L.node τ c] := by
  let Φ := Goldilocks.Node.frame L.node
  obtain ⟨hS, hE⟩ := headStep_step (sp := params L) L.node.ac Φ τ L.key c hc
  have hN := step_new_heads (sp := params L) L.node.ac Φ τ L.key c hc
  have hV := envelopes_step (sp := params L) L.node.ac Φ τ L.key c hc
  have hO := obs_step (sp := params L) L.node.ac Φ τ L.key c hc
  have hB := ob_step (sp := params L) L.node.ac Φ τ L.key c hc
  have hR := step_restartTime (sp := params L) L.node.ac Φ τ L.key c hc
  have hm := step_message_heads (sp := params L) L.node.ac Φ τ L.key
  obtain ⟨qs, hq, hqs⟩ := step_tallies (sp := params L) L.node.ac Φ τ L.key c hc
  have e : U.node.ac = ((epbsAC (params L)).step L.key L.node.ac Φ τ c).1 := congrArg (·.ac) hU
  have hfg : U.node.fg = L.node.fg := congrArg (·.fg) hU
  rw [← e] at hS hE hN hV hO hB hR hq hqs
  obtain ⟨hg, hst, hnd⟩ := headStep_iff.mp hS
  have one {P : LogEntry (params L) → Prop} (h : P (CallLog.acEntry g L.key L.node τ c)) :
      ∃ e ∈ [CallLog.acEntry g L.key L.node τ c], P e := ⟨_, List.mem_singleton_self _, h⟩
  have noFG {D} : ¬ ∃ e ∈ [CallLog.acEntry g L.key L.node τ c], e.cut = .fg (.block D true) := by
    rintro ⟨e, he, h⟩
    rw [List.mem_singleton.mp he] at h
    cases h
  refine {
    grow := hg
    bound := fun hb => ⟨ht ▸ hb.1, ht ▸ hb.2.1, fun x hx => (hst x hx).elim (hb.2.2 x)
      fun h => h.1 ▸ (hτ hb).2⟩
    slot := fun hb hL x hx => (hst x hx).elim (hL x)
      fun h => ⟨h.1 ▸ (hτ hb).1, by rw [h.1]; exact h.2⟩
    nodup := hnd
    hit := fun hb hn a ha => List.forall_mem_singleton.mpr fun ⟨ℓ, hℓ, hcall⟩ => by
      cases hℓ
      have ha := (ProtocolBlocks.slot_mono (params L) (hτ hb).1 (hτ hb).2).trans ha
      rcases hcall with hcall | ⟨em, hem, hm'⟩
      · change c = _ at hcall
        subst hcall
        rw [e]
        exact (headIn_receive (sp := params L) (A := eraseState L.node.ac) hb.2.2 (hτ hb).2 hn
          (hwin a rfl) ha).mono (hm (.head a))
      · obtain ⟨hsa, W, -, hW, heq⟩ := hE em hem a hm'
        have hW := headStep_iff.mp hW
        exact (headIn_receive (sp := params L) (A := W) (fun x hx => (hW.2.1 x hx).elim (hb.2.2 x)
          fun h => h.1 ▸ (hτ hb).2) (hτ hb).2 (hW.2.2 hn) hsa.le (hsa ▸ ha)).mono
          fun x hx => heq ▸ hx
    logged := fun hn x hx hxL => one ⟨_, rfl, (hN x hx hxL).symm.imp id fun hcall =>
      ⟨hc, fun ⟨u, hu⟩ => ?_, x.2, by rw [e] at hx; exact hx⟩⟩
    egrow := hV.1
    ehit := fun P => List.forall_mem_singleton.mpr fun ⟨ℓ, hℓ, hcall⟩ => by
      cases hℓ
      rcases hcall with hcall | ⟨em, hem, hm⟩
      exacts [hV.2.1 P hcall, absurd hm (hV.2.2 em hem P)]
    eadm := fun P hP hn => one ⟨_, rfl, hc, hn, by rw [e] at hP; exact hP⟩
    ogrow := hO
    rst := hR
    nores := List.forall_mem_singleton.mpr fun ℓ hℓ => by cases hℓ; exact hc
    tallies := ⟨qs, hq, fun q hm => ?_⟩
    store := {
      grow := by rw [hfg]; exact fun _ _ => id
      accept := fun D hD hn => absurd (hfg ▸ hD) hn
      stored := fun D h => (noFG h).elim
      blocks := fun hL => ⟨(hB hL).2.1, fun x hx => ((hB hL).2.2 x hx).1, fun hb hs x hx =>
        ((hB hL).2.2 x hx).2.elim (hs x) fun h => h ▸ (hτ hb).2⟩ }
    sgrow := by rw [hs]; exact fun _ => id
    asrc := fun D h => (noFG h).elim
    fmono := hfg ▸ .refl
    reach := by rw [hfg]; exact fun _ => id }
  · -- `x.1` held before with another stamp would be pooled twice after the call
    have := List.inj_on_of_nodup_map (headsNodup_iff.mp (hnd hn)) (hg _ hu) hx rfl
    exact hxL (this ▸ hu)
  · obtain ⟨hf, hqt, hcast, hopt, hreg, hvoter⟩ := hqs q hm
    refine ⟨by simp, fun v hv => (hcast v hv).imp_left fun h => one ⟨_, rfl, h, hf⟩, hopt,
      fun hb => hqt ▸ (hτ hb).2, ?_, L.node.fg, hf, fun _ _ => id, fun X hX => hfg ▸ hX,
      .refl, hfg ▸ .refl, fun _ => id⟩
    by_cases hk : q.kind = .voter
    · obtain ⟨W, hV, hr, h1, h2, h3, h4⟩ := hvoter hk
      exact ⟨W, by simp [hk], fun _ => hV, h1, h2, hr, h3,
        fun hL x hx => h4 x (by rwa [AC.eraseState_blocks hL])⟩
    · exact ⟨L.node.ac, fun h => (hreg h).2, fun h => absurd h hk, fun _ => id, hg, rfl,
        fun _ => id, fun _ _ => id⟩

/-- `fg_on_block` moves the finalized block only to a descendant of the old one. -/
private theorem onBlock_F_anc {P : Goldilocks.Params} {ACP : Type}
    {st st' : Goldilocks.Store P ACP} {B : Goldilocks.NodeBlock P ACP}
    (h : st.onBlock B = some st') : Goldilocks.Anc st'.tree st.F st'.F := by
  obtain ⟨_, σ', -, -, -, -, -, rfl⟩ := Goldilocks.Store.onBlock_eq_some h
  obtain ⟨atts, he⟩ :=
    Goldilocks.Store.addAtts_eq (Goldilocks.Store.updateFinality _ σ') B.fgPayload
  obtain ⟨hb, -, -, -, -, hF⟩ := Goldilocks.Store.updateFinality_spec _ σ'
  rw [he]
  change Goldilocks.Anc (Goldilocks.Store.updateFinality _ σ').tree _
    (Goldilocks.Store.updateFinality _ σ').F
  rw [Goldilocks.Store.tree_congr hb]
  rcases hF with h | ⟨-, h, -⟩
  · rw [h]
    exact .refl
  · exact h

/-- The acceptance of a block whose parent's payload is ready when it binds it FULL. -/
private theorem HeadFrame.accept {t : Time} {L : Local ep p} (g : Origin p.n) (d) {B : Beacon p.n}
    {fg} (h : L.node.fg.onBlock B = some fg)
    (hready : ∀ ρ X, B.parent = some ρ → L.node.fg.blocks ρ = some X →
      B.acPayload.parentPayload = some X.acPayload.bid.digest →
      ReadyPayload X L.node.ac.holds L.node.ac.sampled id)
    (hsrc : ∃ x ∈ L.seen, AcceptSource ep B x) :
    HeadFrame t L {L with node := {(declared L d).node with fg := fg}}
      [⟨g, .fg (.block B true), (declared L d).node.ac, (declared L d).node.ac⟩] := by
  obtain ⟨pr, σ', hnone, hpr, hpar, -, hbl, -, -⟩ := Goldilocks.Store.onBlock_fields h
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hpr
  have grow : ∀ ρ Y, L.node.fg.blocks ρ = some Y → fg.blocks ρ = some Y := fun ρ Y hY => by
    rwa [hbl, Function.update_of_ne fun h => by rw [h, hnone] at hY; cases hY]
  have only {D} (hD : ∃ e ∈ [(⟨g, .fg (.block B true), (declared L d).node.ac,
      (declared L d).node.ac⟩ : LogEntry (params L))], e.cut = .fg (.block D true)) : D = B := by
    obtain ⟨e, he, h⟩ := hD
    rw [List.mem_singleton.mp he] at h
    cases h
    rfl
  refine .fg ⟨d, _, _, rfl⟩ rfl (List.forall_mem_singleton.mpr fun _ h => nomatch h)
    ⟨grow, fun D hD hn => ?_, fun D hD => ?_, fun hE => ⟨fun _ => id, hE, fun _ => id⟩⟩
    (fun _ => id) (fun D hD => only hD ▸ hsrc) (onBlock_F_anc h)
    fun _ hg => hg.tail (.inl ⟨B, h⟩)
  · change fg.blocks D.root = some D at hD
    rw [hbl] at hD
    by_cases hDB : D.root = B.root
    · rw [hDB, Function.update_self] at hD
      cases hD
      exact ⟨_, List.mem_singleton_self _, rfl, pr, X, hpar, grow pr X hX,
        fun hf => ⟨hready pr X hpar hX hf, hready pr X hpar hX hf⟩⟩
    · rw [Function.update_of_ne hDB] at hD
      exact absurd hD hn
  · rw [only hD]
    change fg.blocks B.root = some B
    rw [hbl, Function.update_self]
    rfl

/-- **The frame up to `t` is an invariant of a node's steps**, for the duties at times in
`[0, t]`. -/
private theorem headFrame_inv (t : Time) (L₀ : Local ep p) :
    LogDutyInv L₀ (fun d => ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) AnyObj
      (HeadFrame t L₀) where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := {h with}
  start u hu h := {h with bound := fun hb => ⟨(hu u (.inl rfl)).1, (hu u (.inl rfl)).2,
    (h.bound hb).2.2⟩}
  step {L _ _ _} s h := by
    refine h.append ?_
    cases s with
    | take => exact .quiet ⟨_, _, _, rfl⟩ (List.forall_mem_nil _) fun _ => List.mem_cons_of_mem _
    | message o m hm g =>
      refine .acCall g (.message m) nofun (fun hb => ⟨hb.1, hb.2.1⟩) fun a ha => ?_
      cases ha
      obtain ⟨o, -, -, hm, -, -, hf, -⟩ := hm.object
      exact Nat.le_of_not_lt fun hlt => hf (.inl ⟨a, hm, hlt⟩)
    | attestation o a =>
      exact .quiet ⟨_, _, _, rfl⟩ (List.forall_mem_singleton.mpr ⟨_, rfl, nofun⟩)
        (hb := (Goldilocks.Store.onAttestation_fields L.node.fg a).1)
        (hF := by obtain ⟨_, h⟩ := L.node.fg.onAttestation_eq a; exact congrArg (·.F) h)
        (reach := fun _ hg => hg.tail (.inr ⟨_, rfl⟩))
    | block o ds B d ho _ hB hr hs g =>
      rcases CallLog.onBlock_cases (S := declared L d) hs with ⟨_, h⟩ | ⟨fg, hfg, h⟩ <;> rw [h]
      · exact .quiet ⟨_, _, _, rfl⟩ (List.forall_mem_singleton.mpr ⟨_, rfl, nofun⟩)
      · obtain ⟨i, k, s, dg, hi, ha, -, rfl, -, -, -, ⟨P, env, hP, -, hE, hcar, hb⟩, -⟩ := hB
        refine (HeadFrame.accept (L := L) g d hfg (fun ρ X hρ hX hf => ?_) ⟨o, ho, i, k, s, dg, hi,
          ha, rfl⟩).append (.acCall g (.block _) nofun (fun hb => ⟨hb.1, hb.2.1⟩) nofun)
        by_contra hn
        obtain rfl : parentRoot ep.genesisRoot i.parent = ρ := Option.some.inj hρ
        obtain rfl : P = X := Option.some.inj (hP.symm.trans hX)
        exact hr ⟨i, k, s, env, hi, ha, hE, hcar, by rw [hX]; exact ⟨hb, hf, hn⟩⟩
    | _ => exact .quiet ⟨_, _, _, rfl⟩ (List.forall_mem_nil _)
  own {L _ _ _ _} s hd h := by
    refine h.append ?_
    cases s with
    | tick u => exact .acCall (.duty (.tick u)) .tick nofun (fun _ => hd u (.inr rfl)) nofun
    | proposal s =>
      exact .acCall (.duty (.propose s)) .proposal nofun (fun hb => ⟨hb.1, hb.2.1⟩) nofun
    | toFG => exact .acCall (.duty .attest) .toFG nofun (fun hb => ⟨hb.1, hb.2.1⟩) nofun
    | record => exact .quiet ⟨_, _, _, rfl⟩ (List.forall_mem_singleton.mpr ⟨_, rfl, nofun⟩)
    | offer => exact .quiet ⟨_, _, _, rfl⟩ (List.forall_mem_nil _)

section Engine

variable {W : Type} [Fintype W] {E : Env W} (ρ : Model.Run (epbsFamily ep) E)

private theorem headFrame_eventInd (t : Time) (y : W) (nd : CallLog.EngineNode ep E) :
    CallLog.EventInd ρ y (fun d => ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) nd
      fun U _ ℓ _ => HeadFrame t nd.st U.st ℓ :=
  (headFrame_inv t nd.st).eventInd ((CallLog.digestsOk_iff _ _).mpr fun _ _ _ => trivial)

private theorem HeadFrame.refl {t : Time} (L : Local ep p) : HeadFrame t L L [] :=
  .quiet ⟨_, _, _, rfl⟩ (List.forall_mem_nil _)

private theorem dutyStep_tick_frame {t : Time} (ht : 0 ≤ t) (y : W)
    (nd : CallLog.EngineNode ep E) : HeadFrame t nd.st (ρ.dutyStep y nd (.tick t)).1.st
      (CallLog.dutyStepLog ρ y nd (.tick t)).2 := by
  rw [← CallLog.dutyStepLog_state]
  exact (headFrame_eventInd ρ t y nd).duty (d := .tick t)
    (fun u hu => by rcases hu with h | h <;> cases h; exact ⟨ht, le_rfl⟩) (R := []) (ℓ := [])
    (.refl _)

/-- **A tick duty keeps the HEAD pool.** -/
theorem dutyStep_tick_heads {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E) :
    ∀ x ∈ nd.st.node.ac.heads, x ∈ (ρ.dutyStep y nd (.tick t)).1.st.node.ac.heads :=
  (dutyStep_tick_frame ρ ht y nd).grow

/-- **A tick duty keeps erased AC block entries and envelope receipts.** -/
theorem dutyStep_tick_receipts {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E)
    (hE : ∀ x ∈ nd.st.node.ac.blocks, eraseBlock x.1 = x.1) :
    (∀ x ∈ nd.st.node.ac.blocks, x ∈ (ρ.dutyStep y nd (.tick t)).1.st.node.ac.blocks) ∧
      ∀ x ∈ nd.st.node.ac.envelopes, x ∈ (ρ.dutyStep y nd (.tick t)).1.st.node.ac.envelopes :=
  let h := dutyStep_tick_frame ρ ht y nd
  ⟨(h.store.blocks hE).1, h.egrow⟩

/-- **After its first duty, an awake tick keeps the HEAD pool**: the remaining duties and the
gossip release only add to the pool of the node after the tick's own AC call (the pool the
proposal reads, `proposalRead`). -/
theorem tick_rest_heads {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E)
    (hw : E.awake y t = true) :
    let start : CallLog.EngineNode ep E :=
      ⟨(protoOf (epbsFamily ep) E).clock nd.st t (mempool ρ.inbox y t), nd.seen⟩
    ∀ x ∈ (ρ.dutyStep y start (.tick t)).1.st.node.ac.heads,
      x ∈ (ρ.tick nd y t).1.st.node.ac.heads := by
  intro start x hx
  obtain ⟨rest, hds⟩ : ∃ rest, (protoOf (epbsFamily ep) E).duties t = .tick t :: rest :=
    ⟨_, rfl⟩
  let mid := (ρ.dutyStep y start (.tick t)).1
  have hI := headFrame_eventInd ρ t y mid
  have hrun : HeadFrame t mid.st (CallLog.runDutiesLog ρ y mid rest).1.1.st
      (CallLog.runDutiesLog ρ y mid rest).2 := hI.duties rest (fun d hd u hu => by
    rw [duty_time (.inl (hds ▸ List.mem_cons_of_mem _ hd)) hu]; exact ⟨ht, le_rfl⟩)
    ((mid, []), []) (.refl _)
  have h := (hI.releaseAll none (gossipCandidates _ (CallLog.runDutiesLog ρ y mid rest).1.1.st t)
    _ [] _ hrun).grow x hx
  rw [CallLog.releaseAllLog_state] at h
  erw [CallLog.runDutiesLog_state] at h
  rw (config := {transparency := .default}) [ρ.tick_of_awake _ y t hw, hds, ρ.runDuties_cons]
  exact h

theorem HeadFrame.tick {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E) :
    HeadFrame t nd.st (CallLog.tickLog ρ nd y t).1.1.st (CallLog.tickLog ρ nd y t).2 := by
  have h₀ : HeadFrame t nd.st
      ((protoOf (epbsFamily ep) E).clock nd.st t (mempool ρ.inbox y t)) [] :=
    {HeadFrame.quiet (L := nd.st) (U := {(protoOf (epbsFamily ep) E).clock nd.st t
      (mempool ρ.inbox y t) with time := nd.st.time}) ⟨_, _, _, rfl⟩ (List.forall_mem_nil _) with
      bound := fun hb => ⟨ht, le_rfl, hb.2.2⟩}
  by_cases hw : E.awake y t = true
  · exact (headFrame_eventInd ρ t y nd).tick hw
      (fun d hd u hu => by rw [duty_time (.inl hd) hu]; exact ⟨ht, le_rfl⟩) h₀
  · rw [CallLog.tickLog_of_asleep hw]
    exact h₀

theorem HeadFrame.deliver {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E)
    (o : (protoOf (epbsFamily ep) E).Object) :
    HeadFrame t nd.st (CallLog.deliverLog ρ nd y o t).1.1.st (CallLog.deliverLog ρ nd y o t).2 :=
  (headFrame_eventInd ρ t y nd).deliver (fun d hd u hu => by
    rw [duty_time (.inr hd) hu]; exact ⟨ht, le_rfl⟩) (.quiet ⟨_, _, _, rfl⟩ (List.forall_mem_nil _))

end Engine

end Family

end Consensus.EpbsGoldilocks

end
