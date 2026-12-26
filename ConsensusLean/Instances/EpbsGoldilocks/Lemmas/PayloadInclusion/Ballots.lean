module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.EventInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RoleRun
import ConsensusLean.Lemmas.Model.Accepted
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # An honest node sends one payload vote per slot

A payload vote leaves an honest node only at its clock duty `2Δ` into the slot
(`votesAt_of_release`), and that duty emits at most one (`VotesAt.unique`). Every payload vote in a
pool that an honest member signed is such a vote (`votesAt_of_pool`). -/

namespace Consensus.EpbsGoldilocks
open Family Wire CallLog Model

section AC
open Goldilocks.AC (ACParams)
variable {sp : ACParams}

private theorem tryHead_no_ptc (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∀ em ∈ (AC.tryHead sp A Φ t k).2, ∀ w, em.msg ≠ .ptc w := by
  classical
  intro em hem w hw
  unfold AC.tryHead at hem
  dsimp only at hem
  split at hem
  · cases hem
  rcases AC.walk sp A Φ t false with ⟨U, H, d⟩
  split at hem
  · cases hem
  split at hem
  · cases hem
  obtain rfl := List.mem_singleton.mp hem
  cases hw

/-- **Only the clock call emits a payload vote**: one, for its own seat and slot, `2Δ` into the
slot. -/
private theorem step_ptc (k : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) : ∀ em ∈ ((epbsAC sp).step k A Φ t c).2, ∀ w, em.msg = .ptc w →
      c = .tick ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ ∧ w.slot = sp.slot t ∧ w.signer = k ∧
        A.mayPtc w.slot = true ∧ ∀ em' ∈ ((epbsAC sp).step k A Φ t c).2, em' = em := by
  classical
  intro em hem w hw
  cases c with
  | tick =>
    refine ⟨rfl, ?_⟩
    change em ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t k).2 at hem
    change _ ∧ _ ∧ _ ∧ A.mayPtc _ = true ∧
      ∀ em' ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t k).2, em' = em
    generalize hl : (AC.tick sp (eraseState A) (eraseFrame Φ) t k).2 = l at hem ⊢
    unfold AC.tick at hl
    dsimp only at hl
    split at hl
    · subst hl; cases hem
    split at hl
    · subst hl; exact absurd hw (tryHead_no_ptc _ _ _ _ em hem w)
    split at hl
    swap
    · subst hl; cases hem
    rename_i ht
    refine ⟨ht, ?_⟩
    have hU : (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).mayPtc = A.mayPtc := by
      split
      · rfl
      · unfold AC.regular AC.record; dsimp only
        split
        · rfl
        · split_ifs <;> rfl
    generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU hl
    split at hl
    swap
    · subst hl; cases hem
    rename_i hc
    subst hl
    obtain rfl := List.mem_singleton.mp hem
    cases hw
    exact ⟨rfl, rfl, hU ▸ hc.1, fun em' h => List.mem_singleton.1 h⟩
  | proposal => cases hem
  | toFG => cases hem
  | message m => exact absurd hw (tryHead_no_ptc _ _ _ _ em hem w)
  | block B => exact absurd hw (tryHead_no_ptc _ _ _ _ em hem w)
  | restart => cases hem

end AC

variable {ep : EpbsParams} {p : Public}

/-- No payload vote is queued. -/
private def NoVote (L : Local ep p) : Prop := ∀ c ∈ L.outbox, ∀ b, c.1 ≠ .data (.ac (.ptc b))

private theorem noVote_publish {L : Local ep p} (h : NoVote L) (o : Option (Object p.n))
    {r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))}
    (hr : ∀ l, .ac l ∈ r.2 → ∀ em ∈ l.emits, ∀ b, em.msg ≠ .ptc b) :
    NoVote (publish L o r) := by
  intro c hc b hb
  rcases List.mem_append.1 hc with hc | hc
  · exact h c hc b hb
  obtain ⟨q, hq, hc⟩ := List.mem_flatMap.1 hc
  cases q with
  | fg _ => cases hc
  | ac l =>
    obtain ⟨em, hem, rfl⟩ := List.mem_map.1 hc
    exact hr l hq em hem b (Body.ac.inj (Msg.data.inj hb))

private theorem noVote_inv : LocalInv (ep := ep) (p := p) AnyObj NoVote where
  pending _ _ _ := trivial
  step {L _ _} s h := by
    cases s with
    | message o m =>
      refine noVote_publish h o fun l hl em hem b hb => ?_
      obtain rfl := Goldilocks.Cut.ac.inj (List.mem_singleton.1 hl)
      exact absurd (step_ptc _ _ _ _ _ em hem b hb).1 nofun
    | block o ds B d =>
      refine noVote_publish (L := declared L d) h _ fun l hl em hem b hb => ?_
      unfold Goldilocks.Node.onBlock at hl
      split at hl
      · cases hl
      split at hl
      · cases List.mem_singleton.1 hl
      rcases List.mem_cons.1 hl with hl | hl
      · cases hl
      obtain rfl := Goldilocks.Cut.ac.inj (List.mem_singleton.1 hl)
      exact absurd (step_ptc _ _ _ _ _ em hem b hb).1 nofun
    | envelope e =>
      intro c hc b hb
      rcases List.mem_append.1 hc with hc | hc
      · exact h c hc b hb
      · rw [List.mem_singleton.1 hc] at hb; cases hb
    | _ => exact h

private theorem drain_noVote {U : Local ep p} (h : NoVote U) :
    ∀ c ∈ U.outbox ++ U.forwards.map forwardCandidate, ∀ b, c.1 ≠ .data (.ac (.ptc b)) := by
  intro c hc b hb
  rcases List.mem_append.1 hc with hc | hc
  · exact h c hc b hb
  · obtain ⟨⟨t, m, cs⟩, -, rfl⟩ := List.mem_map.1 hc
    cases m <;> cases hb

/-- A duty other than the clock duty sends no payload vote. -/
private theorem act_noVote {L : Local ep p} (h : NoVote L) {d : Duty} (hd : ∀ t, d ≠ .tick t) :
    NoVote (act L d).1 ∧ ∀ c ∈ (act L d).2, ∀ b, c.1 ≠ .data (.ac (.ptc b)) := by
  classical
  have nil : ∀ U : Local ep p, NoVote {U with outbox := [], forwards := []} :=
    fun _ _ h => absurd h List.not_mem_nil
  have one : ∀ (x : Candidate p.n), (∀ b, x.1 ≠ .data (.ac (.ptc b))) → ∀ c ∈ [x], ∀ b,
      c.1 ≠ .data (.ac (.ptc b)) := fun x hx c hc => List.mem_singleton.1 hc ▸ hx
  cases d with
  | tick t => exact absurd rfl (hd t)
  | retry => exact ⟨nil _, drain_noVote (noVote_inv.retry _ h)⟩
  | release => exact ⟨nil _, drain_noVote (noVote_inv.release h)⟩
  | receive t => exact ⟨nil _, drain_noVote (noVote_inv.receive
      (L := {L with time := t, inbox := []}) h fun _ _ _ _ => trivial)⟩
  | propose s =>
    simp only [act]
    split
    · exact ⟨h, fun _ h => absurd h List.not_mem_nil⟩
    · exact ⟨h, one _ fun b hb => by cases hb⟩
  | offer s =>
    simp only [act]
    split
    · exact ⟨h, one _ fun b hb => by cases hb⟩
    · exact ⟨h, fun _ h => absurd h List.not_mem_nil⟩
  | attest =>
    simp only [act]
    split
    · exact ⟨h, fun _ h => absurd h List.not_mem_nil⟩
    split
    · exact ⟨h, fun _ h => absurd h List.not_mem_nil⟩
    split
    · exact ⟨h, fun _ h => absurd h List.not_mem_nil⟩
    · exact ⟨h, one _ fun b hb => by cases hb⟩

section Engine

variable {V : Type} [Fintype V] {E : Env V} {ρ : Run (epbsFamily ep) E} {y : V}

/-- Signing candidates that satisfy `X` where they are payload votes. -/
private theorem signed_votes {X : PtcVote (pubOf E).n → Prop} {d : Duty}
    {cs : List (Candidate (pubOf E).n)}
    (h : ∀ c ∈ cs, ∀ b, c.1 = .data (.ac (.ptc b)) → X b) :
    ∀ o ∈ ρ.signedCandidate y d (cs.map Wire.withRole), ∀ b,
      Obj.msg o = .data (.ac (.ptc b)) → X b := by
  intro o ho b hb
  obtain ⟨r, m, cs', hmem, -, -, rfl⟩ := ρ.mem_signedCandidate.1 ho
  obtain ⟨⟨m', cs''⟩, hc, hw⟩ := List.mem_map.1 hmem
  change m = _ at hb
  subst hb
  cases hw
  exact h _ hc b rfl

private theorem vote_ind (X : PtcVote (pubOf E).n → Prop) (nd₀ : EngineNode ep E) :
    EventInd ρ y (fun d => ∀ t, d ≠ .tick t) nd₀ fun nd R _ cs => NoVote nd.st ∧
      ∀ o ∈ R ++ cs, ∀ b, Obj.msg o = .data (.ac (.ptc b)) → X b where
  record nd R ℓ c cs d h := by
    dsimp only
    erw [recordOwnLog_state]
    exact ⟨noVote_inv.recordAny h.1, by
      rw [List.append_assoc, List.singleton_append]; exact h.2⟩
  skip nd R ℓ c cs _ h := ⟨h.1, fun o ho => h.2 o ((List.mem_append.1 ho).elim
    (List.mem_append_left _) fun ho => List.mem_append_right _ (List.mem_cons_of_mem _ ho))⟩
  act nd R ℓ d hd h := by
    dsimp only
    erw [actLog_state]
    obtain ⟨h1, h2⟩ := act_noVote h.1 hd
    refine ⟨h1, fun o ho b hb => ?_⟩
    rcases List.mem_append.1 ho with ho | ho
    · exact h.2 o (List.mem_append_left _ ho) b hb
    · exact signed_votes (fun c hc b hb => absurd hb (h2 c hc b)) o ho b hb
  gossip nd R ℓ t h := by
    refine ⟨h.1, fun o ho b hb => ?_⟩
    rcases List.mem_append.1 ho with ho | ho
    · exact h.2 o (List.mem_append_left _ ho) b hb
    obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.1 ho
    have hmc : mc ∈ (if nd.st.relay.isEmpty = true then [] else
        [((.data .forwarded, nd.st.relay) : Candidate (pubOf E).n)]) := hmc
    by_cases he : nd.st.relay.isEmpty = true
    · rw [ite_eq_left he] at hmc; cases hmc
    · rw [ite_eq_right he] at hmc
      cases List.mem_singleton.1 hmc
      cases hb

variable [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- `w` is the payload vote of the clock duty of node `v` at event `j`. -/
def VotesAt (r : (epbsSystem ep V).Run) (v : V) (j : Nat) (w : PtcVote (Fintype.card V)) : Prop :=
  ∃ t, r.2.events[j]? = some (.tick v t) ∧
    let L := (protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j v).st t (mempool r.2.inbox v t)
    ∃ em ∈ ((epbsAC (params L)).step L.key L.node.ac (Goldilocks.Node.frame L.node) t .tick).2,
      em.msg = .ptc w

/-- **A payload vote that a node sends is the one of its clock duty.** -/
theorem votesAt_of_release (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat} {t : Time}
    (hs : r.2.SendsAt v j t) {o : Object (pubOf r.1).n} (ho : o ∈ r.2.releasesAt j)
    {w : PtcVote (pubOf r.1).n} (hm : o.msg = .data (.ac (.ptc w))) : VotesAt r v j w := by
  have hout := outbox_nil_atCut r hv v j
  have start : NoVote (Reads.atCut r v j) := fun c hc => by rw [hout] at hc; cases hc
  rcases hs with he | ⟨p, he⟩
  swap
  · exfalso
    have h := (vote_ind (ρ := r.2) (y := v) (fun _ => False) (r.2.stateBefore j v)).deliver
      (o := p) (t := t) (fun d hd t' ht => by
        subst ht
        change Duty.tick t' ∈ [Duty.receive t, .release] at hd
        simp at hd) ⟨start, fun _ h => by cases h⟩
    simp only [Run.releasesAt, he] at ho
    rw [← deliverLog_state] at ho
    exact h.2 o (List.mem_append_left _ ho) w hm
  refine ⟨t, he, ?_⟩
  let X : PtcVote (pubOf r.1).n → Prop := fun w =>
    let L := (protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j v).st t (mempool r.2.inbox v t)
    ∃ em ∈ ((epbsAC (params L)).step L.key L.node.ac (Goldilocks.Node.frame L.node) t .tick).2,
      em.msg = .ptc w
  suffices h : ∀ o ∈ (tickLog r.2 (r.2.stateBefore j v) v t).1.2, ∀ b,
      Obj.msg o = .data (.ac (.ptc b)) → X b by
    simp only [Run.releasesAt, he] at ho
    rw [← tickLog_state] at ho
    exact h o ho w hm
  have ind := vote_ind (ρ := r.2) (y := v) X (r.2.stateBefore j v)
  obtain ⟨ds, hds, hdt⟩ : ∃ ds, (protoOf (epbsFamily ep) r.1).duties t = Duty.tick t :: ds ∧
      ∀ d ∈ ds, ∀ t', d ≠ .tick t' := by
    refine ⟨(if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then
        [Duty.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
      (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then
        [Duty.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++
      [.receive t, .release, .attest, .retry], rfl, ?_⟩
    rintro d hd t' rfl
    simp only [List.mem_append] at hd
    rcases hd with (hd | hd) | hd
    · split at hd <;> simp at hd
    · split at hd <;> simp at hd
    · simp at hd
  let S : EngineNode ep r.1 := ⟨(protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j v).st t
    (mempool r.2.inbox v t), (r.2.stateBefore j v).seen⟩
  have hw : r.1.awake v t = true := hv.tick_awake v t (List.mem_of_getElem? he)
  -- the clock duty
  have first : NoVote (dutyStepLog r.2 v S (.tick t)).1.1.st ∧
      ∀ o ∈ ([] ++ (dutyStepLog r.2 v S (.tick t)).1.2) ++ [], ∀ b,
        Obj.msg o = .data (.ac (.ptc b)) → X b := by
    unfold dutyStepLog
    dsimp only
    split
    swap
    · exact ⟨start, fun _ h => by cases h⟩
    refine ind.releaseAll (some (.tick t)) _ ⟨(actLog S.st (.tick t)).1.1, S.seen⟩ [] []
      ⟨fun _ h => (by cases h), ?_⟩
    rw [List.nil_append]
    refine signed_votes fun c hc b hb => ?_
    have hS : S.st.outbox = [] := hout
    replace hc : c ∈ (publish S.st none
        ((Goldilocks.Node.acCall S.st.key S.st.node t .tick).1,
          [(Goldilocks.Node.acCall S.st.key S.st.node t .tick).2])).outbox ++
        (publish S.st none ((Goldilocks.Node.acCall S.st.key S.st.node t .tick).1,
          [(Goldilocks.Node.acCall S.st.key S.st.node t .tick).2])).forwards.map
            forwardCandidate := hc
    rcases List.mem_append.1 hc with hc | hc
    swap
    · obtain ⟨⟨t, m, cs⟩, -, rfl⟩ := List.mem_map.1 hc
      cases m <;> cases hb
    rcases List.mem_append.1 hc with hc | hc
    · rw [hS] at hc; cases hc
    obtain ⟨q, hq, hc⟩ := List.mem_flatMap.1 hc
    obtain rfl := List.mem_singleton.1 hq
    obtain ⟨em, hem, rfl⟩ := List.mem_map.1 hc
    exact ⟨em, hem, Body.ac.inj (Msg.data.inj hb)⟩
  have rest := ind.duties ds hdt (((dutyStepLog r.2 v S (.tick t)).1.1,
    [] ++ (dutyStepLog r.2 v S (.tick t)).1.2), [] ++ (dutyStepLog r.2 v S (.tick t)).2) first
  have done := ind.releaseAll none _ _ _ [] (ind.gossip _ _ [] t rest)
  intro o ho b hb
  refine done.2 o (List.mem_append_left _ ?_) b hb
  unfold tickLog at ho
  dsimp only at ho
  rw [ite_eq_left hw, hds] at ho
  exact ho

end Engine

/-- Every message call is for a message of a seen object. -/
private theorem backed_inv (L₀ : Local ep p) (D : Duty → Prop) :
    LogDutyInv L₀ D AnyObj fun L ℓ => ∀ e ∈ ℓ, ∀ c, e.cut = .ac c → ∀ m, c.call = .message m →
      Wire.backed L.seen m where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h
  start _ _ h := h
  step {L U ℓ ℓ'} s h := by
    have sub : L.seen ⊆ U.seen := by
      cases s with
      | take o => exact fun _ hx => List.mem_cons_of_mem _ hx
      | _ => exact fun _ hx => hx
    intro e he c hc m hm
    rcases List.mem_append.1 he with he | he
    · obtain ⟨o, ho, h⟩ := h e he c hc m hm
      exact ⟨o, sub ho, h⟩
    refine (?_ : ∃ o ∈ L.seen, _).imp fun o h => ⟨sub h.1, h.2⟩
    cases s with
    | message o m' h' =>
      obtain ⟨x, _, hx, h1, h2, -⟩ := h'.object
      rcases List.mem_singleton.1 he with rfl
      cases hc
      cases hm
      exact ⟨x, h'.seen x hx, h1, h2⟩
    | block o ds B d =>
      exfalso
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
      unfold Goldilocks.Node.onBlock at hq
      split at hq
      · cases hq
      split at hq
      · cases List.mem_singleton.1 hq; cases hc
      rcases List.mem_cons.1 hq with hq | hq
      · cases hq; cases hc
      cases List.mem_singleton.1 hq
      cases hc
      cases hm
    | attestation => rcases List.mem_singleton.1 he with rfl; cases hc
    | _ => cases he
  own {L U d ℓ ℓ'} s _ h := by
    have sub : L.seen = U.seen := by cases s <;> rfl
    intro e he c hc m hm
    rcases List.mem_append.1 he with he | he
    · exact sub ▸ h e he c hc m hm
    exfalso
    cases s with
    | offer => cases he
    | tick | proposal | toFG => rcases List.mem_singleton.1 he with rfl; cases hc; cases hm
    | _ => rcases List.mem_singleton.1 he with rfl; cases hc

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A logged message call is for a message of an object that the node has seen.** -/
theorem logged_backed (hv : (epbsSystem ep V).Valid r) (y : V) (k : Nat) :
    ∀ e ∈ eventLog r y k, ∀ c, e.cut = .ac c → ∀ m, c.call = .message m →
      Wire.backed (Reads.atCut r y (k + 1)).seen m :=
  (backed_inv (Reads.atCut r y k) _).next_cut_valid hv
    ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)
    (Q := fun L ℓ => ∀ e ∈ ℓ, ∀ c, e.cut = .ac c → ∀ m, c.call = .message m →
      Wire.backed L.seen m)
    (fun h => h) (List.forall_mem_nil _) (fun _ => List.forall_mem_nil _)
    (fun _ => List.forall_mem_nil _) (fun _ _ _ _ _ => trivial) fun e he c hc m hm => by
      rcases List.mem_singleton.1 he with rfl
      cases hc; cases hm

theorem VotesAt.time {v : V} {j : Nat} {w : PtcVote (Fintype.card V)} (h : VotesAt r v j w) :
    evtTime r j = 4 * r.1.ΔAC * w.slot + 2 * r.1.ΔAC ∧ w.signer = r.2.ownKey v := by
  obtain ⟨t, he, em, hem, hm⟩ := h
  obtain ⟨-, ht, hs, hk, -⟩ := step_ptc _ _ _ _ _ em hem w hm
  refine ⟨?_, hk.trans (FGProjection.RunCuts.key_stateBefore r.2
    (Fintype.card_pos_iff.mpr ⟨v⟩) j v)⟩
  rw [evtTime_of_getElem he, hs]
  exact ht

/-- A node votes on a payload only while it is awake. -/
theorem VotesAt.awake (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {w : PtcVote (Fintype.card V)} (h : VotesAt r v j w) : r.1.awake v (evtTime r j) = true := by
  obtain ⟨t, he, -⟩ := h
  rw [evtTime_of_getElem he]
  exact hv.tick_awake _ _ (List.mem_of_getElem? he)

/-- Only a member of the payload committee votes. -/
theorem VotesAt.selected {v : V} {j : Nat} {w : PtcVote (Fintype.card V)} (h : VotesAt r v j w) :
    r.2.ownKey v ∈ r.2.sel (.ptc w.slot) := by
  obtain ⟨t, he, em, hem, hm⟩ := h
  have hmay := (step_ptc _ _ _ _ _ em hem w hm).2.2.2.2.1
  have h' := congrFun (roles_atCut r v j).2 w.slot
  exact of_decide_eq_true (h'.symm.trans hmay)

/-- **A node votes on one payload per slot.** -/
theorem VotesAt.unique (hv : (epbsSystem ep V).Valid r) {v : V} {j j' : Nat}
    {w w' : PtcVote (Fintype.card V)} (h : VotesAt r v j w) (h' : VotesAt r v j' w')
    (hs : w.slot = w'.slot) : w = w' := by
  have ht := h.time.1
  have ht' := h'.time.1
  rw [← hs, ← ht] at ht'
  obtain ⟨t, he, em, hem, hm⟩ := h
  obtain ⟨t', he', em', hem', hm'⟩ := h'
  rw [evtTime_of_getElem he, evtTime_of_getElem he'] at ht'
  obtain rfl : t' = t := ht'
  obtain rfl : j = j' :=
    (hv.nodup.getElem?_inj (List.getElem?_eq_some_iff.mp he).1).mp (he.trans he'.symm)
  have := (step_ptc _ _ _ _ _ em hem w hm).2.2.2.2.2 em' hem'
  rw [this, hm] at hm'
  cases hm'
  rfl

/-- A payload vote that a node's call emits is the one of its clock duty. -/
theorem votesAt_of_emit (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {e : LogEntry (params (Reads.atCut r v j))} (he : e ∈ eventLog r v j)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r v j)))} (hc : e.cut = .ac ℓ)
    {w : PtcVote (Fintype.card V)} (hw : ∃ em ∈ ℓ.emits, em.msg = .ptc w) : VotesAt r v j w := by
  obtain ⟨em, hem, hm⟩ := hw
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
  obtain ⟨htick, -⟩ := step_ptc self e.acPre ℓ.frame (evtTime r j) ℓ.call em
    (by rw [hstep]; exact hem) w hm
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 he
  obtain ⟨rfl, t, hev⟩ := eventLog_tick_index hn hc htick
  refine ⟨t, hev, ?_⟩
  have h0 := eventLog_tick_first r v j t hev (hv.tick_awake _ _ (List.mem_of_getElem? hev))
    (localDuty_selected hv v)
  rw [List.head?_eq_getElem?, hn] at h0
  cases Option.some.inj h0
  cases hc
  exact ⟨em, hem, hm⟩

/-- **A payload vote that an honest member signed and a node was told or sent is the member's own
of its clock duty.** -/
theorem votesAt_of_call (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {a : PtcVote (Fintype.card V)} (hc : MsgCallAt r y j (.ptc a))
    (hh : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)) :
    ∃ i ≤ j, VotesAt r (r.2.key a.signer) i a := by
  obtain ⟨ℓ, ⟨hjl, e, he, hcut⟩, hcase⟩ := hc
  rcases hcase with hm | hem
  swap
  · have h := votesAt_of_emit hv he hcut hem
    have hk : r.2.key a.signer = y := by
      rw [h.time.2]; exact r.2.key.apply_symm_apply y
    exact ⟨j, le_rfl, hk ▸ h⟩
  obtain ⟨o, ho, hmo, hauth⟩ := logged_backed hv y j e he ℓ hcut _ hm
  replace hauth : o.auth = .signed a.signer (.ptc a.slot) := hauth
  obtain ⟨n, hn, t, hse, hor⟩ : ∃ n ≤ j, ∃ t, r.2.SendsAt (r.2.key a.signer) n t ∧
      o ∈ r.2.releasesAt n := by
    rcases (FGProjection.RunCuts.src_iff r.2).1 ((FGProjection.Calls.held_iff.mp
      (FGProjection.RunCuts.held_stateBefore r.2 (j + 1) y)).1 _ ho).self with
      ⟨n, hn, O, τ, hev, hpart⟩ | ⟨n, hn, τ, hsend, hrel⟩
    · have hτ : τ ≤ evtTime r j := by
        rw [← show evtTime r n = τ from evtTime_of_getElem hev]
        exact evtTime_mono hv (Nat.le_of_lt_succ hn) hjl
      obtain ⟨k, hk, t, h1, h2⟩ := FGProjection.RunCuts.signed_part_released r.2 hv
        (Or.inr hev) hpart hauth fun hf => hh (r.2.point.faultyAt_mono hτ hf)
      exact ⟨k, by omega, t, h1, h2⟩
    · have := FGProjection.RunCuts.releasesAt_signed r.2 hsend hrel hauth
      exact ⟨n, by omega, τ, this ▸ hsend, hrel⟩
  exact ⟨n, hn, votesAt_of_release hv hse hor hmo⟩

/-- **A payload vote of an honest member in a pool is the one of its clock duty.** -/
theorem votesAt_of_pool (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {a : PtcVote (Fintype.card V)} {u : Time} (ha : (a, u) ∈ (Reads.atCut r y (j + 1)).node.ac.ptc)
    (hj : j < r.2.events.length) (hh : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)) :
    ∃ i ≤ j, VotesAt r (r.2.key a.signer) i a := by
  obtain ⟨n, hn, hs, -⟩ := pool_ptc_admitted hv ha
  obtain ⟨i, hi, h⟩ := votesAt_of_call hv (msgCallAt_of_sendOrAdmit hv hs)
    fun hf => hh (r.2.point.faultyAt_mono (evtTime_mono hv (Nat.le_of_lt_succ hn) hj) hf)
  exact ⟨i, by omega, h⟩

/-- The clock duty sends its vote. -/
theorem VotesAt.sent (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {w : PtcVote (Fintype.card V)} (h : VotesAt r v j w) : SendOrAdmitAt r v j (.ptc w) := by
  obtain ⟨t, hev, em, hem, hm⟩ := h
  have h0 := eventLog_tick_first r v j t hev (hv.tick_awake _ _ (List.mem_of_getElem? hev))
    (localDuty_selected hv v)
  rw [List.head?_eq_getElem?] at h0
  exact ⟨trivial, (List.getElem?_eq_some_iff.1 hev).1, _, List.mem_of_getElem? h0, _, rfl,
    Or.inl ⟨em, hem, hm⟩⟩

/-- **The signer of a payload vote in a pool is a member of the committee.** -/
theorem selected_of_pool (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {a : PtcVote (Fintype.card V)} {u : Time}
    (ha : (a, u) ∈ (Reads.atCut r y (j + 1)).node.ac.ptc) :
    a.signer ∈ r.2.sel (.ptc a.slot) := by
  have own {v : V} {i : Nat} (h : VotesAt r v i a) : a.signer ∈ r.2.sel (.ptc a.slot) :=
    h.time.2 ▸ h.selected
  obtain ⟨n, hn, hs, -⟩ := pool_ptc_admitted hv ha
  obtain ⟨ℓ, ⟨hnl, e, he, hcut⟩, hcase⟩ := msgCallAt_of_sendOrAdmit hv hs
  rcases hcase with hm | hem
  swap
  · exact own (votesAt_of_emit hv he hcut hem)
  obtain ⟨o, ho, hmo, hauth⟩ := logged_backed hv y n e he ℓ hcut _ hm
  replace hauth : o.auth = .signed a.signer (.ptc a.slot) := hauth
  rcases (FGProjection.RunCuts.src_iff r.2).1 ((FGProjection.Calls.held_iff.mp
    (FGProjection.RunCuts.held_stateBefore r.2 (n + 1) y)).1 _ ho).self with
    ⟨i, -, O, τ, hev, hpart⟩ | ⟨i, -, τ, hsend, hrel⟩
  · exact r.2.credentials i y O τ hev o hpart _ _ hauth
  · exact own (votesAt_of_release hv hsend hrel hmo)

end Run

end Consensus.EpbsGoldilocks

end
