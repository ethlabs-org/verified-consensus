module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.Reads
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.EventInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Lemmas.Model.Candidates

@[expose] public section

/-! # A late payload: when a payload vote is sent

`released_vote`: a payload vote leaves its node at the clock duty `2Δ` after the start of a slot,
and a YES means that the node held an envelope for the block before that event. -/

namespace Consensus.EpbsGoldilocks.LostPayload
open Family Wire CallLog Model

section AC
open Goldilocks.AC (ACParams)
variable {sp : ACParams}

theorem tryHead_no_ptc (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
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

/-- **Only the clock call emits a payload vote**, in the middle of the slot, and a YES means that
the node held an envelope for the block before the call. -/
theorem step_ptc (k : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) : ∀ em ∈ ((epbsAC sp).step k A Φ t c).2, ∀ w, em.msg = .ptc w →
      c = .tick ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ ∧
        (w.target.yes = true → ∃ P, A.holds P ∧ P.root = w.target.root) := by
  classical
  intro em hem w hw
  cases c with
  | tick =>
    refine ⟨rfl, ?_⟩
    change em ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t k).2 at hem
    unfold AC.tick at hem
    dsimp only at hem
    split at hem
    · cases hem
    split at hem
    · exact absurd hw (tryHead_no_ptc _ _ _ _ em hem w)
    split at hem
    swap
    · cases hem
    rename_i ht
    refine ⟨ht, ?_⟩
    have hU : (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).envelopes =
          A.envelopes := by
      split
      · rfl
      · unfold AC.regular AC.record; dsimp only
        split
        · rfl
        · split_ifs <;> rfl
    generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU hem
    split at hem
    swap
    · cases hem
    obtain rfl := List.mem_singleton.mp hem
    cases hw
    intro hy
    obtain ⟨P, ⟨u, hu⟩, hb, -⟩ := of_decide_eq_true hy
    exact ⟨P, ⟨u, hU ▸ hu⟩, hb.2.2.1⟩
  | proposal => cases hem
  | toFG => cases hem
  | message m => exact absurd hw (tryHead_no_ptc _ _ _ _ em hem w)
  | block B => exact absurd hw (tryHead_no_ptc _ _ _ _ em hem w)
  | restart => cases hem

end AC

variable {ep : EpbsParams} {p : Public}

/-- No payload vote is queued. -/
def NoVote (L : Local ep p) : Prop := ∀ c ∈ L.outbox, ∀ b, c.1 ≠ .data (.ac (.ptc b))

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

theorem noVote_inv : LocalInv (ep := ep) (p := p) AnyObj NoVote where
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
theorem act_noVote {L : Local ep p} (h : NoVote L) {d : Duty} (hd : ∀ t, d ≠ .tick t) :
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
theorem signed_votes {X : PtcVote (pubOf E).n → Prop} {d : Duty} {cs : List (Candidate (pubOf E).n)}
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

theorem vote_ind (X : PtcVote (pubOf E).n → Prop) (nd₀ : EngineNode ep E) :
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

/-- **A payload vote is sent at the clock duty of its slot**, and a YES means that the node held an
envelope for the block before that event. -/
theorem released_vote (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat} {t : Time}
    (hs : r.2.SendsAt v j t) {o : Object (pubOf r.1).n} (ho : o ∈ r.2.releasesAt j)
    {w : PtcVote (pubOf r.1).n} (hm : o.msg = .data (.ac (.ptc w))) :
    r.2.events[j]? = some (.tick v t) ∧
      t = 4 * r.1.ΔAC * (params (Reads.atCut r v j)).slot t + 2 * r.1.ΔAC ∧
      (w.target.yes = true →
        ∃ P, (Reads.atCut r v j).node.ac.holds P ∧ P.root = w.target.root) := by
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
  refine ⟨he, ?_⟩
  let X : PtcVote (pubOf r.1).n → Prop := fun w =>
    t = 4 * r.1.ΔAC * (params (Reads.atCut r v j)).slot t + 2 * r.1.ΔAC ∧
      (w.target.yes = true →
        ∃ P, (Reads.atCut r v j).node.ac.holds P ∧ P.root = w.target.root)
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
    exact (step_ptc _ _ _ _ _ em hem b (Body.ac.inj (Msg.data.inj hb))).2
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

end Consensus.EpbsGoldilocks.LostPayload
end
