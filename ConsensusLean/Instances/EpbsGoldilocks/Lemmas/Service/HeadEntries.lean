module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PoolTrace

/-! # The HEAD pool and the envelope receipts along a node's call log

The chronological call log of an event links the AC fields of consecutive entries, from the cut
before the event to the cut after it (`LogChain`). The pool after a logged entry is in the pool
after its event (`entry_heads_cut`). Every entry keeps the envelope receipts and the sampling
observations (`entry_payload_step`), so both grow along the log. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

open Family in
/-- **The pool after a logged entry is in the pool after its event.** -/
theorem entry_heads_cut (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k) :
    ∀ x ∈ e.acPost.heads, x ∈ (Reads.atCut r y (k + 1)).node.ac.heads :=
  (entry_pools_cut hv y he).1

/-! ### Envelope receipts along the call log -/

private def envList {n : Nat} (a : State n) := (a.envelopes, a.observations)

/-- A chronological log fragment tracks the envelope receipts: unlogged changes to other AC
fields, such as installing a block's declaration, do not break a link. -/
private abbrev EnvTrace (sp : Goldilocks.AC.ACParams) :=
  LogChain sp (envList (n := sp.n))

open Family CallLog in
private theorem envTrace_atCut (y : V) (j : Nat) :
    EnvTrace (params (Reads.atCut r y j)) (envList (Reads.atCut r y j).node.ac)
      (eventLog r y j) (envList (Reads.atCut r y (j + 1)).node.ac) :=
  (logChain_atCut (r := r) y j).read fun _ _ h => by
    simp only [bare, Prod.mk.injEq] at h
    simp only [envList, h]

/-- **Fold an indexed payload invariant forward through an event's call log**: an invariant of
the envelope receipts and sampling observations that holds at the start of the event and is kept
by every logged entry holds before every entry and at the end of the event. Unlogged changes
between entries touch neither pool. -/
theorem eventLog_payload_forward (y : V) (j : Nat)
    {P : Nat → List (Envelope (Fintype.card V) × Time) → List (SampleObs × Time) → Prop}
    (h0 : P 0 (Reads.atCut r y j).node.ac.envelopes (Reads.atCut r y j).node.ac.observations)
    (step : ∀ p e, (eventLog r y j)[p]? = some e →
      P p e.acPre.envelopes e.acPre.observations →
      P (p + 1) e.acPost.envelopes e.acPost.observations) :
    P (eventLog r y j).length (Reads.atCut r y (j + 1)).node.ac.envelopes
        (Reads.atCut r y (j + 1)).node.ac.observations ∧
      ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre.envelopes e.acPre.observations := by
  have h := (envTrace_atCut (r := r) y j).forward (P := fun k pr => P k pr.1 pr.2) 0 h0
    (fun p e he hp => by
      simp only [envList, Nat.zero_add] at hp ⊢
      exact step p e he hp)
  simp only [envList, Nat.zero_add] at h
  exact h

/-- **FG entries leave the envelope receipts and sampling observations unchanged.** -/
theorem entry_fg_payload (y : V) {k : Nat} {e : LogEntry (Family.params (Reads.atCut r y k))}
    (he : e ∈ eventLog r y k) {f} (hf : e.cut = .fg f) :
    e.acPost.envelopes = e.acPre.envelopes ∧ e.acPost.observations = e.acPre.observations :=
  Prod.mk.inj ((envTrace_atCut (r := r) y k).fg_eq he hf)

open Family in
/-- **Every logged entry keeps the envelope receipts and sampling observations.** -/
theorem entry_payload_step (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k) :
    (∀ x ∈ e.acPre.envelopes, x ∈ e.acPost.envelopes) ∧
      ∀ x ∈ e.acPre.observations, x ∈ e.acPost.observations := by
  have tr := envTrace_atCut (r := r) y k
  cases hc : e.cut with
  | fg f =>
    obtain ⟨h1, h2⟩ := entry_fg_payload (r := r) y he hc
    exact ⟨fun x hx => h1 ▸ hx, fun x hx => h2 ▸ hx⟩
  | ac ℓ =>
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
    have := step_payload_mono self e.acPre ℓ.frame (evtTime r k) ℓ.call
    rw [hstep] at this
    exact ⟨fun _ hx => this.1 hx, fun _ hx => this.2 hx⟩

/-- The envelope receipts and the observations of `P` are among those of `Q`. -/
private def EnvSub {n : Nat} (P Q : List (Envelope n × Time) × List (SampleObs × Time)) : Prop :=
  (∀ x ∈ P.1, x ∈ Q.1) ∧ ∀ x ∈ P.2, x ∈ Q.2

private theorem envs_event (hv : (epbsSystem ep V).Valid r) (y : V) (k : Nat) :
    ∀ e ∈ eventLog r y k,
      EnvSub (envList (Reads.atCut r y k).node.ac) (envList e.acPre) ∧
      EnvSub (envList e.acPost) (envList (Reads.atCut r y (k + 1)).node.ac) :=
  (eventLog_rel y k (f := envList) (fun _ _ _ _ _ _ h h' => Prod.ext h h') (R := EnvSub)
    (fun _ => ⟨fun _ h => h, fun _ h => h⟩)
    (fun h h' => ⟨fun x hx => h'.1 x (h.1 x hx), fun x hx => h'.2 x (h.2 x hx)⟩)
    fun _ he => entry_payload_step hv y he).2

open Family in
/-- **The envelope receipts after a logged entry are in those after its event.** -/
theorem entry_envelopes_cut (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k) :
    ∀ x ∈ e.acPost.envelopes, x ∈ (Reads.atCut r y (k + 1)).node.ac.envelopes :=
  (envs_event hv y k e he).2.1

open Family in
/-- **The cut's payload pools are kept up to every entry of the event**, and from an earlier
entry's pre-state to a later one's. -/
theorem payload_before_entry (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
      (eventLog r y j)[p]? = some e →
      (∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ e.acPre.envelopes) ∧
        ∀ x ∈ (Reads.atCut r y j).node.ac.observations, x ∈ e.acPre.observations :=
  fun _ e he => (envs_event hv y j e (List.mem_of_getElem? he)).1

open Family in
/-- An earlier entry's pre-state payload pools are kept to every later entry's pre-state. -/
theorem payload_entry_mono (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) {p' : Nat}
    {e' : LogEntry (Family.params (Reads.atCut r y j))} (he' : (eventLog r y j)[p']? = some e') :
    ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
      (eventLog r y j)[p]? = some e → p' ≤ p →
      (∀ x ∈ e'.acPre.envelopes, x ∈ e.acPre.envelopes) ∧
        ∀ x ∈ e'.acPre.observations, x ∈ e.acPre.observations := by
  have hs' := entry_payload_step hv y (List.mem_of_getElem? he')
  have h := (eventLog_payload_forward (r := r) y j
    (P := fun k es os => p' < k → (∀ x ∈ e'.acPre.envelopes, x ∈ es) ∧
      ∀ x ∈ e'.acPre.observations, x ∈ os)
    (fun h => absurd h (Nat.not_lt_zero _)) fun k e he hp hk => by
      have hs := entry_payload_step hv y (List.mem_of_getElem? he)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · exact ⟨fun x hx => hs.1 x ((hp hlt).1 x hx), fun x hx => hs.2 x ((hp hlt).2 x hx)⟩
      · rw [he'] at he
        cases he
        exact hs).2
  intro p e he hle
  rcases Nat.lt_or_eq_of_le hle with hlt | rfl
  · exact h p e he hlt
  · rw [he'] at he
    cases he
    exact ⟨fun _ h => h, fun _ h => h⟩

end Consensus.EpbsGoldilocks

end
