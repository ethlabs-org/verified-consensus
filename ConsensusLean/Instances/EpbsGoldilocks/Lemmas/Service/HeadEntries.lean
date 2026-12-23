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

/-! # The HEAD pool along a node's call log

The chronological call log of an event links the HEAD pools of consecutive entries, from the
cut before the event to the cut after it (`HeadTrace`, the log replay of `Sleepy/TallyIndex`
for the pool). Every entry other than a restart only grows the pool (`AC.headStep_step`), and a
restart is its event's only entry, so the pool after any logged entry is contained in the pool
after its event (`entry_heads_cut`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

private def headList {n : Nat} (a : State n) := a.heads

/-- A chronological log fragment tracks the HEAD pool: unlogged changes to other AC fields,
such as installing a block's declaration, do not break a link. -/
private abbrev HeadTrace (sp : Goldilocks.AC.ACParams) :=
  LogChain sp (headList (n := sp.n))

open Family CallLog in
private theorem headTrace_atCut (y : V) (j : Nat) :
    HeadTrace (params (Reads.atCut r y j)) (headList (Reads.atCut r y j).node.ac)
      (eventLog r y j) (headList (Reads.atCut r y (j + 1)).node.ac) :=
  (logChain_atCut (r := r) y j).read fun _ _ h => by
    simp only [bare, Prod.mk.injEq] at h
    simp only [headList, h]

private theorem HeadTrace.sub {sp : Goldilocks.AC.ACParams} {a b} {es : List (LogEntry sp)}
    (h : HeadTrace sp a es b) (hmono : ∀ e ∈ es, ∀ x ∈ e.acPre.heads, x ∈ e.acPost.heads) :
    (∀ e ∈ es, ∀ x ∈ e.acPost.heads, x ∈ b) ∧ ∀ x ∈ a, x ∈ b := by
  induction h with
  | nil => exact ⟨fun _ h => (nomatch h), fun _ h => h⟩
  | @cons a e es ls ha _ _ ih =>
    obtain ⟨ih1, ih2⟩ := ih fun e' he' => hmono e' (List.mem_cons_of_mem _ he')
    refine ⟨fun e' he' x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact ih2 x hx
      · exact ih1 e' he' x hx
    · rw [ha] at hx
      exact ih2 x (hmono e List.mem_cons_self x hx)

private theorem HeadTrace.single {sp : Goldilocks.AC.ACParams} {a b} {e : LogEntry sp}
    (h : HeadTrace sp a [e] b) : e.acPost.heads = b := by
  cases h with
  | cons _ _ t => cases t; rfl

open Family in
/-- **The pool after a logged entry is in the pool after its event.** -/
theorem entry_heads_cut (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k) :
    ∀ x ∈ e.acPost.heads, x ∈ (Reads.atCut r y (k + 1)).node.ac.heads := by
  have tr := headTrace_atCut (r := r) y k
  have other : (∀ ev, r.2.events[k]? = some ev → ev.node ≠ y) → False := fun h => by
    obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := k) h
    rw [h2] at he
    cases he
  have mono (hres : ∀ e ∈ eventLog r y k, ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart) :
      ∀ e ∈ eventLog r y k, ∀ x ∈ e.acPre.heads, x ∈ e.acPost.heads := by
    intro e' he' x hx
    cases hc : e'.cut with
    | fg f => exact (show e'.acPost.heads = e'.acPre.heads from tr.fg_eq he' hc) ▸ hx
    | ac ℓ =>
      obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he' hc
      have hs := (AC.headStep_step e'.acPre ℓ.frame (evtTime r k) self ℓ.call
        (hres e' he' ℓ hc)).1
      rw [hstep] at hs
      exact (AC.headStep_iff.mp hs).1 x hx
  cases hev : r.2.events[k]? with
  | none => exact (other fun ev h => by simp [hev] at h).elim
  | some ev =>
    have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have ht0 : 0 ≤ ev.time := by
      have := (hv.in_horizon _ (List.getElem_mem hkl)).1
      rwa [(List.getElem?_eq_some_iff.mp hev).2] at this
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        have hn' : w = y := hn
        subst hn'
        have hF := HeadFrame.event w ht0 (Or.inl hev)
        exact (tr.sub (mono hF.nores)).1 e he
      | deliver w o t =>
        have hn' : w = y := hn
        subst hn'
        have hF := HeadFrame.event w ht0 (Or.inr ⟨o, hev⟩)
        exact (tr.sub (mono hF.nores)).1 e he
      | restart w t =>
        have hn' : w = y := hn
        subst hn'
        have hlog : eventLog r w k =
            (CallLog.restartLog r.2 (r.2.stateBefore k w) w t).2 := by
          simp [eventLog, hev]
        rw [hlog] at tr he
        simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart, List.map_cons,
          List.map_nil] at tr he
        rw [List.mem_singleton] at he
        subst he
        intro x hx
        rw [tr.single] at hx
        exact hx
    · exact (other fun ev' h => by rw [hev] at h; cases h; exact hn).elim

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

private theorem EnvTrace.sub {sp : Goldilocks.AC.ACParams} {a b} {es : List (LogEntry sp)}
    (h : EnvTrace sp a es b)
    (hmono : ∀ e ∈ es, ∀ x ∈ e.acPre.envelopes, x ∈ e.acPost.envelopes) :
    ∀ e ∈ es, ∀ x ∈ e.acPost.envelopes, x ∈ b.1 := by
  have key : ∀ {a b} {es : List (LogEntry sp)}, EnvTrace sp a es b →
      (∀ e ∈ es, ∀ x ∈ e.acPre.envelopes, x ∈ e.acPost.envelopes) →
      (∀ e ∈ es, ∀ x ∈ e.acPost.envelopes, x ∈ b.1) ∧ ∀ x ∈ a.1, x ∈ b.1 := by
    intro a b es h hmono
    induction h with
    | nil => exact ⟨fun _ h => (nomatch h), fun _ h => h⟩
    | @cons a e es ls ha hfg _ ih =>
      obtain ⟨ih1, ih2⟩ := ih fun e' he' => hmono e' (List.mem_cons_of_mem _ he')
      refine ⟨fun e' he' x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact ih2 x hx
        · exact ih1 e' he' x hx
      · rw [ha] at hx
        exact ih2 x (hmono e List.mem_cons_self x hx)
  exact (key h hmono).1

private theorem receive_envelopes_sub {sp : Goldilocks.AC.ACParams} (A : State sp.n) (t : Time)
    (m : Message sp.n) : ∀ x ∈ A.envelopes, x ∈ (AC.receive sp A t m).envelopes := by
  intro x hx
  cases m <;> simp only [AC.receive] <;> (try split) <;>
    first | exact hx | exact List.mem_cons_of_mem _ hx

/-- **Every AC call keeps the envelope receipts.** -/
theorem acStep_envelopes_sub {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) :
    ∀ x ∈ A.envelopes, x ∈ ((epbsAC sp).step self A Φ t c).1.envelopes := by
  classical
  intro x hx
  cases c with
  | tick =>
    change x ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t self).1.envelopes
    rw [tick_envelopes]; exact hx
  | proposal =>
    change x ∈ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.envelopes
    unfold AC.proposal
    dsimp only
    split
    · exact hx
    · exact hx
  | toFG => exact hx
  | message m =>
    change x ∈ (AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.envelopes
    rw [tryHead_envelopes, optimistic_envelopes]
    exact receive_envelopes_sub _ t m x hx
  | block B =>
    change x ∈ (AC.tryHead sp (AC.optimistic sp
      (if ∃ C u, (C,u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
        else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.envelopes
    rw [tryHead_envelopes, optimistic_envelopes]
    split <;> exact hx
  | restart => exact hx

open Family in
/-- **The envelope receipts after a logged entry are in those after its event.** -/
theorem entry_envelopes_cut (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k) :
    ∀ x ∈ e.acPost.envelopes, x ∈ (Reads.atCut r y (k + 1)).node.ac.envelopes := by
  have tr := envTrace_atCut (r := r) y k
  refine tr.sub (fun e' he' x hx => ?_) e he
  cases hc : e'.cut with
  | fg f => exact (show e'.acPost.envelopes = e'.acPre.envelopes from
      congrArg Prod.fst (tr.fg_eq he' hc)) ▸ hx
  | ac ℓ =>
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he' hc
    have := acStep_envelopes_sub self e'.acPre ℓ.frame (evtTime r k) ℓ.call x hx
    rw [hstep] at this
    exact this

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
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := acStep_envelopes_sub self e.acPre ℓ.frame (evtTime r k) ℓ.call x hx
      rw [hstep] at this
      exact this
    · by_cases hres : ℓ.call = .restart
      · have h := congrArg (fun z => z.1.observations) hstep
        rw [hres] at h
        exact h ▸ hx
      · have := AC.obs_step e.acPre ℓ.frame (evtTime r k) self ℓ.call hres x hx
        rw [hstep] at this
        exact this

open Family in
/-- **The cut's payload pools are kept up to every entry of the event**, and from an earlier
entry's pre-state to a later one's. -/
theorem payload_before_entry (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
      (eventLog r y j)[p]? = some e →
      (∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ e.acPre.envelopes) ∧
        ∀ x ∈ (Reads.atCut r y j).node.ac.observations, x ∈ e.acPre.observations :=
  (eventLog_payload_forward (r := r) y j
    (P := fun _ es os => (∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ es) ∧
      ∀ x ∈ (Reads.atCut r y j).node.ac.observations, x ∈ os)
    ⟨fun _ h => h, fun _ h => h⟩ fun _ _ he hp =>
      let hs := entry_payload_step hv y (List.mem_of_getElem? he)
      ⟨fun x hx => hs.1 x (hp.1 x hx), fun x hx => hs.2 x (hp.2 x hx)⟩).2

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
