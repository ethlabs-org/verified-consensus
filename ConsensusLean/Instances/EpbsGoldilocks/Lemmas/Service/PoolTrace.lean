module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain

/-! # The HEAD, PTC and offer pools along a node's call log

The chronological call log of an event links the pools of consecutive entries, from the cut
before the event to the cut after it (`PoolTrace`, as `HeadTrace` in `Service/HeadEntries` for the
HEAD pool alone). Every AC call keeps the offers, and every call other than a restart keeps the
ballot pools, so the pools before an entry contain the pools at the event's cut
(`pools_before_entry`), the pools after an entry are in the pools after the event
(`entry_pools_cut`), and the pools grow from cut to cut while no restart intervenes
(`pools_cut_mono`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- The AC pools a later call reads (HEAD and PTC ballots and builder offers) and the restart
time. -/
private def poolList {n : Nat} (a : State n) := (a.heads, a.ptc, a.offers, a.restartTime)

/-- A chronological log fragment tracks the pools: unlogged changes to other AC fields,
such as installing a block's declaration, do not break a link. -/
private abbrev PoolTrace (sp : Goldilocks.AC.ACParams) :=
  LogChain sp (poolList (n := sp.n))

open Family CallLog in
private theorem poolTrace_atCut (y : V) (j : Nat) :
    PoolTrace (params (Reads.atCut r y j)) (poolList (Reads.atCut r y j).node.ac)
      (eventLog r y j) (poolList (Reads.atCut r y (j + 1)).node.ac) :=
  (logChain_atCut (r := r) y j).read fun _ _ h => by
    simp only [bare, Prod.mk.injEq] at h
    simp only [poolList, h]

/-- Pools of `P` contained in those of `Q`: all three, or the offers alone. -/
private def AllSub {n : Nat} (P Q : Pool n Node × PtcPool n × List (Bid n) × WithBot Time) : Prop :=
  (∀ x ∈ P.1, x ∈ Q.1) ∧ (∀ x ∈ P.2.1, x ∈ Q.2.1) ∧ ∀ x ∈ P.2.2.1, x ∈ Q.2.2.1

private theorem AllSub.refl {n : Nat} (P : Pool n Node × PtcPool n × List (Bid n) × WithBot Time) :
    AllSub P P := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

private theorem AllSub.trans {n : Nat}
    {P Q R : Pool n Node × PtcPool n × List (Bid n) × WithBot Time}
    (h : AllSub P Q) (h' : AllSub Q R) : AllSub P R :=
  ⟨fun x hx => h'.1 x (h.1 x hx), fun x hx => h'.2.1 x (h.2.1 x hx),
    fun x hx => h'.2.2 x (h.2.2 x hx)⟩

private theorem PoolTrace.sub {sp : Goldilocks.AC.ACParams} {a b} {es : List (LogEntry sp)}
    (h : PoolTrace sp a es b) (hmono : ∀ e ∈ es, AllSub (poolList e.acPre) (poolList e.acPost)) :
    (∀ e ∈ es, AllSub (poolList e.acPost) b) ∧ AllSub a b := by
  induction h with
  | nil => exact ⟨fun _ h => (nomatch h), AllSub.refl _⟩
  | @cons a e es ls ha _ _ ih =>
    obtain ⟨ih1, ih2⟩ := ih fun e' he' => hmono e' (List.mem_cons_of_mem _ he')
    refine ⟨fun e' he' => ?_, ?_⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact ih2
      · exact ih1 e' he'
    · rw [ha]; exact (hmono e List.mem_cons_self).trans ih2

private theorem PoolTrace.before {sp : Goldilocks.AC.ACParams} {a b} {es : List (LogEntry sp)}
    (h : PoolTrace sp a es b) (hmono : ∀ e ∈ es, AllSub (poolList e.acPre) (poolList e.acPost)) :
    ∀ e ∈ es, AllSub a (poolList e.acPre) := by
  induction h with
  | nil => exact fun _ h => (nomatch h)
  | @cons a e es ls ha _ _ ih =>
    have ih := ih fun e' he' => hmono e' (List.mem_cons_of_mem _ he')
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · rw [ha]; exact AllSub.refl _
    · rw [ha]; exact (hmono e List.mem_cons_self).trans (ih e' he')

private theorem PoolTrace.offers {sp : Goldilocks.AC.ACParams} {a b} {es : List (LogEntry sp)}
    (h : PoolTrace sp a es b)
    (hmono : ∀ e ∈ es, ∀ x ∈ e.acPre.offers, x ∈ e.acPost.offers) :
    ∀ x ∈ a.2.2.1, x ∈ b.2.2.1 := by
  induction h with
  | nil => exact fun _ h => h
  | @cons a e es ls ha _ _ ih =>
    intro x hx
    rw [ha] at hx
    exact ih (fun e' he' => hmono e' (List.mem_cons_of_mem _ he')) x
      (hmono e List.mem_cons_self x hx)

private theorem PoolTrace.single {sp : Goldilocks.AC.ACParams} {a b} {e : LogEntry sp}
    (h : PoolTrace sp a [e] b) : a = poolList e.acPre ∧ poolList e.acPost = b := by
  cases h with
  | cons ha _ t => cases t; exact ⟨ha, rfl⟩

/-- **Every AC call keeps the offers**, a restart included. -/
theorem acStep_offers_sub {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (A : State sp.n) (Φ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call) :
    ∀ x ∈ A.offers, x ∈ ((epbsAC sp).step self A Φ t c).1.offers := by
  classical
  intro x hx
  cases c with
  | tick =>
    change x ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t self).1.offers
    rw [(offers_tick ..).1]; exact hx
  | proposal =>
    change x ∈ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.offers
    unfold AC.proposal
    dsimp only
    split <;> exact hx
  | toFG => exact hx
  | message m =>
    change x ∈ (AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.offers
    rw [(offers_tryHead ..).1, (offers_optimistic ..).1]
    change x ∈ (eraseState A).offers at hx
    cases m <;> simp only [AC.receive] <;> (try split) <;>
      first | exact hx | exact List.mem_append_left _ hx
  | block B =>
    change x ∈ (AC.tryHead sp (AC.optimistic sp
      (if ∃ C u, (C,u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
        else {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (eraseFrame Φ) t) (eraseFrame Φ) t self).1.offers
    rw [(offers_tryHead ..).1, (offers_optimistic ..).1]
    split <;> exact hx
  | restart => exact hx

open Family in
private theorem entry_offers_step (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k) :
    ∀ x ∈ e.acPre.offers, x ∈ e.acPost.offers := by
  intro x hx
  cases hc : e.cut with
  | fg f =>
    have h2 : e.acPost.offers = e.acPre.offers :=
      congrArg (fun z => z.2.2.1) ((poolTrace_atCut (r := r) y k).fg_eq he hc)
    exact h2 ▸ hx
  | ac ℓ =>
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
    have := acStep_offers_sub self e.acPre ℓ.frame (evtTime r k) ℓ.call x hx
    rw [hstep] at this
    exact this

open Family in
private theorem entry_pools_step (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k)
    (hres : ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart) :
    AllSub (poolList e.acPre) (poolList e.acPost) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, entry_offers_step hv y he⟩
  · change x ∈ e.acPost.heads
    cases hc : e.cut with
    | fg f =>
      have h2 : e.acPost.heads = e.acPre.heads :=
        congrArg (fun z => z.1) ((poolTrace_atCut (r := r) y k).fg_eq he hc)
      exact h2 ▸ hx
    | ac ℓ =>
      obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
      have hs := (AC.headStep_step e.acPre ℓ.frame (evtTime r k) self ℓ.call (hres ℓ hc)).1
      rw [hstep] at hs
      exact (AC.headStep_iff.mp hs).1 x hx
  · change x ∈ e.acPost.ptc
    cases hc : e.cut with
    | fg f =>
      have h2 : e.acPost.ptc = e.acPre.ptc :=
        congrArg (fun z => z.2.1) ((poolTrace_atCut (r := r) y k).fg_eq he hc)
      exact h2 ▸ hx
    | ac ℓ =>
      obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
      have hs := (AC.ptc_step e.acPre ℓ.frame (evtTime r k) self ℓ.call (hres ℓ hc)).1
      rw [hstep] at hs
      exact hs x hx

open Family in
/-- The shape of an event's call log for a node: none, or a tick or delivery whose entries are
not restarts, or a restart whose only entry is the restart. -/
private theorem eventLog_cases (hv : (epbsSystem ep V).Valid r) (y : V) (k : Nat) :
    eventLog r y k = [] ∨
      (∀ e ∈ eventLog r y k, ∀ ℓ, e.cut = .ac ℓ → ℓ.call ≠ .restart) ∨
      ∃ e, eventLog r y k = [e] := by
  cases hev : r.2.events[k]? with
  | none => exact Or.inl (atCut_succ_other (r := r) y (fun ev h => by simp [hev] at h)).2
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
        exact Or.inr (Or.inl (HeadFrame.event w ht0 (Or.inl hev)).nores)
      | deliver w o t =>
        have hn' : w = y := hn
        subst hn'
        exact Or.inr (Or.inl (HeadFrame.event w ht0 (Or.inr ⟨o, hev⟩)).nores)
      | restart w t =>
        have hn' : w = y := hn
        subst hn'
        refine Or.inr (Or.inr ?_)
        simp only [eventLog, hev, ite_true, CallLog.restartLog, CallLog.entries,
          Goldilocks.Node.restart, List.map_cons, List.map_nil]
        exact ⟨_, rfl⟩
    · exact Or.inl (atCut_succ_other (r := r) y
        (fun ev' h => by rw [hev] at h; cases h; exact hn)).2

/-- **The pools after a logged entry are in the pools after its event.** -/
theorem entry_pools_cut (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k) :
    (∀ x ∈ e.acPost.heads, x ∈ (Reads.atCut r y (k + 1)).node.ac.heads) ∧
      (∀ x ∈ e.acPost.ptc, x ∈ (Reads.atCut r y (k + 1)).node.ac.ptc) ∧
      ∀ x ∈ e.acPost.offers, x ∈ (Reads.atCut r y (k + 1)).node.ac.offers := by
  have tr := poolTrace_atCut (r := r) y k
  rcases eventLog_cases hv y k with h | h | ⟨e₀, h⟩
  · rw [h] at he; cases he
  · exact (tr.sub fun e' he' => entry_pools_step hv y he' (h e' he')).1 e he
  · rw [h] at tr he
    rw [List.mem_singleton] at he
    subst he
    obtain ⟨-, h2⟩ := tr.single
    simp only [poolList, Prod.mk.injEq] at h2
    obtain ⟨ha, hb, hc, -⟩ := h2
    rw [← ha, ← hb, ← hc]
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- **The pools at an event's cut are in the pools before each of its entries.** -/
theorem pools_before_entry (hv : (epbsSystem ep V).Valid r) (y : V) {j : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : e ∈ eventLog r y j) :
    (∀ x ∈ (Reads.atCut r y j).node.ac.heads, x ∈ e.acPre.heads) ∧
      (∀ x ∈ (Reads.atCut r y j).node.ac.ptc, x ∈ e.acPre.ptc) ∧
      ∀ x ∈ (Reads.atCut r y j).node.ac.offers, x ∈ e.acPre.offers := by
  have tr := poolTrace_atCut (r := r) y j
  rcases eventLog_cases hv y j with h | h | ⟨e₀, h⟩
  · rw [h] at he; cases he
  · exact tr.before (fun e' he' => entry_pools_step hv y he' (h e' he')) e he
  · rw [h] at tr he
    rw [List.mem_singleton] at he
    subst he
    obtain ⟨h2, -⟩ := tr.single
    simp only [poolList, Prod.mk.injEq] at h2
    obtain ⟨ha, hb, hc, -⟩ := h2
    rw [← ha, ← hb, ← hc]
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

open Family in
/-- **The pools grow from cut to cut**: the offers always, the ballot pools while no restart of
the node intervenes. -/
theorem pools_cut_mono (hv : (epbsSystem ep V).Valid r) (y : V) {k k' : Nat} (hk : k ≤ k') :
    (∀ x ∈ (Reads.atCut r y k).node.ac.offers, x ∈ (Reads.atCut r y k').node.ac.offers) ∧
      ((∀ n, k ≤ n → n < k' → ∀ t, r.2.events[n]? ≠ some (.restart y t)) →
        (∀ x ∈ (Reads.atCut r y k).node.ac.heads, x ∈ (Reads.atCut r y k').node.ac.heads) ∧
        ∀ x ∈ (Reads.atCut r y k).node.ac.ptc, x ∈ (Reads.atCut r y k').node.ac.ptc) := by
  induction k', hk using Nat.le_induction with
  | base => exact ⟨fun _ h => h, fun _ => ⟨fun _ h => h, fun _ h => h⟩⟩
  | succ n hkn ih =>
    have tr := poolTrace_atCut (r := r) y n
    have hoff : ∀ x ∈ (Reads.atCut r y n).node.ac.offers,
        x ∈ (Reads.atCut r y (n + 1)).node.ac.offers :=
      tr.offers fun e he => entry_offers_step hv y he
    refine ⟨fun x hx => hoff x (ih.1 x hx), fun hnr => ?_⟩
    obtain ⟨ih1, ih2⟩ := ih.2 fun m h1 h2 => hnr m h1 (by omega)
    have hstep : (∀ x ∈ (Reads.atCut r y n).node.ac.heads,
          x ∈ (Reads.atCut r y (n + 1)).node.ac.heads) ∧
        ∀ x ∈ (Reads.atCut r y n).node.ac.ptc, x ∈ (Reads.atCut r y (n + 1)).node.ac.ptc := by
      cases hev : r.2.events[n]? with
      | none =>
        rw [(atCut_succ_other (r := r) y (fun ev h => by simp [hev] at h)).1]
        exact ⟨fun _ h => h, fun _ h => h⟩
      | some ev =>
        have hnl : n < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
        have ht0 : 0 ≤ ev.time := by
          have := (hv.in_horizon _ (List.getElem_mem hnl)).1
          rwa [(List.getElem?_eq_some_iff.mp hev).2] at this
        by_cases hn : ev.node = y
        · cases ev with
          | tick w t =>
            have hn' : w = y := hn
            subst hn'
            exact ⟨(HeadFrame.event w ht0 (Or.inl hev)).grow,
              (PtcFrame.event w ht0 (Or.inl hev)).pgrow⟩
          | deliver w o t =>
            have hn' : w = y := hn
            subst hn'
            exact ⟨(HeadFrame.event w ht0 (Or.inr ⟨o, hev⟩)).grow,
              (PtcFrame.event w ht0 (Or.inr ⟨o, hev⟩)).pgrow⟩
          | restart w t =>
            have hn' : w = y := hn
            subst hn'
            exact absurd hev (hnr n hkn (Nat.lt_succ_self n) t)
        · rw [(atCut_succ_other (r := r) y
            (fun ev' h => by rw [hev] at h; cases h; exact hn)).1]
          exact ⟨fun _ h => h, fun _ h => h⟩
    exact ⟨fun x hx => hstep.1 x (ih1 x hx), fun x hx => hstep.2 x (ih2 x hx)⟩

private theorem PoolTrace.fwd {sp : Goldilocks.AC.ACParams} {a b} {es : List (LogEntry sp)}
    (h : PoolTrace sp a es b)
    {Q : Pool sp.n Node × PtcPool sp.n × List (Bid sp.n) × WithBot Time → Prop} (h0 : Q a)
    (step : ∀ e ∈ es, Q (poolList e.acPre) → Q (poolList e.acPost)) :
    ∀ e ∈ es, Q (poolList e.acPre) := by
  induction h with
  | nil => exact fun _ h => (nomatch h)
  | @cons a e es ls ha _ _ ih =>
    intro e' he'
    have hq : Q (poolList e.acPre) := ha ▸ h0
    rcases List.mem_cons.mp he' with rfl | he'
    · exact hq
    · exact ih (step e List.mem_cons_self hq)
        (fun e'' he'' => step e'' (List.mem_cons_of_mem _ he'')) e' he'

/-- **Fold an invariant of the ballot pools and the restart time forward through an event's call
log**: one that holds at the event's cut and is kept by every logged entry holds before every
entry. -/
theorem pools_forward (y : V) (j : Nat)
    {Q : Pool (Family.params (Reads.atCut r y j)).n Node →
      PtcPool (Family.params (Reads.atCut r y j)).n → WithBot Time → Prop}
    (h0 : Q (Reads.atCut r y j).node.ac.heads (Reads.atCut r y j).node.ac.ptc
      (Reads.atCut r y j).node.ac.restartTime)
    (step : ∀ e ∈ eventLog r y j, Q e.acPre.heads e.acPre.ptc e.acPre.restartTime →
      Q e.acPost.heads e.acPost.ptc e.acPost.restartTime) :
    ∀ e ∈ eventLog r y j, Q e.acPre.heads e.acPre.ptc e.acPre.restartTime :=
  (poolTrace_atCut (r := r) y j).fwd (Q := fun P => Q P.1 P.2.1 P.2.2.2) h0 step

/-- **FG entries keep the ballot pools and the restart time.** -/
theorem entry_fg_pools (y : V) {k : Nat} {e : LogEntry (Family.params (Reads.atCut r y k))}
    (he : e ∈ eventLog r y k) {f} (hf : e.cut = .fg f) :
    e.acPost.heads = e.acPre.heads ∧ e.acPost.ptc = e.acPre.ptc ∧
      e.acPost.restartTime = e.acPre.restartTime := by
  have h := (poolTrace_atCut (r := r) y k).fg_eq he hf
  exact ⟨congrArg (fun z => z.1) h, congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2.2) h⟩

end Consensus.EpbsGoldilocks

end
