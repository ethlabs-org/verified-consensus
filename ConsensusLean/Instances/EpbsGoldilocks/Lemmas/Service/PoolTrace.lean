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

/-- **A preorder on the fields that every entry respects** relates the start of a call log to each
entry, and each entry to the end. -/
private theorem LogChain.rel {α : Type} {sp : Goldilocks.AC.ACParams} {f : State sp.n → α} {a b}
    {es : List (LogEntry sp)} (h : LogChain sp f a es b) {R : α → α → Prop} (refl : ∀ x, R x x)
    (trans : ∀ {x y z}, R x y → R y z → R x z) (step : ∀ e ∈ es, R (f e.acPre) (f e.acPost)) :
    R a b ∧ ∀ e ∈ es, R a (f e.acPre) ∧ R (f e.acPost) b := by
  induction h with
  | nil => exact ⟨refl _, fun _ h => nomatch h⟩
  | @cons a e es ls ha _ _ ih =>
    obtain ⟨h₁, h₂⟩ := ih fun e' he' => step e' (List.mem_cons_of_mem _ he')
    have he := step e List.mem_cons_self
    subst ha
    refine ⟨trans he h₁, fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨refl _, h₁⟩
    · exact ⟨trans he (h₂ e' he').1, (h₂ e' he').2⟩

/-- `LogChain.rel` for an event's log and a reading `f` of the pools and the payload receipts. -/
theorem eventLog_rel (y : V) (j : Nat) {β : Type}
    {f : State (Family.params (Reads.atCut r y j)).n → β}
    (hf : ∀ A B, A.heads = B.heads → A.ptc = B.ptc → A.offers = B.offers →
      A.restartTime = B.restartTime → A.envelopes = B.envelopes →
      A.observations = B.observations → f A = f B)
    {R : β → β → Prop} (refl : ∀ x, R x x) (trans : ∀ {x y z}, R x y → R y z → R x z)
    (step : ∀ e ∈ eventLog r y j, R (f e.acPre) (f e.acPost)) :
    R (f (Reads.atCut r y j).node.ac) (f (Reads.atCut r y (j + 1)).node.ac) ∧
      ∀ e ∈ eventLog r y j, R (f (Reads.atCut r y j).node.ac) (f e.acPre) ∧
        R (f e.acPost) (f (Reads.atCut r y (j + 1)).node.ac) :=
  ((logChain_atCut (r := r) y j).read fun A B h => by
    simp only [bare, Prod.mk.injEq] at h
    exact hf A B h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1).rel
    refl trans step

/-- The pools of `P` are contained in those of `Q`. -/
private def AllSub {n : Nat} (P Q : Pool n Node × PtcPool n × List (Bid n) × WithBot Time) : Prop :=
  (∀ x ∈ P.1, x ∈ Q.1) ∧ (∀ x ∈ P.2.1, x ∈ Q.2.1) ∧ ∀ x ∈ P.2.2.1, x ∈ Q.2.2.1

private theorem AllSub.refl {n : Nat} (P : Pool n Node × PtcPool n × List (Bid n) × WithBot Time) :
    AllSub P P := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

private theorem AllSub.trans {n : Nat}
    {P Q R : Pool n Node × PtcPool n × List (Bid n) × WithBot Time}
    (h : AllSub P Q) (h' : AllSub Q R) : AllSub P R :=
  ⟨fun x hx => h'.1 x (h.1 x hx), fun x hx => h'.2.1 x (h.2.1 x hx),
    fun x hx => h'.2.2 x (h.2.2 x hx)⟩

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
  cases hc : e.cut with
  | fg f => exact (show poolList e.acPost = poolList e.acPre from
      (poolTrace_atCut (r := r) y k).fg_eq he hc) ▸ .refl _
  | ac ℓ =>
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
    have h₁ := (AC.headStep_step e.acPre ℓ.frame (evtTime r k) self ℓ.call (hres ℓ hc)).1
    have h₂ := (AC.ptc_step e.acPre ℓ.frame (evtTime r k) self ℓ.call (hres ℓ hc)).1
    rw [hstep] at h₁ h₂
    exact ⟨(AC.headStep_iff.mp h₁).1, h₂, entry_offers_step hv y he⟩

/-- An event that does not restart the node only grows its pools, entry by entry. -/
private theorem pools_event (hv : (epbsSystem ep V).Valid r) (y : V) (k : Nat)
    (hnr : ¬ ∃ w, r.2.events[k]? = some (.restart y w)) :
    let a := poolList (Reads.atCut r y k).node.ac
    let b := poolList (Reads.atCut r y (k + 1)).node.ac
    AllSub a b ∧ ∀ e ∈ eventLog r y k, AllSub a (poolList e.acPre) ∧
      AllSub (poolList e.acPost) b := by
  refine (poolTrace_atCut (r := r) y k).rel (R := AllSub) .refl .trans fun e he =>
    entry_pools_step hv y he ?_
  rcases Family.event_cases r y k with ⟨-, h⟩ | h | h
  · rw [h] at he; cases he
  · exact (h.frame hv).nores e he
  · exact (hnr h).elim

private theorem PoolTrace.single {sp : Goldilocks.AC.ACParams} {a b} {e : LogEntry sp}
    (h : PoolTrace sp a [e] b) : a = poolList e.acPre ∧ poolList e.acPost = b := by
  cases h with
  | cons ha _ t => cases t; exact ⟨ha, rfl⟩

open CallLog in
/-- A restart is its event's only entry. -/
private theorem pools_restart (y : V) (k : Nat) {w : Time}
    (hw : r.2.events[k]? = some (.restart y w)) :
    ∀ e ∈ eventLog r y k, poolList (Reads.atCut r y k).node.ac = poolList e.acPre ∧
      poolList e.acPost = poolList (Reads.atCut r y (k + 1)).node.ac := by
  have tr := poolTrace_atCut (r := r) y k
  have hlog : eventLog r y k = (restartLog r.2 (r.2.stateBefore k y) y w).2 := by
    simp [eventLog, hw]
  rw [hlog] at tr ⊢
  simp only [restartLog, entries, Goldilocks.Node.restart, List.map_cons, List.map_nil] at tr ⊢
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact tr.single

/-- **The pools after a logged entry are in the pools after its event.** -/
theorem entry_pools_cut (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : e ∈ eventLog r y k) :
    (∀ x ∈ e.acPost.heads, x ∈ (Reads.atCut r y (k + 1)).node.ac.heads) ∧
      (∀ x ∈ e.acPost.ptc, x ∈ (Reads.atCut r y (k + 1)).node.ac.ptc) ∧
      ∀ x ∈ e.acPost.offers, x ∈ (Reads.atCut r y (k + 1)).node.ac.offers := by
  by_cases h : ∃ w, r.2.events[k]? = some (.restart y w)
  · exact (show AllSub (poolList e.acPost) (poolList (Reads.atCut r y (k + 1)).node.ac) from
      (pools_restart y k h.choose_spec e he).2 ▸ .refl _)
  · exact ((pools_event hv y k h).2 e he).2

/-- **The pools at an event's cut are in the pools before each of its entries.** -/
theorem pools_before_entry (hv : (epbsSystem ep V).Valid r) (y : V) {j : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : e ∈ eventLog r y j) :
    (∀ x ∈ (Reads.atCut r y j).node.ac.heads, x ∈ e.acPre.heads) ∧
      (∀ x ∈ (Reads.atCut r y j).node.ac.ptc, x ∈ e.acPre.ptc) ∧
      ∀ x ∈ (Reads.atCut r y j).node.ac.offers, x ∈ e.acPre.offers := by
  by_cases h : ∃ w, r.2.events[j]? = some (.restart y w)
  · exact (show AllSub (poolList (Reads.atCut r y j).node.ac) (poolList e.acPre) from
      (pools_restart y j h.choose_spec e he).1 ▸ .refl _)
  · exact ((pools_event hv y j h).2 e he).1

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
    have offers := ((poolTrace_atCut (r := r) y n).rel (R := fun P Q => ∀ x ∈ P.2.2.1, x ∈ Q.2.2.1)
      (fun _ _ h => h) (fun h h' x hx => h' x (h x hx)) fun e he => entry_offers_step hv y he).1
    refine ⟨fun x hx => offers x (ih.1 x hx), fun hnr => ?_⟩
    obtain ⟨ih₁, ih₂⟩ := ih.2 fun m h₁ h₂ => hnr m h₁ (by omega)
    have h := (pools_event hv y n fun ⟨t, h⟩ => hnr n hkn n.lt_succ_self t h).1
    exact ⟨fun x hx => h.1 x (ih₁ x hx), fun x hx => h.2.1 x (ih₂ x hx)⟩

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
  fun e he => let ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
    ((poolTrace_atCut (r := r) y j).forward (P := fun _ P => Q P.1 P.2.1 P.2.2.2) 0 h0
      fun _ e he => step e (List.mem_of_getElem? he)).2 p e hp

/-- **FG entries keep the ballot pools and the restart time.** -/
theorem entry_fg_pools (y : V) {k : Nat} {e : LogEntry (Family.params (Reads.atCut r y k))}
    (he : e ∈ eventLog r y k) {f} (hf : e.cut = .fg f) :
    e.acPost.heads = e.acPre.heads ∧ e.acPost.ptc = e.acPre.ptc ∧
      e.acPost.restartTime = e.acPre.restartTime := by
  have h := (poolTrace_atCut (r := r) y k).fg_eq he hf
  exact ⟨congrArg (fun z => z.1) h, congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2.2) h⟩

end Consensus.EpbsGoldilocks

end
