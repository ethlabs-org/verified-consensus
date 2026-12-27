module
public import ConsensusLeanTest.Layers.Slots.EpbsCasts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What an ePBS node casts is what it sends

A node sends the votes that it casts in an event, and no others (`released_cast`). It casts at most
one HEAD vote in a slot, and at most one vote of the payload committee (`one_head`, `one_ptc`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Family

/-- A HEAD vote or a vote of the payload committee. -/
@[expose] def Ballot {n : Nat} (m : Message n) : Prop := (∃ v, m = .head v) ∨ ∃ v, m = .ptc v

/-- **A call of the log casts this message.** -/
@[expose] def CastIn {sp : Goldilocks.AC.ACParams} (ℓ : List (LogEntry sp)) (m : Message sp.n) : Prop := ∃ e ∈ ℓ, ∃ a, e.cut = .ac a ∧ ∃ x ∈ a.emits, x.msg = m

theorem CastIn.mono {sp : Goldilocks.AC.ACParams} {ℓ ℓ' : List (LogEntry sp)} {m : Message sp.n} (h : CastIn ℓ m) (hs : ℓ ⊆ ℓ') : CastIn ℓ' m :=
  let ⟨e, he, x⟩ := h; ⟨e, hs he, x⟩

theorem castIn_append {sp : Goldilocks.AC.ACParams} {ℓ ℓ' : List (LogEntry sp)} {m : Message sp.n} : CastIn (ℓ ++ ℓ') m ↔ CastIn ℓ m ∨ CastIn ℓ' m := by
  unfold CastIn
  constructor
  · rintro ⟨e, he, x⟩; exact (List.mem_append.1 he).imp (fun he => ⟨e, he, x⟩) fun he => ⟨e, he, x⟩
  · rintro (⟨e, he, x⟩ | ⟨e, he, x⟩)
    exacts [⟨e, List.mem_append_left _ he, x⟩, ⟨e, List.mem_append_right _ he, x⟩]

/-! ## Sent votes are cast -/

section Sent
variable {ep : EpbsParams} {p : Model.Public}

/-- Each vote that waits to be sent was cast in the log. -/
@[expose] def Waits (L₀ : Local ep p) (L : Local ep p) (ℓ : List (LogEntry (Family.params L₀))) : Prop :=
  ∀ c ∈ L.outbox, ∀ m : Message p.n, Ballot m → c.1 = .data (.ac m) → CastIn (sp := Family.params L₀) ℓ m

private theorem waits_publish {L₀ L : Local ep p} {ℓ : List (LogEntry (Family.params L₀))} (h : Waits L₀ L ℓ) (o : Option (Wire.Object p.n)) (g)
    (R : Goldilocks.NodeState (epbsAC (Family.params L)) × List (Goldilocks.Cut (epbsAC (Family.params L)))) : Waits L₀ (publish L o R) (ℓ ++ entries L g R) := by
  intro c hc m hm hcm
  rcases List.mem_append.1 hc with hc | hc
  · exact (h c hc m hm hcm).mono (List.subset_append_left _ _)
  obtain ⟨cut, hcut, hc⟩ := List.mem_flatMap.1 hc
  cases cut with
  | fg _ => cases hc
  | ac l =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    refine CastIn.mono ⟨_, List.mem_map_of_mem hcut, l, rfl, x, hx, ?_⟩ (List.subset_append_right _ _)
    injection hcm with e; injection e

private theorem waits_inv (L₀ : Local ep p) (D : Duty → Prop) : LogDutyInv L₀ D AnyObj (Waits L₀) where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain _ := nofun
  start _ _ h := h
  step {L _ ℓ _} s h := by
    cases s with
    | message o m _ g => exact waits_publish h o g _
    | attestation o a _ _ _ _ _ g => exact fun c hc m hm e => (h c hc m hm e).mono (List.subset_append_left _ _)
    | block o ds B d _ _ _ _ _ g => exact waits_publish (L := declared L d) h (some o) g _
    | envelope e =>
      rw [List.append_nil]
      intro c hc m hm hcm
      rcases List.mem_append.1 hc with hc | hc
      · exact h c hc m hm hcm
      · obtain rfl := List.mem_singleton.1 hc
        injection hcm with e; injection e with e; subst e
        rcases hm with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    | _ => rw [List.append_nil]; exact h
  own {L _ _ _ _} s _ h := by
    cases s with
    | tick t => exact waits_publish h none _ _
    | _ => exact fun c hc m hm e => (h c hc m hm e).mono (List.subset_append_left _ _)

/-- What a duty sends waited for it, or is no vote. -/
private theorem act_sends {L₀ L : Local ep p} {ℓ : List (LogEntry (Family.params L₀))} (h : Waits L₀ L ℓ) (d : Duty) :
    ∀ c ∈ (actLog L d).1.2, ∀ m : Message p.n, Ballot m → c.1 = .data (.ac m) → CastIn (sp := Family.params L₀) (ℓ ++ (actLog L d).2) m := by
  classical
  have inv := waits_inv L₀ fun _ => True
  have drain : ∀ (U : Local ep p) ℓ', Waits L₀ U ℓ' → ∀ c ∈ U.outbox ++ U.forwards.map forwardCandidate, ∀ m : Message p.n, Ballot m → c.1 = .data (.ac m) → CastIn (sp := Family.params L₀) ℓ' m := by
    intro U ℓ' hU c hc m hm hcm
    obtain ⟨c1, cs⟩ := c
    dsimp only at hcm
    subst hcm
    exact hU _ (mem_outbox_of_mem_drain hc) m hm rfl
  cases d with
  | retry => exact drain _ _ (inv.retry _ h)
  | receive t =>
    exact drain _ _ (foldLog_ind (I := Waits L₀) (fun (u : Local ep p) (x : Wire.Object p.n × List (Wire.Item p.n × Nat)) => processLog u x.1 x.2 (.duty (.receive t))) L.inbox
      (fun _ _ x _ hU => inv.process hU _ fun _ _ => trivial) (L := { L with time := t, inbox := [] }) h)
  | tick t => exact drain _ _ (inv.own (.tick L t) trivial h)
  | release => exact drain _ _ ((List.append_nil ℓ).symm ▸ inv.release h)
  | propose s | offer s | attest =>
    intro c hc m hm hcm
    exfalso
    rw [actLog_state] at hc
    unfold Family.act at hc
    dsimp only at hc
    (repeat' split at hc) <;> simp only [List.not_mem_nil, List.mem_singleton] at hc <;> subst hc <;> (cases hcm; try (rcases hm with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))

variable {V : Type} [Fintype V]

theorem sent_ind {E : Env V} (ρ : Model.Run (epbsFamily ep) E) (y : V) (nd₀ : EngineNode ep E) :
    EventInd ρ y (fun _ => True) nd₀ fun nd R ℓ cs => Waits nd₀.st nd.st ℓ ∧
      ∀ o ∈ R ++ cs, ∀ m : Message (Model.pubOf E).n, Ballot m → o.msg = .data (.ac m) → CastIn (sp := Family.params nd₀.st) ℓ m := by
  have ind : EventInd ρ y (fun _ => True) nd₀ fun nd _ ℓ _ => Waits nd₀.st nd.st ℓ := (waits_inv nd₀.st _).eventInd ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)
  constructor
  · intro nd R ℓ c cs d h
    refine ⟨ind.record nd R ℓ c cs d h.1, fun o ho m hm e => (h.2 o ?_ m hm e).mono (List.subset_append_left _ _)⟩
    rwa [List.append_assoc] at ho
  · exact fun nd R ℓ c cs hc h => ⟨h.1, fun o ho => h.2 o ((List.mem_append.1 ho).elim (List.mem_append_left _) fun ho => List.mem_append_right _ (List.mem_cons_of_mem _ ho))⟩
  · intro nd R ℓ d hd h
    refine ⟨ind.act nd R ℓ d hd h.1, fun o ho m hm e => ?_⟩
    rcases List.mem_append.1 ho with ho | ho
    · exact (h.2 o (List.mem_append_left _ ho) m hm e).mono (List.subset_append_left _ _)
    · obtain ⟨c, cs, hc, -, -, rfl⟩ := ρ.mem_signedMsgs.1 (Eq.mp (congrArg (o ∈ ·) (ρ.signedCandidate_withRole y d (actLog nd.st d).1.2)) ho)
      exact act_sends h.1 d _ hc m hm e
  · intro nd R ℓ t h
    refine ⟨h.1, fun o ho m hm e => ?_⟩
    rcases List.mem_append.1 ho with ho | ho
    · exact h.2 o (List.mem_append_left _ ho) m hm e
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ho
      change c ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hc
      split at hc
      · cases hc
      · obtain rfl := List.mem_singleton.1 hc; cases e

variable [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A vote that a node sends was cast in the same event.** -/
theorem released_cast (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} {t : Time} (hs : r.2.SendsAt y k t) {o} (ho : o ∈ r.2.releasesAt k)
    {m : Message (Fintype.card V)} (hm : Ballot m) (e : o.msg = .data (.ac m)) : CastIn (sp := Family.params (Reads.atCut r y k)) (eventLog r y k) m := by
  have ind := sent_ind r.2 y (r.2.stateBefore k y)
  have start : ∀ L : Local ep (Model.pubOf r.1), L.outbox = [] → Waits (Reads.atCut r y k) L [] := fun L h c hc => by rw [h] at hc; cases hc
  have hout : (Reads.atCut r y k).outbox = [] := outbox_nil_atCut r hv y k
  have key := next_cut_released (r := r) (y := y) (k := k) (I := fun _ R ℓ => ∀ o ∈ R, ∀ m : Message (Fintype.card V), Ballot m → o.msg = .data (.ac m) → CastIn (sp := Family.params (Reads.atCut r y k)) ℓ m)
    nofun (fun t he => by
      by_cases hw : r.1.awake y t = true
      · have := (ind.tick hw (fun _ _ => trivial) ⟨start _ hout, nofun⟩).2
        rwa [List.append_nil] at this
      · dsimp only
        rw [tickLog_of_asleep hw]; exact nofun)
    (fun o t he => by
      have := (ind.deliver (o := o) (t := t) (fun _ _ => trivial) ⟨start _ hout, nofun⟩).2
      rwa [List.append_nil] at this) (fun t he => nofun)
  obtain ⟨R, h, hR⟩ := key
  exact h o (hR t hs ▸ ho) m hm e
end Sent

/-! ## One vote in a slot -/

private theorem short {α : Type} {L : List α} (h : L.length ≤ 1) {x y : α} (hx : x ∈ L) (hy : y ∈ L) : x = y := by
  match L, h with
  | [], _ => cases hx
  | [z], _ => rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]

/-- **A role**: what a node notes when it votes in it, and which messages are its votes. -/
structure Office (n : Nat) where
  noted : State n → Int
  votes : Message n → Prop

/-- What a log of calls at time `t` does in a role: it casts at most one vote, only if none was noted for the slot, and then this is noted. -/
structure Once {sp : Goldilocks.AC.ACParams} (O : Office sp.n) (k : Fin sp.n) (t : Time) (A : State sp.n) (ℓ : List (LogEntry sp)) (A' : State sp.n) : Prop where
  grows : O.noted A' = O.noted A ∨ O.noted A' = (sp.slot t : Int)
  casts : ∀ m, O.votes m → CastIn ℓ m → O.noted A ≠ (sp.slot t : Int) ∧ O.noted A' = (sp.slot t : Int)
  one : ∀ m m', O.votes m → O.votes m' → CastIn ℓ m → CastIn ℓ m' → m = m'

namespace Once
variable {sp : Goldilocks.AC.ACParams} {O : Office sp.n} {k : Fin sp.n} {t : Time} {A A' A'' : State sp.n} {ℓ ℓ' : List (LogEntry sp)}

theorem not_nil {m : Message sp.n} : ¬ CastIn (sp := sp) [] m := fun ⟨_, h, _⟩ => List.not_mem_nil h

theorem quiet (h : O.noted A' = O.noted A) (hℓ : ∀ m, ¬ CastIn ℓ m) : Once O k t A ℓ A' := ⟨.inl h, fun m _ h => (hℓ m h).elim, fun m _ _ _ h => (hℓ m h).elim⟩

theorem append (h : Once O k t A ℓ A') (h' : Once O k t A' ℓ' A'') : Once O k t A (ℓ ++ ℓ') A'' := by
  refine ⟨?_, fun m hm hc => ?_, fun m m' hm hm' hc hc' => ?_⟩
  · rcases h'.grows with e | e
    · rw [e]; exact h.grows
    · exact .inr e
  · rcases castIn_append.1 hc with hc | hc
    · obtain ⟨a, b⟩ := h.casts m hm hc
      exact ⟨a, h'.grows.elim (fun e => e.trans b) id⟩
    · obtain ⟨a, b⟩ := h'.casts m hm hc
      exact ⟨fun e => a (h.grows.elim (fun e' => e'.trans e) id), b⟩
  · rcases castIn_append.1 hc with hc | hc <;> rcases castIn_append.1 hc' with hc' | hc'
    · exact h.one m m' hm hm' hc hc'
    · exact ((h'.casts m' hm' hc').1 (h.casts m hm hc).2).elim
    · exact ((h'.casts m hm hc).1 (h.casts m' hm' hc').2).elim
    · exact h'.one m m' hm hm' hc hc'
end Once

/-- HEAD votes. -/
@[expose] def heads (n : Nat) : Office n := ⟨State.voted, fun m => ∃ v, m = .head v⟩
/-- Votes of the payload committee. -/
@[expose] def samples (n : Nat) : Office n := ⟨State.sampledSlot, fun m => ∃ v, m = .ptc v⟩

/-- **When a node with state `A` can cast this vote.** -/
@[expose] def MayCast {sp : Goldilocks.AC.ACParams} (k : Fin sp.n) (t : Time) (A : State sp.n) : Message sp.n → Prop
  | .head v => v.signer = k ∧ v.slot = sp.slot t ∧ A.mayHead v.slot = true ∧ t ≤ sp.ts v.slot + sp.Δ ∧ AC.joined sp A t
  | .ptc v => v.signer = k ∧ v.slot = sp.slot t ∧ A.mayPtc v.slot = true ∧ t = sp.ts v.slot + 2 * sp.Δ ∧ AC.joined sp A t
  | _ => False

/-- **What a log of calls casts**, in both roles. -/
structure Votes {sp : Goldilocks.AC.ACParams} (k : Fin sp.n) (t : Time) (A : State sp.n) (ℓ : List (LogEntry sp)) (A' : State sp.n) : Prop where
  head : Once (heads sp.n) k t A ℓ A'
  ptc : Once (samples sp.n) k t A ℓ A'
  own : ∀ m, CastIn ℓ m → MayCast k t A m
  /-- It notes a vote only if it is up for long enough. -/
  up : ∀ e ∈ ℓ, (e.acPost : State sp.n).voted ≠ (e.acPre : State sp.n).voted → AC.joined sp A t

/-- Between restarts, the seats of a node and the time since when it is up stay. -/
structure Both {sp : Goldilocks.AC.ACParams} (k : Fin sp.n) (t : Time) (A : State sp.n) (ℓ : List (LogEntry sp)) (A' : State sp.n) : Prop extends Votes k t A ℓ A' where
  same : (A'.mayHead, A'.mayPtc, A'.restartTime) = (A.mayHead, A.mayPtc, A.restartTime)

private theorem MayCast.congr {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} {t : Time} {A A' : State sp.n} (h : (A'.mayHead, A'.mayPtc, A'.restartTime) = (A.mayHead, A.mayPtc, A.restartTime)) {m} (hm : MayCast k t A' m) : MayCast k t A m := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hj : AC.joined sp A' t → AC.joined sp A t := by unfold AC.joined; rw [h3]; exact id
  cases m with
  | head v => exact ⟨hm.1, hm.2.1, h1 ▸ hm.2.2.1, hm.2.2.2.1, hj hm.2.2.2.2⟩
  | ptc v => exact ⟨hm.1, hm.2.1, h2 ▸ hm.2.2.1, hm.2.2.2.1, hj hm.2.2.2.2⟩
  | _ => exact hm

namespace Both
variable {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} {t : Time} {A A' A'' : State sp.n} {ℓ ℓ' : List (LogEntry sp)}

theorem quiet (h : (A'.voted, A'.sampledSlot, A'.mayHead, A'.mayPtc, A'.restartTime) = (A.voted, A.sampledSlot, A.mayHead, A.mayPtc, A.restartTime)) (hℓ : ∀ m, ¬ CastIn ℓ m)
    (he : ∀ e ∈ ℓ, (e.acPost : State sp.n).voted = (e.acPre : State sp.n).voted) : Both k t A ℓ A' := by
  simp only [Prod.mk.injEq] at h
  exact ⟨⟨.quiet h.1 hℓ, .quiet h.2.1 hℓ, fun m h => (hℓ m h).elim, fun e h h' => (h' (he e h)).elim⟩, by simp only [h]⟩

theorem append (h : Both k t A ℓ A') (h' : Both k t A' ℓ' A'') : Both k t A (ℓ ++ ℓ') A'' :=
  ⟨⟨h.head.append h'.head, h.ptc.append h'.ptc, fun m hm => (castIn_append.1 hm).elim (h.own m) fun hm => (h'.own m hm).congr h.same, fun e he hn => (List.mem_append.1 he).elim (h.up e · hn) fun he => by
    have := h'.up e he hn
    have e3 : A'.restartTime = A.restartTime := congrArg (fun x => x.2.2) h.same
    unfold AC.joined at this ⊢
    rwa [e3] at this⟩, h'.same.trans h.same⟩

private theorem taking_same (A : State sp.n) (t : Time) (c : (epbsAC sp).Call) : ((taking A t c).mayHead, (taking A t c).mayPtc, (taking A t c).restartTime) = (A.mayHead, A.mayPtc, A.restartTime) := by
  classical
  cases c with
  | message m =>
    obtain ⟨hs, ps, os, es, pl, e, -⟩ := AC.receive_eq sp (eraseState A) t m
    change ((AC.receive sp (eraseState A) t m).mayHead, _, _) = _
    unfold taking
    dsimp only
    rw [e]; rfl
  | block B => unfold taking; dsimp only; split <;> rfl
  | _ => rfl

/-- One call. -/
theorem call (g) (N : Goldilocks.NodeState (epbsAC sp)) (c : (epbsAC sp).Call) (hr : c ≠ .restart) :
    Both k t N.ac [acEntry g k N t c] (Goldilocks.Node.acCall k N t c).1.ac := by
  have h := step_casts k N.ac (Goldilocks.Node.frame N) t c
  change Both k t N.ac [acEntry g k N t c] ((epbsAC sp).step k N.ac (Goldilocks.Node.frame N) t c).1
  have key : ∀ m, CastIn [acEntry g k N t c] m → ∃ e ∈ ((epbsAC sp).step k N.ac (Goldilocks.Node.frame N) t c).2, e.msg = m := by
    rintro m ⟨e, he, a, ha, x, hx, hm⟩
    obtain rfl := List.mem_singleton.1 he
    cases ha
    exact ⟨x, hx, hm⟩
  have one : ∀ m m', CastIn [acEntry g k N t c] m → CastIn [acEntry g k N t c] m' → m = m' := by
    intro m m' hm hm'
    obtain ⟨e, he, rfl⟩ := key m hm
    obtain ⟨e', he', rfl⟩ := key m' hm'
    rw [short h.one he he']
  refine ⟨⟨⟨h.voted, fun m hm hc => ?_, fun m m' _ _ => one m m'⟩, ⟨h.sampled, fun m hm hc => ?_, fun m m' _ _ => one m m'⟩, fun m hc => ?_, fun e he hn => ?_⟩, ?_⟩
  · obtain ⟨v, rfl⟩ := hm
    obtain ⟨e, he, e1⟩ := key _ hc
    rcases h.casts e he with ⟨w, e2, hw⟩ | ⟨w, e2, hw⟩
    · exact ⟨hw.new, hw.noted⟩
    · rw [e1] at e2; cases e2
  · obtain ⟨v, rfl⟩ := hm
    obtain ⟨e, he, e1⟩ := key _ hc
    rcases h.casts e he with ⟨w, e2, hw⟩ | ⟨w, e2, hw⟩
    · rw [e1] at e2; cases e2
    · exact ⟨hw.new, hw.noted⟩
  · obtain ⟨e, he, e1⟩ := key _ hc
    rcases h.casts e he with ⟨w, e2, hw⟩ | ⟨w, e2, hw⟩
    · obtain rfl := e1.symm.trans e2
      exact ⟨hw.signer, hw.slot, hw.slot ▸ hw.may, hw.slot ▸ hw.time, hw.joined⟩
    · obtain rfl := e1.symm.trans e2
      exact ⟨hw.signer, hw.slot, hw.slot ▸ hw.may, hw.slot ▸ hw.time, hw.joined⟩
  · obtain rfl := List.mem_singleton.1 he
    exact h.up hn
  · have o := step_votes k (A := N.ac) (Goldilocks.Node.frame N) t c hr
    rw [← taking_same N.ac t c, o.may.1, o.may.2, o.since]
end Both

section
variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n} {k : Fin p.n} {t : Time} {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))}

private theorem silent {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} (h : ∀ a, e.cut ≠ .ac a) (m) : ¬ CastIn [e] m := by
  rintro ⟨e', he, a, ha, -⟩
  obtain rfl := List.mem_singleton.1 he
  exact h a ha

theorem Move.casts {may : (epbsAC (clock ep p hn)).Call → Prop} (hr : ¬ may .restart) (s : Move may k t N ℓ N') : Both (sp := clock ep p hn) k t N.ac ℓ N'.ac := by
  cases s with
  | quiet A hA =>
    obtain ⟨i, x, rfl⟩ := hA
    exact .quiet rfl (fun m h => Once.not_nil h) fun _ h => (List.not_mem_nil h).elim
  | record | attestation | refused => exact .quiet rfl (silent nofun) fun e he => by obtain rfl := List.mem_singleton.1 he; rfl
  | block g B fg hB hs hf =>
    exact Both.append (ℓ := [_]) (A' := listed N.ac B) (.quiet rfl (silent nofun) fun e he => by obtain rfl := List.mem_singleton.1 he; rfl) (.call (sp := clock ep p hn) g { N with ac := listed N.ac B, fg := fg } (.block B) nofun)
  | call g c hb hc => exact .call (sp := clock ep p hn) g N c fun e => hr (e ▸ hc)

theorem Path.casts {may : (epbsAC (clock ep p hn)).Call → Prop} (hr : ¬ may .restart) (s : Path may k t N ℓ N') : Both (sp := clock ep p hn) k t N.ac ℓ N'.ac := by
  induction s with
  | refl => exact .quiet rfl (fun m h => Once.not_nil h) fun _ h => (List.not_mem_nil h).elim
  | tail _ s ih => exact ih.append (s.casts hr)
end

/-! ## In a run -/

section Run
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The parameters of the run, for a node. -/
abbrev paramsOf (r : (epbsSystem ep V).Run) (y : V) : Goldilocks.AC.ACParams := clock ep (Model.pubOf r.1) (card_pos y)

/-- **What an event does.** -/
theorem event_casts (hv : (epbsSystem ep V).Valid r) (y : V) (k : Nat) :
    Votes (sp := paramsOf r y) (r.2.ownKey y) (evtTime r k) (Reads.atCut r y k).node.ac (eventLog r y k) (Reads.atCut r y (k + 1)).node.ac := by
  by_cases hy : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = y
  · obtain ⟨ev, he, hy⟩ := hy
    have ht := evtTime_of_getElem he
    have p := event_path hv y he hy
    cases ev with
    | tick w t =>
      obtain rfl : evtTime r k = t := ht
      obtain ⟨x, ℓ, e, p⟩ := p
      rw [e]
      have h1 : Both (sp := paramsOf r y) (r.2.ownKey y) (evtTime r k) (Reads.atCut r y k).node.ac [] (withInput (Reads.atCut r y k).node x).ac := .quiet rfl (fun m h => Once.not_nil h) fun _ h => (List.not_mem_nil h).elim
      exact (h1.append (.call (sp := paramsOf r y) (.duty (.tick (evtTime r k))) (withInput (Reads.atCut r y k).node x) .tick nofun)).append (p.casts fun h => h.1 rfl) |>.toVotes
    | deliver w o t =>
      obtain rfl : evtTime r k = t := ht
      exact (p.casts fun h => h.1 rfl).toVotes
    | restart w t =>
      obtain rfl : evtTime r k = t := ht
      obtain ⟨e, e'⟩ := p
      rw [e]
      have hℓ : ∀ m, ¬ CastIn (sp := paramsOf r y) [acEntry .restart (r.2.ownKey y) (Reads.atCut r y k).node (evtTime r k) .restart] m := by
        rintro m ⟨e, he, a, ha, x, hx, -⟩
        obtain rfl := List.mem_singleton.1 he
        cases ha; cases hx
      have hv : (Reads.atCut r y (k + 1)).node.ac.voted = (Reads.atCut r y k).node.ac.voted := (congrArg (fun M : NodeSt ep (Model.pubOf r.1) (card_pos y) => M.ac.voted) e').trans rfl
      have hs : (Reads.atCut r y (k + 1)).node.ac.sampledSlot = (Reads.atCut r y k).node.ac.sampledSlot := (congrArg (fun M : NodeSt ep (Model.pubOf r.1) (card_pos y) => M.ac.sampledSlot) e').trans rfl
      exact ⟨.quiet hv hℓ, .quiet hs hℓ, fun m h => (hℓ m h).elim, fun e he hn => (hn (by obtain rfl := List.mem_singleton.1 he; rfl)).elim⟩
  · have e := event_other (r := r) (y := y) (i := k) fun ev he h => hy ⟨ev, he, h⟩
    rw [e.1, e.2]
    exact (Both.quiet rfl (fun m h => Once.not_nil h) fun _ h => (List.not_mem_nil h).elim).toVotes

private theorem noted_facts (hv : (epbsSystem ep V).Valid r) (y : V) (O : Office (paramsOf r y).n)
    (h : ∀ k, Once (sp := paramsOf r y) O (r.2.ownKey y) (evtTime r k) (Reads.atCut r y k).node.ac (eventLog r y k) (Reads.atCut r y (k + 1)).node.ac)
    (h0 : O.noted (Reads.atCut r y 0).node.ac ≤ 0) {k : Nat} (hk : k < r.2.events.length) :
    ∀ i ≤ k, O.noted (Reads.atCut r y i).node.ac ≤ ((paramsOf r y).slot (evtTime r k) : Int) ∧
      ∀ j < i, ((paramsOf r y).slot (evtTime r j) : Int) = O.noted (Reads.atCut r y (j + 1)).node.ac → ((paramsOf r y).slot (evtTime r j) : Int) ≤ O.noted (Reads.atCut r y i).node.ac := by
  have mono : ∀ {a b}, a ≤ b → b < r.2.events.length → ((paramsOf r y).slot (evtTime r a) : Int) ≤ (paramsOf r y).slot (evtTime r b) := fun {a b} hab hb =>
    Int.ofNat_le.2 (ProtocolBlocks.slot_mono (paramsOf r y) (Family.cutTime_succ_mem hv (hab.trans_lt hb)).1 (evtTime_mono hv hab hb))
  -- the bound holds for each later event
  have bound : ∀ i, ∀ l, i ≤ l → l < r.2.events.length → O.noted (Reads.atCut r y i).node.ac ≤ ((paramsOf r y).slot (evtTime r l) : Int) := by
    intro i
    induction i with
    | zero => exact fun l _ _ => h0.trans (Int.natCast_nonneg _)
    | succ i ih =>
      intro l hl hl'
      rcases (h i).grows with e | e
      · rw [e]; exact ih l (Nat.le_of_succ_le hl) hl'
      · rw [e]; exact mono (Nat.le_of_succ_le hl) hl'
  refine fun i hi => ⟨bound i k hi hk, ?_⟩
  induction i with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ i ih =>
    intro j hj e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · refine (ih (Nat.le_of_succ_le hi) j hj e).trans ?_
      rcases (h i).grows with e | e
      · exact e.ge
      · rw [e]; exact bound i i le_rfl (by omega)
    · exact e.le

private theorem one_of (hv : (epbsSystem ep V).Valid r) (y : V) (O : Office (paramsOf r y).n)
    (h : ∀ k, Once (sp := paramsOf r y) O (r.2.ownKey y) (evtTime r k) (Reads.atCut r y k).node.ac (eventLog r y k) (Reads.atCut r y (k + 1)).node.ac)
    (h0 : O.noted (Reads.atCut r y 0).node.ac ≤ 0) {k k' : Nat} (hk : k < r.2.events.length) (hk' : k' < r.2.events.length) {m m' : Message (paramsOf r y).n} (hm : O.votes m) (hm' : O.votes m')
    (hc : CastIn (sp := paramsOf r y) (eventLog r y k) m) (hc' : CastIn (sp := paramsOf r y) (eventLog r y k') m') (hs : (paramsOf r y).slot (evtTime r k) = (paramsOf r y).slot (evtTime r k')) : k = k' ∧ m = m' := by
  have no : ∀ {k k' m m'}, k < k' → k' < r.2.events.length → O.votes m → O.votes m' → CastIn (sp := paramsOf r y) (eventLog r y k) m → CastIn (sp := paramsOf r y) (eventLog r y k') m' → (paramsOf r y).slot (evtTime r k) = (paramsOf r y).slot (evtTime r k') → False := by
    intro k k' m m' hlt hk' hm hm' hc hc' hs
    obtain ⟨a, b⟩ := noted_facts hv y O h h0 hk' k' le_rfl
    have c := b k hlt ((h k).casts m hm hc).2.symm
    rw [hs] at c
    exact ((h k').casts m' hm' hc').1 (le_antisymm a c)
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · exact (no hlt hk' hm hm' hc hc' hs).elim
  · exact ⟨rfl, (h k).one m m' hm hm' hc hc'⟩
  · exact (no hlt hk hm' hm hc' hc hs.symm).elim

/-- An event with a cast vote is one of the run. -/
theorem castIn_lt {y : V} {k : Nat} {m : Message (paramsOf r y).n} (h : CastIn (sp := paramsOf r y) (eventLog r y k) m) : k < r.2.events.length := by
  by_contra hk
  rw [(event_other (r := r) (y := y) (i := k) fun ev he => absurd (List.getElem?_eq_some_iff.1 he).1 hk).1] at h
  exact Once.not_nil h

/-- **A node casts at most one HEAD vote for each slot.** -/
theorem one_head (hv : (epbsSystem ep V).Valid r) {y : V} {k k' : Nat} {v v' : HeadVote (paramsOf r y).n} (hc : CastIn (sp := paramsOf r y) (eventLog r y k) (.head v)) (hc' : CastIn (sp := paramsOf r y) (eventLog r y k') (.head v'))
    (hs : v.slot = v'.slot) : k = k' ∧ v = v' := by
  have own : ∀ {k v}, CastIn (sp := paramsOf r y) (eventLog r y k) (.head v) → v.slot = (paramsOf r y).slot (evtTime r k) := fun {k v} h => by
    exact ((event_casts hv y k).own _ h).2.1
  have := one_of hv y (heads _) (fun k => (event_casts hv y k).head) (by change (-1 : Int) ≤ 0; decide) (castIn_lt hc) (castIn_lt hc') ⟨v, rfl⟩ ⟨v', rfl⟩ hc hc' (by rw [← own hc, ← own hc', hs])
  exact ⟨this.1, by injection this.2⟩

/-- **And at most one vote of the payload committee.** -/
theorem one_ptc (hv : (epbsSystem ep V).Valid r) {y : V} {k k' : Nat} {v v' : PtcVote (paramsOf r y).n} (hc : CastIn (sp := paramsOf r y) (eventLog r y k) (.ptc v)) (hc' : CastIn (sp := paramsOf r y) (eventLog r y k') (.ptc v'))
    (hs : v.slot = v'.slot) : k = k' ∧ v = v' := by
  have own : ∀ {k v}, CastIn (sp := paramsOf r y) (eventLog r y k) (.ptc v) → v.slot = (paramsOf r y).slot (evtTime r k) := fun {k v} h => by
    exact ((event_casts hv y k).own _ h).2.1
  have := one_of hv y (samples _) (fun k => (event_casts hv y k).ptc) (by change (-1 : Int) ≤ 0; decide) (castIn_lt hc) (castIn_lt hc') ⟨v, rfl⟩ ⟨v', rfl⟩ hc hc' (by rw [← own hc, ← own hc', hs])
  exact ⟨this.1, by injection this.2⟩
end Run

end Consensus.Layers.Slots.EpbsRun
end
