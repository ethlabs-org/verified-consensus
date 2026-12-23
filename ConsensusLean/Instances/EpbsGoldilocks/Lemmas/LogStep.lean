module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd

public section

/-! # What handling can do to the seen objects and the call log

Each step of a node either leaves its `seen` list alone (`LogStep.own`) or marks one new object as
seen (`LogStep.take`), and then the log says what became of it (`Handled`). A property of the state
and the log that both kinds of step keep holds from cut to cut (`logStep_next`), whatever the
handlers do in between. -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-! ## The entries of the call log -/

/-- The entry of the AC call `c` of `k` at time `t`. -/
noncomputable abbrev acEntry {sp : Goldilocks.AC.ACParams} (g : Origin sp.n) (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (c : (epbsAC sp).Call) : LogEntry sp :=
  ⟨g, (Goldilocks.Node.acCall k st t c).2, st.ac, (Goldilocks.Node.acCall k st t c).1.ac⟩

/-- **What a node can log** at the times `T` when it handles objects and runs the duties `D`. -/
inductive CallEntry {sp : Goldilocks.AC.ACParams} (T : Time → Prop) (D : Duty → Prop) :
    LogEntry sp → Prop
  | message (g k st t m) (ht : T t) (hm : (∀ v, m = .head v → v.slot ≤ sp.slot t) ∧
      ∀ v, m = .ptc v → v.slot ≤ sp.slot t) : CallEntry T D (acEntry g k st t (.message m))
  | block (g k st t B) (ht : T t) (hB : B.slot ≤ sp.slot t) :
      CallEntry T D (acEntry g k st t (.block B))
  | tick (k st t) (ht : T t) (hd : D (.tick t)) :
      CallEntry T D (acEntry (.duty (.tick t)) k st t .tick)
  | proposal (k st t s) (ht : T t) (hd : D (.propose s)) :
      CallEntry T D (acEntry (.duty (.propose s)) k st t .proposal)
  | toFG (k st t) (ht : T t) (hd : D .attest) :
      CallEntry T D (acEntry (.duty .attest) k st t .toFG)
  | fgBlock (g A t B acc) (ht : T t) (hB : B.slot ≤ sp.slot t) :
      CallEntry T D ⟨g, .fg (.block B acc), A, A⟩
  | attestation (g A a) : CallEntry T D ⟨g, .fg (.attestation a), A, A⟩
  | attest (A B a) (hd : D .attest) : CallEntry T D ⟨.duty .attest, .fg (.attest B a), A, A⟩

private theorem callEntry_block {T : Time → Prop} {D : Duty → Prop} (S : Local ep p) (g)
    (B : Beacon p.n) (hs : ¬ (params S).slot S.time < B.slot) (ht : T S.time) :
    ∀ e ∈ entries S g (Goldilocks.Node.onBlock S.key S.node S.time B), CallEntry T D e := by
  have hB := Nat.le_of_not_lt hs
  have h (acc) : CallEntry T D
      (⟨g, .fg (.block B acc), S.node.ac, S.node.ac⟩ : LogEntry (params S)) :=
    .fgBlock g S.node.ac S.time B acc ht hB
  rcases onBlock_cases hs with ⟨_, he⟩ | ⟨fg, _, he⟩ <;> rw [he] <;> intro e hm
  · rcases List.mem_singleton.mp hm with rfl
    exact h false
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact h true
    · rcases List.mem_singleton.mp hm with rfl
      exact .block g S.key {S.node with fg := fg} S.time B ht hB

private theorem callEntry_message {T : Time → Prop} {D : Duty → Prop} (S : Local ep p) (g)
    (m : Message p.n) (ht : T S.time) (hm : (∀ v, m = .head v → v.slot ≤ (params S).slot S.time) ∧
      ∀ v, m = .ptc v → v.slot ≤ (params S).slot S.time) :
    ∀ e ∈ entries S g (Goldilocks.Node.onMessage S.key S.node S.time m), CallEntry T D e := by
  intro e he
  rcases List.mem_singleton.mp he with rfl
  exact .message g S.key S.node S.time m ht hm

theorem callEntry_inv {T : Time → Prop} {D : Duty → Prop}
    (hT : ∀ u, D (.tick u) ∨ D (.receive u) → T u) (L₀ : Local ep p) :
    LogDutyInv L₀ D AnyObj fun L ℓ => T L.time ∧ ∀ e ∈ ℓ, CallEntry T D e where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h
  start t hd h := ⟨hT t (.inr hd), h.2⟩
  step {L _ _ _} s h := by
    refine ⟨by cases s <;> exact h.1, fun e he => (List.mem_append.mp he).elim (h.2 e) ?_⟩
    have ht := h.1
    clear h he
    revert e
    cases s with
    | message o m _ hm _ _ hf g =>
      refine callEntry_message L g m ht ⟨?_, ?_⟩ <;> rintro v rfl <;>
        exact Nat.le_of_not_lt fun h => hf (by simp [futureSlot, hm, h])
    | attestation o a _ _ _ _ _ g =>
      intro e he
      rcases List.mem_singleton.mp he with rfl
      exact .attestation g L.node.ac a
    | block o ds B d _ _ _ _ hs g => exact callEntry_block (declared L d) g B hs ht
    | _ => exact nofun
  own {L _ _ _ _} s hd h := by
    refine ⟨by cases s <;> exact h.1, fun e he => (List.mem_append.mp he).elim (h.2 e) ?_⟩
    have ht := h.1
    clear h he
    revert e
    cases s with
    | offer => exact nofun
    | _ =>
      intro e he
      rcases List.mem_singleton.mp he with rfl
      first
        | exact .tick L.key L.node _ (hT _ (.inl hd)) hd
        | exact .proposal L.key L.node L.time _ ht hd
        | exact .toFG L.key L.node L.time ht hd
        | exact .attest L.node.ac _ _ hd

/-! ## A newly seen object is handled -/

/-- What became of a newly seen object is in the log `ℓ`: a bare authentic message has its message
call, and a bare, well-formed, signed attestation has its attestation call. -/
structure Handled {sp : Goldilocks.AC.ACParams} (o : Object sp.n) (ℓ : List (LogEntry sp)) :
    Prop where
  message : ∀ m, o.msg = .data (.ac m) → authentic o m → o.carried = [] →
    ∃ e ∈ ℓ, ∃ c, e.cut = .ac c ∧ c.call = .message m
  attestation : ∀ a, o.msg = .data (.fg a) → o.auth = .signed a.val .fg → a.WellFormed →
    o.carried = [] → ∃ e ∈ ℓ, e.cut = .fg (.attestation a)

theorem Handled.mono {sp : Goldilocks.AC.ACParams} {o : Object sp.n} {ℓ ℓ' : List (LogEntry sp)}
    (h : Handled o ℓ) (hs : ℓ ⊆ ℓ') : Handled o ℓ' :=
  ⟨fun m h₁ h₂ h₃ => let ⟨e, he, x⟩ := h.message m h₁ h₂ h₃; ⟨e, hs he, x⟩,
    fun a h₁ h₂ h₃ h₄ => let ⟨e, he, x⟩ := h.attestation a h₁ h₂ h₃ h₄; ⟨e, hs he, x⟩⟩

/-- One step of a node, with the calls it logs. -/
inductive LogStep (L : Local ep p) : Local ep p → List (LogEntry (params L)) → Prop
  | own {U ℓ} (hs : U.seen = L.seen) : LogStep L U ℓ
  | take {U ℓ} (o : Object p.n) (hs : U.seen = o :: L.seen)
      (h : Handled (sp := params L) o ℓ) : LogStep L U ℓ

theorem ingestLog_step (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (g : Origin p.n) : LogStep L (ingestLog L o ds g).1 (ingestLog L o ds g).2 := by
  refine ingestLog_cases (fun _ => .own rfl) (fun _ _ _ _ => .own rfl) (fun h _ => .take o rfl
    ⟨fun m hm ha hc => (h.message m hm ha hc).elim,
      fun a hm hs hw hc => (h.attestation a hm hs hw hc).elim⟩) ?_ ?_ ?_
  · intro _ m hm _ _ r
    refine .take o rfl ⟨fun m' h _ _ => ?_, fun a h => by cases hm.symm.trans h⟩
    cases hm.symm.trans h
    exact ⟨_, List.mem_singleton_self _, _, rfl, rfl⟩
  · intro _ a ha _ _ _ r
    refine .take o rfl ⟨fun m h => (by cases ha.symm.trans h), fun a' h _ _ _ => ?_⟩
    cases ha.symm.trans h
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  · intro _ B d hc S _ r c v
    obtain ⟨i, _, _, _, hi, -⟩ := hc
    exact .take o rfl ⟨fun m h => (by cases hi.symm.trans h), fun a h => (by cases hi.symm.trans h)⟩

theorem release_seen (L : Local ep p) : (release L).seen = L.seen := by
  unfold release
  dsimp only
  split <;> rfl

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **From cut to cut.** A property of the state and the calls since cut `k` that every `LogStep`
keeps holds at the next cut with the event's log. -/
theorem logStep_next {r : (epbsSystem ep V).Run} {y : V} {k : Nat}
    {I : Local ep (Model.pubOf r.1) → List (LogEntry (params (Reads.atCut r y k))) → Prop}
    (step : ∀ L ℓ U ℓ', LogStep L U ℓ' → I L ℓ → I U (ℓ ++ ℓ')) (h : I (Reads.atCut r y k) []) :
    I (Reads.atCut r y (k + 1)) (eventLog r y k) := by
  classical
  have quiet {L U : Local ep (Model.pubOf r.1)} {ℓ} (hs : U.seen = L.seen) (hI : I L ℓ) :
      I U ℓ := by
    simpa only [List.append_nil] using step L ℓ U [] (.own hs) hI
  have hS : Steps (Reads.atCut r y k) (fun _ _ => True) I :=
    { note := fun _ _ _ _ => quiet rfl
      ingest := fun L ℓ o ds g _ hI => step L ℓ _ _ (ingestLog_step L o ds g) hI
      release := fun L _ => quiet (release_seen L)
      pop := fun _ _ _ => quiet rfl
      take := fun _ _ _ => quiet rfl
      drain := fun _ _ => quiet rfl
      own := fun L ℓ d h₁ h₂ hI => step L ℓ _ _ (.own (by
        cases d with
        | receive t => exact (h₁ t rfl).elim
        | retry => exact (h₂ rfl).elim
        | tick t => rfl
        | release => exact release_seen L
        | offer s => simp only [actLog, act]; split <;> rfl
        | propose s => simp only [actLog]; split <;> rfl
        | attest =>
          simp only [actLog]
          split
          · rfl
          split
          · rfl
          split <;> rfl)) hI }
  exact hS.next_cut ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩
    ((digestsOk_iff _ _).mpr fun _ _ _ => trivial) h
    (fun t tx => quiet (L := Reads.atCut r y k)
      (U := (Model.protoOf (epbsFamily ep) r.1).clock (Reads.atCut r y k) t tx) rfl h)
    (fun o => quiet (L := Reads.atCut r y k)
      (U := (Model.protoOf (epbsFamily ep) r.1).process (Reads.atCut r y k) o _) rfl h)
    fun t => by
      have := step _ [] (restartLog r.2 (r.2.stateBefore k y) y t).1.st
        (restartLog r.2 (r.2.stateBefore k y) y t).2 (.own rfl) h
      rwa [List.nil_append] at this

private theorem restart_entry (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    ∀ e ∈ (restartLog r.2 (r.2.stateBefore k y) y (evtTime r k)).2,
      ∃ st, e = acEntry .restart (r.2.ownKey y) st (evtTime r k) .restart :=
  fun _ he => ⟨_, List.mem_singleton.mp he⟩

/-- An event logs calls (`CallEntry`) or one restart. -/
theorem eventLog_entry_any (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    ∀ e ∈ eventLog r y k, CallEntry (fun _ => True) (fun _ => True) e ∨
      ∃ st, e = acEntry .restart (r.2.ownKey y) st (evtTime r k) .restart := by
  refine next_cut_cases (r := r) (I := fun _ ℓ => ∀ e ∈ ℓ, CallEntry (fun _ => True)
    (fun _ => True) e ∨ ∃ st, e = acEntry .restart (r.2.ownKey y) st (evtTime r k) .restart)
    nofun (fun t _ => ?_) (fun o t _ => ?_) fun t he => ?_
  · by_cases hw : r.1.awake y t = true
    · exact fun e he => .inl (((callEntry_inv (fun _ _ => trivial) _).eventInd
        ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)).tick hw (fun _ _ => trivial)
        ⟨trivial, nofun⟩ |>.2 e he)
    · rw [tickLog_of_asleep hw]
      exact nofun
  · exact fun e he => .inl (((callEntry_inv (fun _ _ => trivial) _).eventInd
      ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)).deliver (fun _ _ => trivial)
      ⟨trivial, nofun⟩ |>.2 e he)
  · obtain rfl : evtTime r k = t := evtTime_of_getElem he
    exact fun e he => .inr (restart_entry r y k e he)

/-- **In a valid run every call of an event is made at the time of the event.** -/
theorem eventLog_entry {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (y : V)
    (k : Nat) : ∀ e ∈ eventLog r y k, CallEntry (· = evtTime r k) (DutyAt (evtTime r k)) e ∨
      ∃ st, e = acEntry .restart (r.2.ownKey y) st (evtTime r k) .restart :=
  (callEntry_inv (fun _ h => h.elim (· _ (.inl rfl)) (· _ (.inr rfl)))
    (Reads.atCut r y k)).next_cut_valid hv ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)
    (Q := fun _ ℓ => ∀ e ∈ ℓ, CallEntry (· = evtTime r k) (DutyAt (evtTime r k)) e ∨
      ∃ st, e = acEntry .restart (r.2.ownKey y) st (evtTime r k) .restart)
    (fun h e he => .inl (h.2 e he)) nofun (fun _ => ⟨rfl, nofun⟩) (fun _ => ⟨rfl, nofun⟩)
    (fun _ _ _ _ _ => trivial) fun e he => .inr (restart_entry r y k e he)

/-- **A newly seen object was handled in the event that added it.** -/
theorem handled_of_seen {r : (epbsSystem ep V).Run} {y : V} {k : Nat} {o : Object (Fintype.card V)}
    (h₁ : o ∈ (Reads.atCut r y (k + 1)).seen) (h₀ : o ∉ (Reads.atCut r y k).seen) :
    Handled (sp := params (Reads.atCut r y k)) o (eventLog r y k) := by
  refine logStep_next (I := fun U ℓ => ∀ o ∈ U.seen, o ∉ (Reads.atCut r y k).seen →
    Handled (sp := params (Reads.atCut r y k)) o ℓ) ?_ (fun _ h hn => (hn h).elim) o h₁ h₀
  intro L ℓ U ℓ' hs h x hx hn
  cases hs with
  | own hs => exact (h x (hs ▸ hx) hn).mono (List.subset_append_left _ _)
  | take z hs hz =>
    rcases List.mem_cons.mp (hs ▸ hx) with rfl | hx
    · exact Handled.mono hz (List.subset_append_right _ _)
    · exact (h x hx hn).mono (List.subset_append_left _ _)

end Consensus.EpbsGoldilocks.CallLog

end
