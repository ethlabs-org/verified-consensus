module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Apply
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.HeldSteps
public import ConsensusLean.Lemmas.Model.Candidates
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.EventInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

/-! # ePBS runs: the FG calls of the engine steps

The FG calls of a tick and of a delivery are those of their call logs (`tickCalls`,
`deliverCalls`); a restart makes none. They form an FG chain from the node's `(Σ, Λ)` before the
event to its `(Σ, Λ)` after it (`event_fgChain`): every step of handling and of the node's duties
does (`fgChain_inv`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Goldilocks Model CallLog Consensus.EpbsGoldilocks.Family

/-! ## The FG chain of an event -/

section Steps

variable {ep : EpbsParams} {p : Model.Public} (hn : 0 < p.n)

/-- A step of handling keeps the key and makes its FG calls in order. -/
private theorem fgChain_step {Ok} {L U : Local ep p} {ℓ} (s : LocalStep Ok L U ℓ) :
    U.key = L.key ∧
      FGChain (P := (clock ep p hn).toParams) L.key (fgState hn L) (logCalls ℓ) (fgState hn U) := by
  cases s with
  | message o m _ g => exact ⟨rfl, logCalls_entries L g _ ▸
      onMessage_fgChain (A := epbsAC (params L)) L.key L.node L.time m⟩
  | attestation o a _ _ _ _ _ g => exact ⟨rfl, logCalls_entries L g _ ▸
      onAttestation_fgChain (A := epbsAC (params L)) L.key L.node L.time a⟩
  | block o ds B d _ _ _ _ _ g => exact ⟨rfl, logCalls_entries (declared L d) g _ ▸
      onBlock_fgChain (A := epbsAC (params L)) L.key (declared L d).node L.time B⟩
  | _ => exact ⟨rfl, logCalls_nil ▸ .nil _⟩

/-- So does a step of an own duty: only the recording step of `.attest` calls the FG. -/
private theorem fgChain_own {L U : Local ep p} {d ℓ} (s : OwnStep L U d ℓ) :
    U.key = L.key ∧
      FGChain (P := (clock ep p hn).toParams) L.key (fgState hn L) (logCalls ℓ) (fgState hn U) := by
  cases s with
  | tick | proposal | toFG =>
    exact ⟨rfl, (logCalls_ac L _ _ _).symm ▸ .nil _⟩
  | offer => exact ⟨rfl, logCalls_nil ▸ .nil _⟩
  | record r B h =>
    refine ⟨rfl, (logCalls_fg _ _ _ _).symm ▸ .cons (s₁ := (L.node.fg, r)) ⟨rfl, ?_⟩ (.nil _)⟩
    subst h
    split <;> rename_i h <;> erw [h] <;> exact ⟨rfl, rfl⟩

/-- **Every step of a node makes its logged FG calls, in order**, from the state at `L₀`. -/
private theorem fgChain_inv (L₀ : Local ep p) : LogDutyInv L₀ (fun _ => True) AnyObj fun U ℓ =>
    U.key = L₀.key ∧
      FGChain (P := (clock ep p hn).toParams) L₀.key (fgState hn L₀) (logCalls ℓ)
        (fgState hn U) := by
  exact {
    pending := fun _ _ _ => trivial
    inbox := fun _ _ _ _ _ => trivial
    start := fun _ _ h => h
    drain := fun h => h
    step := fun s h => ⟨(fgChain_step hn s).1.trans h.1, (logCalls_append _ _).symm ▸
      h.2.append (h.1 ▸ (fgChain_step hn s).2)⟩
    own := fun s _ h => ⟨(fgChain_own hn s).1.trans h.1, (logCalls_append _ _).symm ▸
      h.2.append (h.1 ▸ (fgChain_own hn s).2)⟩ }

/-! ### Which steps sign -/

private theorem noAttest_step {Ok} {L U : Local ep p} {ℓ} (s : LocalStep Ok L U ℓ) :
    NoAttest (logCalls ℓ) := by
  refine noAttest_iff.mpr fun src signed hm => ?_
  cases s with
  | message => erw [logCalls_entries] at hm; simp [Node.onMessage, Node.acCall] at hm; cases hm
  | attestation =>
    erw [logCalls_entries] at hm
    simp only [Node.onAttestation, fgCalls_cons_fg, fgCalls_nil] at hm
    cases List.mem_singleton.mp hm
  | block o ds B d _ _ _ _ hs =>
    erw [logCalls_entries] at hm
    rcases onBlock_cases (S := declared L d) hs with ⟨-, he⟩ | ⟨fg, -, he⟩ <;> rw [he] at hm <;>
      simp only [Node.acCall, fgCalls_cons_fg, fgCalls_cons_ac, fgCalls_nil] at hm <;>
      cases List.mem_singleton.mp hm
  | _ => erw [logCalls_nil] at hm; cases hm

/-- Only the duty `.attest` signs, and only `.tick` and `.receive` set the clock. -/
private theorem sign_inv (L₀ : Local ep p) {D : Duty → Prop} {T : Time → Prop}
    (hT : ∀ u, D (.tick u) ∨ D (.receive u) → T u) : LogDutyInv L₀ D AnyObj fun U ℓ =>
      T U.time ∧ (D .attest ∨ NoAttest (logCalls ℓ)) where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h
  start t hd h := ⟨hT t (.inr hd), h.2⟩
  step s h := ⟨by cases s <;> exact h.1,
    h.2.imp_right fun h => (logCalls_append _ _).symm ▸ h.append (noAttest_step s)⟩
  own s hd h := by
    refine ⟨by cases s <;> exact h.1, h.2.elim .inl fun h => ?_⟩
    rw [logCalls_append]
    cases s with
    | tick | proposal | toFG => exact .inr (h.append (logCalls_ac .. ▸ .nil))
    | offer => exact .inr (h.append (logCalls_nil ▸ .nil))
    | record => exact .inl hd

end Steps

variable {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)

/-- The FG calls of a tick of `v` at `t`. -/
noncomputable def tickCalls (nd : Model.Node (Pr ep E)) (v : V) (t : Time) :
    List (Label ep (pubOf E) hn) := logCalls (tickLog rho nd v t).2

/-- The FG calls of a delivery of `o` to `v` at `t`. -/
noncomputable def deliverCalls (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object)
    (t : Time) : List (Label ep (pubOf E) hn) := logCalls (deliverLog rho nd v o t).2

/-- The FG calls of an event, at its node. -/
noncomputable def eventCalls (w : V → Model.Node (Pr ep E)) :
    Event V (Pr ep E).Object → List (Label ep (pubOf E) hn)
  | .tick v t => tickCalls rho hn (w v) v t
  | .deliver v o t => deliverCalls rho hn (w v) v o t
  | .restart _ _ => []

theorem eventCalls_tick (w : V → Model.Node (Pr ep E)) (v : V) (t : Time) :
    eventCalls rho hn w (.tick v t) = tickCalls rho hn (w v) v t := by rfl

theorem eventCalls_deliver (w : V → Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object)
    (t : Time) : eventCalls rho hn w (.deliver v o t) = deliverCalls rho hn (w v) v o t := by rfl

theorem eventCalls_restart (w : V → Model.Node (Pr ep E)) (v : V) (t : Time) :
    eventCalls rho hn w (.restart v t) = [] := by rfl

/-- No condition on digests. -/
private theorem anyDigests : DigestsOk rho AnyObj := (digestsOk_iff _ _).mpr fun _ _ _ => trivial

private theorem fgChain_ind (v : V) (nd₀ : Model.Node (Pr ep E)) :
    EventInd rho v (fun _ => True) nd₀ fun nd _ ℓ _ => nd.st.key = nd₀.st.key ∧
      FGChain (P := (clock ep (pubOf E) hn).toParams) nd₀.st.key (fgState hn nd₀.st) (logCalls ℓ)
        (fgState hn nd.st) :=
  (fgChain_inv hn nd₀.st).eventInd (anyDigests rho)

theorem event_fgChain [DecidableEq V] (w : V → Model.Node (Pr ep E))
    (e : Event V (Pr ep E).Object) :
    FGChain (key' hn (w e.node).st) (fgState hn (w e.node).st) (eventCalls rho hn w e)
      (fgState hn (rho.step w e e.node).st) ∧
      key' hn (rho.step w e e.node).st = key' hn (w e.node).st := by
  suffices h : (rho.step w e e.node).st.key = (w e.node).st.key ∧
      FGChain (P := (clock ep (pubOf E) hn).toParams) (w e.node).st.key (fgState hn (w e.node).st)
        (eventCalls rho hn w e) (fgState hn (rho.step w e e.node).st) by
    erw [key'_eq, key'_eq, h.1]; exact ⟨h.2, rfl⟩
  have start (v s) : FGChain v s (logCalls ([] : List (LogEntry (clock ep (pubOf E) hn)))) s :=
    logCalls_nil.symm ▸ .nil _
  cases e with
  | tick v t =>
    simp only [Event.node, Run.step, Function.update_self, ← tickLog_state]
    rw [eventCalls_tick]
    unfold tickCalls
    by_cases hw : E.awake v t = true
    · exact (fgChain_ind rho hn v (w v)).tick hw (fun _ _ => trivial) ⟨rfl, start _ _⟩
    · rw [tickLog_of_asleep hw]
      exact ⟨rfl, start _ _⟩
  | deliver v o t =>
    simp only [Event.node, Run.step, Function.update_self, ← deliverLog_state]
    exact (fgChain_ind rho hn v (w v)).deliver (fun _ _ => trivial) ⟨rfl, start _ _⟩
  | restart v t =>
    simp only [Event.node, Run.step, Function.update_self]
    exact ⟨rfl, .nil _⟩

/-! ## Which calls sign -/

/-- `sign_inv` along the engine's steps. -/
private theorem sign_ind (v : V) (nd₀ : EngineNode ep E) {D : Duty → Prop} {T : Time → Prop}
    (hT : ∀ u, D (.tick u) ∨ D (.receive u) → T u) : EventInd rho v D nd₀ fun nd _ ℓ _ =>
      T nd.st.time ∧ (D .attest ∨ NoAttest (logCalls ℓ)) :=
  (sign_inv nd₀.st hT).eventInd (anyDigests rho)

private theorem noAttest_duties (v : V) (nd : EngineNode ep E) (ds : List Duty)
    (h : .attest ∉ ds) : NoAttest (logCalls (runDutiesLog rho v nd ds).2) :=
  ((sign_ind rho v nd (D := (· ∈ ds)) (T := fun _ => True) fun _ _ => trivial).duties ds
    (fun _ h => h) ((nd, []), []) ⟨trivial, .inr (logCalls_nil ▸ .nil)⟩).2.resolve_left h

private theorem runDutiesLog_append (v : V) (ds ds' : List Duty) (nd : EngineNode ep E) :
    runDutiesLog rho v nd (ds ++ ds') =
      let a := runDutiesLog rho v nd ds
      let b := runDutiesLog rho v a.1.1 ds'
      ((b.1.1, a.1.2 ++ b.1.2), a.2 ++ b.2) := by
  induction ds generalizing nd with
  | nil => rfl
  | cons d ds ih =>
    rw [List.cons_append, runDutiesLog_cons, runDutiesLog_cons]
    dsimp only
    rw [ih, List.append_assoc, List.append_assoc]

private theorem runDutiesLog_cons₂ (v : V) (d d' : Duty) (ds : List Duty) (nd : EngineNode ep E) :
    runDutiesLog rho v nd (d :: d' :: ds) =
      let a := dutyStepLog rho v nd d
      let b := dutyStepLog rho v a.1.1 d'
      let r := runDutiesLog rho v b.1.1 ds
      ((r.1.1, a.1.2 ++ (b.1.2 ++ r.1.2)), a.2 ++ (b.2 ++ r.2)) := by
  rw [runDutiesLog_cons]
  dsimp only
  rw [runDutiesLog_cons]

theorem slotTime_of_dvd {t : Time} (h : t > 0 ∧ t % (4 * E.ΔAC) = 0) :
    (clock ep (pubOf E) hn).toParams.slotTime (t / (4 * E.ΔAC)).toNat = t := by
  change 4 * E.ΔAC * ((t / (4 * E.ΔAC)).toNat : Int) = t
  have hpos : (0 : Int) < 4 * E.ΔAC := Int.mul_pos (by decide) E.ΔAC_pos
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg (le_of_lt h.1) hpos.le)]
  exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h.2)

/-- The duties of a tick: those before `.attest` (no `.retry`, a proposal only of the tick's
slot), then `.attest` and `.retry`. -/
theorem duties_split (t : Time) : ∃ pre : List (Pr ep E).Duty,
    (Pr ep E).duties t = pre ++ [.attest, .retry] ∧ ∀ d ∈ pre, d ≠ .attest ∧ d ≠ .retry ∧
      ∀ s, d = .propose s → (clock ep (pubOf E) hn).toParams.slotTime s = t := by
  refine ⟨[Duty.tick t] ++
      (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then [Duty.propose (t / (4 * E.ΔAC)).toNat] else []) ++
      (if t % (4 * E.ΔAC) = 2 * E.ΔAC then [Duty.offer ((t / (4 * E.ΔAC)).toNat + 1)] else []) ++
      [.receive t, .release], ?_, ?_⟩
  · change _ ++ [Duty.receive t, .release, .attest, .retry] = _
    split <;> split <;> rfl
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
    ⟨List.forall_mem_singleton.mpr ⟨nofun, nofun, nofun⟩, ?_⟩, ?_⟩, List.forall_mem_cons.mpr
      ⟨⟨nofun, nofun, nofun⟩, List.forall_mem_singleton.mpr ⟨nofun, nofun, nofun⟩⟩⟩ <;> split
  · exact List.forall_mem_singleton.mpr ⟨nofun, nofun, fun s hs => by
      cases hs; exact slotTime_of_dvd hn ‹_›⟩
  · exact List.forall_mem_nil _
  · exact List.forall_mem_singleton.mpr ⟨nofun, nofun, nofun⟩
  · exact List.forall_mem_nil _

/-- The duties of an event at `t` keep the time `t`. -/
private theorem time_ind (v : V) (t : Time) (nd₀ : EngineNode ep E) :
    EventInd rho v (DutyAt t) nd₀ fun nd _ ℓ _ =>
      nd.st.time = t ∧ (DutyAt t .attest ∨ NoAttest (logCalls ℓ)) :=
  sign_ind rho v nd₀ (T := (· = t)) fun u h => h.elim (· u (.inl rfl)) (· u (.inr rfl))

/-- **The calls of an awake tick**: those of the duties before `.attest`, the call of `.attest`,
and calls that sign nothing. -/
private theorem tickCalls_shape (nd : Model.Node (Pr ep E)) {v : V} {t : Time}
    (hw : E.awake v t = true) :
    let nd₁ : Model.Node (Pr ep E) := ⟨(Pr ep E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩
    ∃ pre, (Pr ep E).duties t = pre ++ [.attest, .retry] ∧
      (∀ d ∈ pre, d ≠ .attest ∧ d ≠ .retry ∧
        ∀ s, d = .propose s → (clock ep (pubOf E) hn).toParams.slotTime s = t) ∧
      (runDutiesLog rho v nd₁ pre).1.1.st.time = t ∧ ∃ W, NoAttest W ∧
        tickCalls rho hn nd v t = logCalls (runDutiesLog rho v nd₁ pre).2 ++
          (if rho.ownKey v ∈ rho.sel ((Pr ep E).role .attest) then
            logCalls (actLog (runDutiesLog rho v nd₁ pre).1.1.st .attest).2 else []) ++ W := by
  intro nd₁
  obtain ⟨pre, hds, hpre⟩ := duties_split (ep := ep) hn t
  have htime : (runDutiesLog rho v nd₁ pre).1.1.st.time = t :=
    ((time_ind rho v t nd₁).duties pre (fun d hd => duties_at (.inl (hds ▸
      List.mem_append_left _ hd))) ((nd₁, []), []) ⟨rfl, .inl nofun⟩).1
  refine ⟨pre, hds, hpre, htime, ?_⟩
  have rel (d nd cs) : NoAttest (logCalls (releaseAllLog rho v d nd cs).2) :=
    ((sign_ind rho v nd (D := fun _ => False) (T := fun _ => True) fun _ _ => trivial).releaseAll d
      cs nd [] [] ⟨trivial, .inr (logCalls_nil ▸ .nil)⟩).2.resolve_left id
  have retry (nd) : NoAttest (logCalls (runDutiesLog rho v nd [.retry]).2) :=
    noAttest_duties rho v nd [.retry] (by simp)
  have att (nd : EngineNode ep E) : ∃ W, NoAttest W ∧ logCalls (dutyStepLog rho v nd .attest).2 =
      (if rho.ownKey v ∈ rho.sel ((Pr ep E).role .attest) then
        logCalls (actLog nd.st .attest).2 else []) ++ W := by
    unfold dutyStepLog
    dsimp only
    split
    · exact ⟨_, rel _ ⟨(actLog nd.st .attest).1.1, nd.seen⟩ _, logCalls_append _ _⟩
    · exact ⟨[], .nil, logCalls_nil⟩
  have h₁ := congrArg (fun z => logCalls z.2) (runDutiesLog_append rho v pre [.attest, .retry] nd₁)
  have h₂ := congrArg (fun z => logCalls z.2)
    (runDutiesLog_cons rho v (runDutiesLog rho v nd₁ pre).1.1 .attest [.retry])
  obtain ⟨W, hW, h₃⟩ := att (runDutiesLog rho v nd₁ pre).1.1
  dsimp only at h₁ h₂
  rw [logCalls_append] at h₁ h₂
  rw [h₂, h₃] at h₁
  unfold tickCalls tickLog
  rw [ite_eq_left_of_eq_true _ _ (eq_true hw), hds]
  dsimp only
  rw [logCalls_append]
  let U := (runDutiesLog rho v nd₁ pre).1.1
  let U' := (runDutiesLog rho v nd₁ (pre ++ [.attest, .retry])).1.1
  refine ⟨_, (hW.append (retry (dutyStepLog rho v U .attest).1.1)).append
    (rel none U' (gossipCandidates (Pr ep E) U'.st t)), (congrArg (· ++ _) h₁).trans ?_⟩
  exact (by simp : ∀ {α} (a b c d e : List α), a ++ (b ++ c ++ d) ++ e = a ++ b ++ (c ++ d ++ e))
    _ _ _ _ _

/-- **An `attest` call of a tick comes from its `.attest` duty**, run at a public time after the
duties `pre`. -/
theorem attest_of_mem_tickCalls (nd : Model.Node (Pr ep E)) (v : V) (t : Time) {src signed}
    (hm : FGLabel.attest src signed ∈ tickCalls rho hn nd v t) :
    E.awake v t = true ∧ rho.ownKey v ∈ rho.sel ((Pr ep E).role .attest) ∧
      ∃ pre post, (Pr ep E).duties t = pre ++ .attest :: post ∧
        let L := (rho.runDuties v
          ⟨(Pr ep E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩ pre).1.st
        L.time = t ∧ (params L).toParams.IsPublic L.time ∧
          (Node.acToFG L.node L.time).2.2 = some src ∧
          signed = ((Node.acToFG L.node L.time).1.fg.attest (Node.acToFG L.node L.time).1.record
            L.key src).map Prod.fst := by
  by_cases hw : E.awake v t = true
  swap
  · unfold tickCalls at hm
    rw [tickLog_of_asleep hw] at hm
    exact absurd hm (forall_logCalls_nil (G := fun x => x ≠ _) _ · rfl)
  obtain ⟨pre, hds, hpre, ht, W, hW, he⟩ := tickCalls_shape rho hn nd hw
  rw [he] at hm
  rcases List.mem_append.mp hm with hm | hm
  swap
  · exact absurd hm (noAttest_iff.mp hW _ _)
  rcases List.mem_append.mp hm with hm | hm
  · exact absurd hm (noAttest_iff.mp (noAttest_duties rho v _ pre fun h => (hpre _ h).1 rfl) _ _)
  split at hm
  swap
  · cases hm
  refine ⟨hw, ‹_›, pre, [.retry], hds, ?_⟩
  intro L
  have hL : (runDutiesLog rho v _ pre).1.1.st = L :=
    congrArg (·.1.st) (runDutiesLog_state rho v _ pre)
  clear_value L
  subst hL
  exact ⟨ht, attest_mem_attestLog.mp hm⟩

/-- A delivery signs nothing. -/
theorem deliverCalls_noAttest (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object)
    (t : Time) : NoAttest (deliverCalls rho hn nd v o t) :=
  ((sign_ind rho v nd (D := (· ∈ (Pr ep E).deliverDuties t)) (T := fun _ => True)
    fun _ _ => trivial).deliver (o := o) (fun _ h => h)
      ⟨trivial, .inr (logCalls_nil ▸ .nil)⟩).2.resolve_left fun h => by
    change Duty.attest ∈ [Duty.receive t, .release] at h; simp at h

/-- An event's `attest` calls are at public times: the event's own time. -/
theorem eventCalls_attestPublic (w : V → Model.Node (Pr ep E)) (e : Event V (Pr ep E).Object) :
    AttestPublic e.time (eventCalls rho hn w e) := by
  cases e with
  | tick v t =>
    refine attestPublic_iff.mpr fun src signed hm => ?_
    obtain ⟨-, -, pre, post, -, ht, hp, -⟩ := attest_of_mem_tickCalls rho hn (w v) v t hm
    exact ht ▸ hp
  | deliver v o t => exact (deliverCalls_noAttest rho hn (w v) v o t).attestPublic _
  | restart v t => exact NoAttest.nil.attestPublic _

/-! ## Gossip, and the start of a tick and of a delivery -/

/-- Gossip is unsigned and says nothing of its own. -/
private theorem gossip_msg {L : Local ep (pubOf E)} {t : Time} {o : (Pr ep E).Object}
    (ho : o ∈ gossipCandidates (Pr ep E) L t) : o.auth = .none ∧ o.msg = .data .forwarded := by
  obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp ho
  change mc ∈ (if L.relay.isEmpty then [] else [(.data .forwarded, L.relay)]) at hmc
  split at hmc
  · cases hmc
  · cases List.mem_singleton.mp hmc; exact ⟨rfl, rfl⟩

section Start

variable {ok : Wire.Object (pubOf E).n → Prop} {L : Local ep (pubOf E)}

private theorem held_clock (v : V) (t : Time) (h : Held ok L) :
    Held ok ((Pr ep E).clock L t (mempool rho.inbox v t)) :=
  h.of (fun _ h => h) (fun _ hz => absurd hz List.not_mem_nil) (fun _ h => h) fun _ h => h

private theorem held_queued (h : Held ok L) {o : (Pr ep E).Object} (ho : AllParts ok o) :
    Held ok ((Pr ep E).process L o (digests rho.hash o)) := by
  obtain ⟨h1, -, h3, h4⟩ := held_iff.mp h
  refine held_iff.mpr ⟨h1, fun _ hz => absurd hz List.not_mem_nil, fun e he => ?_, h4⟩
  change e ∈ L.pending ++ (L.inbox ++ [_]) at he
  rw [← List.append_assoc] at he
  rcases List.mem_append.mp he with he | he
  · exact h3 e he
  · cases List.mem_singleton.mp he; exact ho

end Start

/-! ## Processed attestations

An engine step keeps `NodeOk A hon`: every FG attestation of an honest signer in what the node holds
is in `A`. Its FG calls process, with an honest signer, only attestations of `A` or signed by an
earlier call of the step (`Good`), and every FG attestation it releases is of `A` or signed by one
of its calls (`StepOk`). What a released candidate carries needs no argument of its own: the engine
releases only what lies in the closure of `seen`. -/

section Processed

variable {A : FG.Att (pubOf E).n → Prop} {hon : Fin (pubOf E).n → Prop}

/-- The parts of what the node holds and has seen are `FgOk`, and its output queue holds only AC
messages. -/
def NodeOk (A : FG.Att (pubOf E).n → Prop) (hon : Fin (pubOf E).n → Prop)
    (nd : Model.Node (Pr ep E)) : Prop :=
  Held (FgOk A hon) nd.st ∧ (∀ x ∈ nd.seen, AllParts (FgOk A hon) x) ∧ OutAc nd.st

theorem nodeOk_iff {nd : Model.Node (Pr ep E)} : NodeOk A hon nd ↔
    Held (FgOk A hon) nd.st ∧ (∀ x ∈ nd.seen, AllParts (FgOk A hon) x) ∧ OutAc nd.st := Iff.rfl

theorem NodeOk.mono {A' : FG.Att (pubOf E).n → Prop} {hon' : Fin (pubOf E).n → Prop}
    {nd : Model.Node (Pr ep E)} (h : NodeOk A hon nd) (hA : ∀ a, A a → A' a)
    (hh : ∀ k, hon' k → hon k) : NodeOk A' hon' nd :=
  ⟨h.1.mono fun _ hw => hw.mono hA hh,
    fun x hx => (h.2.1 x hx).mono fun _ hw => hw.mono hA hh, h.2.2⟩

/-- An engine step's conclusion: its calls are `Good`, its node stays `NodeOk` with the
attestations it signed added, and it releases FG attestations only of `A` or signed by a call. -/
def StepOk (A : FG.Att (pubOf E).n → Prop) (hon : Fin (pubOf E).n → Prop)
    (ℓs : List (Label ep (pubOf E) hn)) (nd : Model.Node (Pr ep E)) (out : List (Pr ep E).Object) :
    Prop :=
  Good A hon ℓs ∧ NodeOk (fun a => A a ∨ signedIn ℓs a) hon nd ∧
    ∀ o ∈ out, ∀ a, o.msg = .data (.fg a) → A a ∨ signedIn ℓs a

theorem stepOk_iff {ℓs : List (Label ep (pubOf E) hn)} {nd : Model.Node (Pr ep E)}
    {out : List (Pr ep E).Object} :
    StepOk hn A hon ℓs nd out ↔ Good A hon ℓs ∧ NodeOk (fun a => A a ∨ signedIn ℓs a) hon nd ∧
      ∀ o ∈ out, ∀ a, o.msg = .data (.fg a) → A a ∨ signedIn ℓs a := Iff.rfl

/-- `StepOk` from calls that process only attestations of `A`. -/
theorem StepOk.of_callsOk {ℓs : List (Label ep (pubOf E) hn)} {nd : Model.Node (Pr ep E)}
    {out : List (Pr ep E).Object} (hc : CallsOk A hon ℓs) (h : NodeOk A hon nd)
    (ho : ∀ o ∈ out, ∀ a, o.msg = .data (.fg a) → A a) : StepOk hn A hon ℓs nd out :=
  ⟨hc.good, h.mono (fun _ h => Or.inl h) fun _ h => h, fun o hoo a ha => Or.inl (ho o hoo a ha)⟩

/-- Two steps in sequence. -/
theorem StepOk.append {ℓs ℓs' : List (Label ep (pubOf E) hn)} {nd nd' : Model.Node (Pr ep E)}
    {out out' : List (Pr ep E).Object} (h : StepOk hn A hon ℓs nd out)
    (h' : StepOk hn (fun a => A a ∨ signedIn ℓs a) hon ℓs' nd' out') :
    StepOk hn A hon (ℓs ++ ℓs') nd' (out ++ out') := by
  have hA : ∀ a, ((A a ∨ signedIn ℓs a) ∨ signedIn ℓs' a) → A a ∨ signedIn (ℓs ++ ℓs') a := by
    intro a ha
    rcases ha with (ha | ha) | ha
    exacts [Or.inl ha, Or.inr (signedIn_append.mpr (Or.inl ha)),
      Or.inr (signedIn_append.mpr (Or.inr ha))]
  refine ⟨h.1.append h'.1, h'.2.1.mono hA fun _ h => h, fun o ho a ha => ?_⟩
  rcases List.mem_append.mp ho with ho | ho
  · exact (h.2.2 o ho a ha).imp id fun h => (signedIn_append.mpr (Or.inl h))
  · exact hA a (h'.2.2 o ho a ha)

/-- Handling objects whose attestations of honest signers are in `A` processes only such ones. -/
private theorem callsOk_bound : CallBound (ep := ep) hn (FgOk A hon) (fun _ => True)
    fun x => ∀ a ∈ x.processed, hon a.val → A a where
  mono _ _ := trivial
  ingest L o ds g ho _ x hx := by
    rcases ingestLog_calls L o ds g with h | ⟨a, hm, ha, h⟩ |
      ⟨i, d, k, acc, env, -, -, -, -, hc, h⟩
    all_goals erw [h] at hx
    · cases hx
    · cases List.mem_singleton.mp hx
      exact fun b hb hh => by cases List.mem_singleton.mp hb; exact fgOk_iff.mp ho.self a hm ha hh
    · cases List.mem_singleton.mp hx
      cases acc
      · exact nofun
      · exact fun b hb hh => fgOk_iff.mp
          (allParts_iff.mp ho _ (Wire.attObj_mem_parts hc hb)) b rfl rfl hh
  attest _ _ := nofun

/-- Releasing candidates whose FG attestations are of `A`. -/
private theorem stepOk_releaseAll (v : V) (d) (cs : List (Pr ep E).Object) :
    ∀ {A : FG.Att (pubOf E).n → Prop} (nd : EngineNode ep E), NodeOk A hon nd →
      (∀ c ∈ cs, ∀ a, c.msg = .data (.fg a) → A a) →
      StepOk hn A hon (logCalls (releaseAllLog rho v d nd cs).2) (releaseAllLog rho v d nd cs).1.1
        (releaseAllLog rho v d nd cs).1.2 := by
  induction cs with
  | nil => exact fun nd h _ => .of_callsOk hn (callsOk_iff.mpr forall_logCalls_nil) h nofun
  | cons c cs ih =>
    intro A nd h hfg
    have hfg' := fun x hx => hfg x (List.mem_cons_of_mem _ hx)
    unfold releaseAllLog
    dsimp only
    split
    · rename_i hb
      have hc : AllParts (FgOk A hon) c := by
        have hcar := allParts_carried_of_releasable h.2.1 hb
        obtain ⟨a, m, zs⟩ := c
        exact .mk (fgOk_iff.mpr fun a ha _ _ => hfg _ List.mem_cons_self a ha) hcar
      have h₁ : StepOk hn A hon (logCalls (recordOwnLog nd.st c (digests rho.hash c) d).2)
          ⟨(recordOwnLog nd.st c (digests rho.hash c) d).1, nd.seen ++ [c]⟩ [c] := by
        refine .of_callsOk hn
          (callsOk_iff.mpr ((callsOk_bound hn).recordOwn h.1 trivial _ d hc)) ?_
          (List.forall_mem_singleton.mpr (hfg c List.mem_cons_self))
        erw [recordOwnLog_state]
        exact ⟨held_recordOwn h.1 c _ hc,
          List.forall_mem_append.mpr ⟨h.2.1, List.forall_mem_singleton.mpr hc⟩,
          (keeps_iff.mp (keeps_recordOwn _ _ _)).2.2 h.2.2⟩
      rw [logCalls_append]
      exact h₁.append hn (ih _ h₁.2.1 fun x hx a ha => .inl (hfg' x hx a ha))
    · exact ih nd h hfg'

private theorem stepOk_dutyStep (v : V) (d : Duty) (nd : EngineNode ep E) (h : NodeOk A hon nd) :
    StepOk hn A hon (logCalls (dutyStepLog rho v nd d).2) (dutyStepLog rho v nd d).1.1
      (dutyStepLog rho v nd d).1.2 := by
  unfold dutyStepLog
  dsimp only
  split
  · have h₀ : StepOk hn A hon (logCalls (actLog nd.st d).2) ⟨(actLog nd.st d).1.1, nd.seen⟩ [] := by
      refine .of_callsOk hn (callsOk_iff.mpr ((callsOk_bound hn).act h.1 trivial d)) ?_ nofun
      erw [actLog_state]
      exact ⟨held_act h.1 d, h.2.1, outAc_act nd.st d h.2.2⟩
    rw [logCalls_append]
    refine h₀.append hn (stepOk_releaseAll rho hn v _ _ _ h₀.2.1 fun o ho a ha => .inr ?_)
    erw [actLog_state] at ho
    obtain ⟨m, cs, hm, -, -, rfl⟩ := rho.mem_signedCandidate_msgs.mp ho
    obtain ⟨rfl, hA⟩ := act_fg nd.st h.2.2 hm ha
    obtain ⟨hp, B, Λ, hB, hat⟩ := attestsAt_iff.mp hA
    exact signedIn_iff.mpr ⟨B, attest_mem_attestLog.mpr ⟨hp, hB, by erw [hat]; rfl⟩⟩
  · exact .of_callsOk hn (callsOk_iff.mpr forall_logCalls_nil) h nofun

private theorem stepOk_runDuties (v : V) (ds : List Duty) :
    ∀ {A : FG.Att (pubOf E).n → Prop} (nd : EngineNode ep E), NodeOk A hon nd →
      StepOk hn A hon (logCalls (runDutiesLog rho v nd ds).2) (runDutiesLog rho v nd ds).1.1
        (runDutiesLog rho v nd ds).1.2 := by
  induction ds with
  | nil => exact fun nd h => .of_callsOk hn (callsOk_iff.mpr forall_logCalls_nil) h nofun
  | cons d ds ih =>
    intro A nd h
    have h₁ := stepOk_dutyStep rho hn v d nd h
    rw [runDutiesLog_cons]
    dsimp only
    rw [logCalls_append]
    exact h₁.append hn (ih _ h₁.2.1)

/-- The duties, then gossip, which forwards the relayed objects, unsigned. -/
private theorem stepOk_run (v : V) (t : Time) (ds : List Duty) (nd : EngineNode ep E)
    (h : NodeOk A hon nd) :
    let r := runDutiesLog rho v nd ds
    let g := releaseAllLog rho v none r.1.1 (gossipCandidates (Pr ep E) r.1.1.st t)
    StepOk hn A hon (logCalls (r.2 ++ g.2)) g.1.1 (r.1.2 ++ g.1.2) := by
  have h₁ := stepOk_runDuties rho hn v ds nd h
  dsimp only
  rw [logCalls_append]
  refine h₁.append hn (stepOk_releaseAll rho hn v _ _ _ h₁.2.1 fun o ho a ha => ?_)
  cases (gossip_msg ho).2.symm.trans ha

theorem stepOk_tick (nd : Model.Node (Pr ep E)) (v : V) (t : Time) (h : NodeOk A hon nd) :
    StepOk hn A hon (tickCalls rho hn nd v t) (rho.tick nd v t).1 (rho.tick nd v t).2 := by
  have h₁ : NodeOk A hon ⟨(Pr ep E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩ :=
    ⟨held_clock rho v t h.1, h.2.1, outAc_iff.mpr fun c hc => outAc_iff.mp h.2.2 c hc⟩
  rw [← tickLog_state]
  unfold tickCalls tickLog
  dsimp only
  split
  · exact stepOk_run rho hn v t _ _ h₁
  · exact .of_callsOk hn (callsOk_iff.mpr forall_logCalls_nil) h₁ nofun

theorem stepOk_deliver (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object) (t : Time)
    (h : NodeOk A hon nd) (ho : AllParts (FgOk A hon) o) :
    StepOk hn A hon (deliverCalls rho hn nd v o t) (rho.deliver nd v o t).1
      (rho.deliver nd v o t).2 := by
  rw [← deliverLog_state]
  exact stepOk_run rho hn v t _ _ ⟨held_queued rho h.1 ho, List.forall_mem_append.mpr
    ⟨h.2.1, List.forall_mem_singleton.mpr ho⟩, outAc_iff.mpr fun c hc => outAc_iff.mp h.2.2 c hc⟩

/-- A restart keeps what the node saw and relays, and empties its queues. -/
theorem nodeOk_restore (k : Key (pubOf E)) (nd : Model.Node (Pr ep E)) (t : Time)
    (h : NodeOk A hon nd) :
    NodeOk A hon ⟨(Pr ep E).restart k nd.st t, nd.seen⟩ :=
  ⟨held_restore k nd.st t h.1, h.2.1, outAc_iff.mpr fun c hc => by cases hc⟩

end Processed

/-! ## The calls of a tick before its `attest` call

Within a tick, the tick flag is set, so the own objects that the duties release are recorded
without retries; the delivery queue is empty (every delivery processes it), so `.receive` makes no
call. Before `.attest`, the tick's calls are therefore the admissions of its own proposal: block
calls on a beacon of the node's key and of the tick's slot (`tickCalls_split`). -/

section TickOrder

/-- `ℓs` are block calls on beacons of proposer `K` and slot time `t`. -/
def OwnBlocks (K : Fin (pubOf E).n) (t : Time) (ℓs : List (Label ep (pubOf E) hn)) : Prop :=
  ∀ ℓ ∈ ℓs, ∃ B acc, ℓ = .block B acc ∧ (B.proposer : Fin (pubOf E).n) = K ∧
    (clock ep (pubOf E) hn).toParams.slotTime B.slot = t

theorem ownBlocks_iff {K : Fin (pubOf E).n} {t : Time} {ℓs : List (Label ep (pubOf E) hn)} :
    OwnBlocks hn K t ℓs ↔ ∀ ℓ ∈ ℓs, ∃ B acc, ℓ = .block B acc ∧
      (B.proposer : Fin (pubOf E).n) = K ∧ (clock ep (pubOf E) hn).toParams.slotTime B.slot = t :=
  Iff.rfl

/-- The candidate says nothing of the FG, the node signs it, and an item is of a proposal of `D`. -/
private def OwnCand (v : V) (D : Duty → Prop) (c : (Pr ep E).Object) : Prop :=
  (∀ a, c.msg ≠ .data (.fg a)) ∧ (∀ k r, c.auth = .signed k r → k = rho.ownKey v) ∧
    ∀ i, c.msg = .item i → D (.propose i.slot)

/-- A block call on an own beacon of a proposal of `D`. -/
private def OwnCall (v : V) (D : Duty → Prop) (x : Label ep (pubOf E) hn) : Prop :=
  ∃ B acc, x = .block B acc ∧ (B.proposer : Fin (pubOf E).n) = rho.ownKey v ∧ D (.propose B.slot)

private theorem ownCall_record {v : V} {D : Duty → Prop} {L : Local ep (pubOf E)}
    (hat : L.atTick = true) {c : (Pr ep E).Object} (hc : OwnCand rho v D c) (ds d) :
    ∀ x ∈ logCalls (recordOwnLog L c ds d).2, OwnCall rho hn v D x := by
  erw [recordOwnLog_atTick hat]
  intro x hx
  rcases ingestLog_calls (noteProposals L [c] ds) c ds (.own d c true) with
    h | ⟨a, hm, -, -⟩ | ⟨i, d, k, acc, env, -, hi, -, ha, -, h⟩
  · erw [h] at hx; cases hx
  · exact absurd hm (hc.1 a)
  · erw [h] at hx
    exact ⟨_, acc, List.mem_singleton.mp hx, hc.2.1 _ _ ha, hc.2.2 i hi⟩

/-- **The duties of a tick but `.attest` and `.retry`** make only own block calls. -/
private theorem own_ind (v : V) {D : Duty → Prop} (hD : ¬ D .attest ∧ ¬ D .retry)
    (nd₀ : EngineNode ep E) : EventInd rho v D nd₀ fun nd _ ℓ cs =>
      (nd.st.atTick = true ∧ OutAc nd.st ∧ ((∃ t, D (.receive t)) → nd.st.inbox = [])) ∧
        (∀ x ∈ logCalls ℓ, OwnCall rho hn v D x) ∧ ∀ c ∈ cs, OwnCand rho v D c where
  record nd _ _ c _ d h := by
    obtain ⟨⟨hat, hO, hin⟩, hℓ, hcs⟩ := h
    have hk := keeps_iff.mp (keeps_recordOwn nd.st c (digests rho.hash c))
    rw [logCalls_append]
    refine ⟨?_, List.forall_mem_append.mpr ⟨hℓ, ownCall_record rho hn hat
      (hcs c List.mem_cons_self) _ d⟩, fun x hx => hcs x (.tail _ hx)⟩
    erw [recordOwnLog_state]
    exact ⟨hk.1.trans hat, hk.2.2 hO, fun h => hk.2.1.trans (hin h)⟩
  skip _ _ _ _ _ _ h := ⟨h.1, h.2.1, fun x hx => h.2.2 x (.tail _ hx)⟩
  act nd _ _ d hd h := by
    obtain ⟨⟨hat, hO, hin⟩, hℓ, -⟩ := h
    have ha : d ≠ .attest := fun h => hD.1 (h ▸ hd)
    have hc : logCalls (actLog nd.st d).2 = [] :=
      ownLog_calls nd.st (fun h => hD.2 (h ▸ hd)) ha fun t ht => hin ⟨t, ht ▸ hd⟩
    rw [logCalls_append]
    erw [hc, List.append_nil, actLog_state]
    refine ⟨?_, hℓ, fun c hc => ?_⟩
    · by_cases ht : ∃ t, d = .receive t
      · obtain ⟨t, rfl⟩ := ht
        obtain ⟨h1, h2, h3⟩ := act_receive nd.st t
        exact ⟨h1.trans hat, h3, fun _ => h2⟩
      · have hk := keeps_iff.mp (keeps_act nd.st fun t h => ht ⟨t, h⟩)
        exact ⟨hk.1.trans hat, hk.2.2 hO, fun h => hk.2.1.trans (hin h)⟩
    · obtain ⟨m, cs, hm, -, -, rfl⟩ := rho.mem_signedCandidate_msgs.mp hc
      obtain ⟨hf, hi⟩ := act_candidates nd.st hO ha _ hm
      refine ⟨hf, fun k r hk => by cases hk; rfl, fun i h => ?_⟩
      obtain ⟨s, rfl, rfl⟩ := hi i h
      exact hd
  gossip _ _ _ _ h := ⟨h.1, h.2.1, fun c hc => by
    obtain ⟨ha, hm⟩ := gossip_msg hc
    exact ⟨fun a h => (by cases hm.symm.trans h), fun k r h => (by cases ha.symm.trans h),
      fun i h => (by cases hm.symm.trans h)⟩⟩

/-- `EventInd.duties`, when only the selected duties are of `D`. -/
private theorem duties_selected {v : V} {D : Duty → Prop} {nd₀ : EngineNode ep E} {J}
    (h : EventInd rho v D nd₀ J) (ds : List Duty)
    (hD : ∀ d ∈ ds, rho.ownKey v ∈ rho.sel ((Pr ep E).role d) → D d) :
    ∀ nd R ℓ, J nd R ℓ [] → J (runDutiesLog rho v nd ds).1.1 (R ++ (runDutiesLog rho v nd ds).1.2)
      (ℓ ++ (runDutiesLog rho v nd ds).2) [] := by
  induction ds with
  | nil => exact fun _ R ℓ hJ => (List.append_nil R).symm ▸ (List.append_nil ℓ).symm ▸ hJ
  | cons d ds ih =>
    intro nd R ℓ hJ
    rw [runDutiesLog_cons]
    have := ih (fun d hd => hD d (.tail _ hd)) (dutyStepLog rho v nd d).1.1
      (R ++ (dutyStepLog rho v nd d).1.2) (ℓ ++ (dutyStepLog rho v nd d).2) (by
        by_cases hs : rho.ownKey v ∈ rho.sel ((Pr ep E).role d)
        · exact h.duty (hD d List.mem_cons_self hs) hJ
        · unfold dutyStepLog
          dsimp only
          rw [ite_eq_right_of_eq_false _ _ (eq_false hs), List.append_nil, List.append_nil]
          exact hJ)
    simpa only [List.append_assoc] using this

/-- **The calls of a tick.** Own-proposal block calls, then at most one call (the `attest`
call), then calls without `attest`. -/
theorem tickCalls_split (nd : Model.Node (Pr ep E)) (v : V) (t : Time) (hO : OutAc nd.st)
    (hin : ∀ t', rho.ownKey v ∈ rho.sel ((Pr ep E).role (.receive t')) → nd.st.inbox = []) :
    ∃ X Z W, tickCalls rho hn nd v t = X ++ Z ++ W ∧ OwnBlocks hn (rho.ownKey v) t X ∧
      Z.length ≤ 1 ∧ NoAttest W := by
  by_cases hw : E.awake v t = true
  swap
  · refine ⟨[], [], [], ?_, (ownBlocks_iff hn).mpr nofun, Nat.zero_le _, .nil⟩
    unfold tickCalls
    rw [tickLog_of_asleep hw]
    exact logCalls_nil
  obtain ⟨pre, -, hpre, -, W, hW, he⟩ := tickCalls_shape rho hn nd hw
  refine ⟨_, _, W, he, (ownBlocks_iff hn).mpr fun x hx => ?_, ?_, hW⟩
  · obtain ⟨-, hc, -⟩ := duties_selected rho (own_ind rho hn v
      (D := fun d => d ∈ pre ∧ rho.ownKey v ∈ rho.sel ((Pr ep E).role d))
      ⟨fun h => (hpre _ h.1).1 rfl, fun h => (hpre _ h.1).2.1 rfl⟩ _) pre (fun _ h hs => ⟨h, hs⟩)
      ⟨(Pr ep E).clock nd.st t (mempool rho.inbox v t), nd.seen⟩ [] []
      ⟨⟨rfl, outAc_iff.mpr fun c hc => outAc_iff.mp hO c hc, fun ⟨t', h⟩ => hin t' h.2⟩,
        forall_logCalls_nil, nofun⟩
    obtain ⟨B, acc, rfl, hp, hd, -⟩ := hc x hx
    exact ⟨B, acc, rfl, hp, (hpre _ hd).2.2 _ rfl⟩
  · split
    · exact attestLog_length _
    · exact Nat.zero_le _

end TickOrder

/-! ## No second admission of a seen own proposal, along engine steps -/

section BlockedSteps

variable {ok : Wire.Object (pubOf E).n → Prop} {y : Fin (pubOf E).n} {s : Nat}

/-- While the node releases only objects with `ok` parts, it holds only such, keeps `Blocked` and
makes no block call on an own beacon. -/
private theorem noOwn_ind (v : V) (nd₀ : EngineNode ep E) :
    EventInd rho v (fun _ => True) nd₀ fun nd R ℓ _ => (∀ c ∈ R, AllParts ok c) →
      Held ok nd.st ∧ Blocked ok y s nd.st ∧
        ∀ x : Label ep (pubOf E) hn, x ∈ logCalls ℓ → ∀ B acc, x = .block B acc →
          ¬ (B.proposer = y ∧ B.slot = s) where
  record nd _ _ c _ d hI hR := by
    obtain ⟨hR, hc⟩ := List.forall_mem_append.mp hR
    have hc := hc c List.mem_cons_self
    obtain ⟨hH, hB, hℓ⟩ := hI hR
    rw [logCalls_append]
    erw [recordOwnLog_state]
    exact ⟨held_recordOwn hH c _ hc, hB.of (seen_recordOwn _ _ _), List.forall_mem_append.mpr
      ⟨hℓ, (noOwn_bound hn y s).recordOwn hH (blocked_iff.mp hB) _ d hc⟩⟩
  skip _ _ _ _ _ _ hI := hI
  act nd _ _ d _ hI hR := by
    obtain ⟨hH, hB, hℓ⟩ := hI hR
    rw [logCalls_append]
    erw [actLog_state]
    exact ⟨held_act hH d, hB.of (seen_act _ _), List.forall_mem_append.mpr
      ⟨hℓ, (noOwn_bound hn y s).act hH (blocked_iff.mp hB) d⟩⟩
  gossip _ _ _ _ hI := hI

/-- A delivery to a node with `Blocked` makes no own-proposal call and keeps `Blocked`. -/
theorem blocked_deliver (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object) (t : Time)
    (h : Held ok nd.st) (hseen : ∀ x ∈ nd.seen, AllParts ok x) (hB : Blocked ok y s nd.st)
    (ho : AllParts ok o) (hrel : ∀ c ∈ (rho.deliver nd v o t).2, ok c) :
    NoOwn (y : Fin (clock ep (pubOf E) hn).toParams.n) s (deliverCalls rho hn nd v o t) ∧
      Blocked ok y s (rho.deliver nd v o t).1.st := by
  have hR := (held_deliver rho nd v o t h hseen ho hrel).2.2
  rw [← deliverLog_state] at hR ⊢
  obtain ⟨-, hB', hℓ⟩ := (noOwn_ind rho hn v nd).deliver (fun _ _ => trivial) (fun _ =>
    ⟨held_queued rho h ho, hB.of fun _ h => h, forall_logCalls_nil⟩) hR
  exact ⟨noOwn_iff.mpr fun B acc hm => hℓ _ hm B acc rfl, hB'⟩

end BlockedSteps

/-! ## The own proposal of a tick

At a tick the `.tick` duty makes no FG call; `.propose` makes at most one (the admission of the
own item) and leaves the item seen; no other duty or gossip releases an item. So, if every
`ok` item signed by the node as proposer of `s` is released by the tick, every call after the
proposal step is `NoOwn` (`tickCalls_own`). -/

section TickOwn

variable {ok : Wire.Object (pubOf E).n → Prop} {y : Fin (pubOf E).n} {s : Nat}

/-- What a duty other than `.propose` releases is not an item. -/
theorem dutyStep_items (v : V) (d : (Pr ep E).Duty) (hd : ∀ s, d ≠ .propose s)
    (nd : Model.Node (Pr ep E)) (hO : OutAc nd.st) :
    ∀ c ∈ (rho.dutyStep v nd d).2, ∀ i, c.msg ≠ .item i := by
  intro c hc i hi
  rw (config := {transparency := .default}) [Run.dutyStep_msgs] at hc
  split at hc
  · obtain ⟨m, cs, hm, -, -, rfl⟩ := rho.mem_signedMsgs.mp (releaseAll_subset _ _ _ _ c hc)
    obtain ⟨s', rfl, -⟩ := act_items nd.st hO d _ hm i hi
    exact hd s' rfl
  · cases hc

theorem runDuties_items (v : V) (ds : List (Pr ep E).Duty) (hds : ∀ d ∈ ds, ∀ s, d ≠ .propose s)
    (nd : Model.Node (Pr ep E)) (hO : OutAc nd.st) :
    ∀ c ∈ (rho.runDuties v nd ds).2, ∀ i, c.msg ≠ .item i := by
  induction ds generalizing nd with
  | nil => intro c hc; cases hc
  | cons d ds ih =>
    rw [Run.runDuties_cons]
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact dutyStep_items rho v d (hds d List.mem_cons_self) nd hO c hc
    · exact ih (fun d hd => hds d (List.mem_cons_of_mem _ hd)) _
        (dutyStep_queues rho v d nd hO).1 c hc

theorem gossip_items (k : Key (pubOf E)) (nd : Model.Node (Pr ep E)) (t : Time) :
    ∀ c ∈ (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).2,
      ∀ i, c.msg ≠ .item i := by
  intro c hc i hi
  cases (gossip_msg (releaseAll_subset _ _ _ _ c hc)).2.symm.trans hi

/-- `w` is the signed item of the beacon `B`. -/
def ItemOf {n : Nat} (hash : Wire.Item n → Nat) (w : Wire.Object n) (B : Beacon n) : Prop :=
  ∃ i, w.msg = .item i ∧ w.auth = .signed B.proposer (.proposer B.slot) ∧
    B = i.beacon ep.genesisRoot (hash i) B.proposer

theorem itemOf_iff {n : Nat} {hash : Wire.Item n → Nat} {w : Wire.Object n} {B : Beacon n} :
    ItemOf (ep := ep) hash w B ↔ ∃ i, w.msg = .item i ∧
      w.auth = .signed B.proposer (.proposer B.slot) ∧
      B = i.beacon ep.genesisRoot (hash i) B.proposer := Iff.rfl

/-- What `z` leaves, releases and logs, from `nd` on: at most one call, on an item that it releases
with attestations of the node, and every released item is seen afterwards. -/
private def OwnAdmission (nd : EngineNode ep E) (z : (EngineNode ep E × List (Pr ep E).Object) ×
    List (LogEntry (params nd.st))) : Prop :=
  (logCalls z.2).length ≤ 1 ∧ (∀ c ∈ z.1.2, c ∈ z.1.1.st.seen) ∧
    ∀ B acc, (.block B acc : Label ep (pubOf E) hn) ∈ logCalls z.2 →
      (∀ a ∈ B.fgPayload, a ∈ nd.st.node.fg.atts) ∧ ∃ w ∈ z.1.2, ItemOf (ep := ep) rho.hash w B

private theorem ownAdmission_nil (nd nd' : EngineNode ep E) :
    OwnAdmission rho hn nd ((nd', []), []) := by
  unfold OwnAdmission
  rw [logCalls_nil]
  exact ⟨Nat.zero_le _, nofun, nofun⟩

/-- **The proposal step** admits the own item. -/
private theorem ownAdmission_propose (v : V) (s₁ : Nat) (nd : EngineNode ep E)
    (hat : nd.st.atTick = true) (hF : nd.st.node.fg.F ∈ nd.st.node.fg.tree)
    (hslot : ¬ (params nd.st).toParams.slotOf nd.st.time < s₁) :
    OwnAdmission rho hn nd (dutyStepLog rho v nd (.propose s₁)) := by
  unfold dutyStepLog
  dsimp only
  split
  swap
  · exact ownAdmission_nil rho hn nd nd
  have hc₀ : logCalls (actLog nd.st (.propose s₁)).2 = [] := ownLog_calls nd.st nofun nofun nofun
  unfold OwnAdmission
  rw [logCalls_append]
  erw [hc₀, List.nil_append, actLog_state]
  -- at most one candidate, the own item, which is admitted at once
  have hlen : (rho.signedCandidate v (.propose s₁)
      ((Family.act nd.st (.propose s₁)).2.map Wire.withRole)).length ≤ 1 := by
    erw [rho.signedCandidate_withRole, Model.Run.signedMsgs_eq]
    split <;> exact (List.length_filterMap_le _ _).trans (act_propose_length nd.st s₁)
  have hcand : ∀ c ∈ rho.signedCandidate v (.propose s₁)
      ((Family.act nd.st (.propose s₁)).2.map Wire.withRole),
      (∀ ds, c ∈ (recordOwn (Family.act nd.st (.propose s₁)).1 c ds).seen) ∧
        ∀ i, c.msg = .item i → ∀ a ∈ i.atts, a ∈ nd.st.node.fg.atts := by
    intro c hc
    obtain ⟨m, cs, hm, -, -, rfl⟩ := rho.mem_signedCandidate_msgs.mp hc
    refine ⟨fun ds => ?_, act_propose_atts nd.st s₁ _ hm⟩
    obtain ⟨i, hi, rfl⟩ := act_propose_mem nd.st s₁ _ hm
    dsimp only at hi
    subst hi
    refine mem_seen_recordOwn _ _ ds (by rintro ⟨_, h | ⟨_, h⟩⟩ <;> cases h) ?_
      (own_item_ready nd.st hF _ _ hm i rfl _ rfl ds)
    rintro (⟨v', hv', -⟩ | ⟨v', hv', -⟩ | ⟨i', hi', hlt⟩) <;> try cases hv'
    cases hi'
    refine hslot ?_
    rwa [← show (Family.act nd.st (.propose i.slot)).1.time = nd.st.time from
      congrArg Prod.snd (act_key_time nd.st (.propose i.slot))]
  generalize rho.signedCandidate v (.propose s₁)
    ((Family.act nd.st (.propose s₁)).2.map Wire.withRole) = C at hlen hcand ⊢
  have hat' : (Family.act nd.st (.propose s₁)).1.atTick = true :=
    (keeps_iff.mp (keeps_act nd.st fun _ h => by cases h)).1.trans hat
  match C, hlen, hcand with
  | [], _, _ => exact ownAdmission_nil rho hn nd _
  | [c], _, hc =>
    obtain ⟨hseen, hatts⟩ := hc c List.mem_cons_self
    unfold releaseAllLog
    dsimp only
    split
    swap
    · exact ownAdmission_nil rho hn nd _
    unfold releaseAllLog
    dsimp only
    rw [List.append_nil]
    erw [recordOwnLog_atTick hat', recordOwnLog_state]
    rcases ingestLog_calls (noteProposals (Family.act nd.st (.propose s₁)).1 [c]
        (digests rho.hash c)) c (digests rho.hash c) (.own (some (.propose s₁)) c true) with
      h | ⟨a, -, -, h⟩ | ⟨i, d, k, acc', env, -, hi, hd, ha, -, h⟩ <;>
      refine ⟨by erw [h]; simp, List.forall_mem_singleton.mpr (hseen _), fun B acc hB => ?_⟩ <;>
      erw [h] at hB
    · cases hB
    · cases List.mem_singleton.mp hB
    · cases List.mem_singleton.mp hB
      classical
      obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.mp hd
      obtain ⟨x, -, hx⟩ := List.mem_map.mp (show (i, d) ∈ digests rho.hash c from
        hl ▸ List.mem_append_right _ List.mem_cons_self)
      cases hx
      exact ⟨hatts i hi, c, List.mem_cons_self, itemOf_iff.mpr ⟨i, hi, ha, rfl⟩⟩

private theorem slotOf_ge {s₁ : Nat} {t : Time}
    (h : (clock ep (pubOf E) hn).toParams.slotTime s₁ = t) :
    ¬ (clock ep (pubOf E) hn).toParams.slotOf t < s₁ := by
  have hΔ : (0 : Int) < E.ΔAC := E.ΔAC_pos
  have ht : (s₁ : Int) ≤ t := by
    rw [← h]
    change (s₁ : Int) ≤ 4 * E.ΔAC * s₁
    have h1 : (1 : Int) ≤ 4 * E.ΔAC := by omega
    exact le_mul_of_one_le_left (Int.natCast_nonneg s₁) h1
  have hs : s₁ ≤ t.toNat := by omega
  exact Nat.not_lt.mpr (Nat.le_findGreatest hs (le_of_eq h))

/-- A tick proposes nothing, or it proposes for its own slot, right after `.tick`. -/
private theorem duties_shape (t : Time) : (∀ d ∈ (Pr ep E).duties t, ∀ s, d ≠ .propose s) ∨
    ∃ s₁ R, (Pr ep E).duties t = .tick t :: .propose s₁ :: R ∧
      (clock ep (pubOf E) hn).toParams.slotTime s₁ = t ∧ ∀ d ∈ R, ∀ s, d ≠ .propose s := by
  let offer : List Duty :=
    if t % (4 * E.ΔAC) = 2 * E.ΔAC then [Duty.offer ((t / (4 * E.ΔAC)).toNat + 1)] else []
  have hoff : ∀ d ∈ offer ++ [.receive t, .release, .attest, .retry], ∀ s, d ≠ .propose s := by
    rintro d hd s rfl
    dsimp only [offer] at hd
    split at hd <;> simp at hd
  have hd : (Pr ep E).duties t = [Duty.tick t] ++
      (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then [Duty.propose (t / (4 * E.ΔAC)).toNat] else []) ++
      (offer ++ [.receive t, .release, .attest, .retry]) := List.append_assoc _ _ _
  rw [hd]
  split
  · exact .inr ⟨_, _, rfl, slotTime_of_dvd hn ‹_›, hoff⟩
  · exact .inl (List.forall_mem_cons.mpr ⟨nofun, hoff⟩)

/-- **The calls of a tick, around its own proposal.** If every `ok` item signed by `y` as proposer
of `s` is released by the tick, the tick's calls are at most one call (the admission of the own
item), then calls that are `NoOwn`. -/
theorem tickCalls_own (nd : Model.Node (Pr ep E)) (u : V) (t : Time) (hO : OutAc nd.st)
    (hF : nd.st.node.fg.F ∈ nd.st.node.fg.tree) (h : Held ok nd.st)
    (hseen : ∀ x ∈ nd.seen, AllParts ok x) (hrel : ∀ c ∈ (rho.tick nd u t).2, ok c)
    (hown : ∀ w, ok w → ∀ i, w.msg = .item i → w.auth = .signed y (.proposer s) →
      w ∈ (rho.tick nd u t).2) :
    (∃ X W, tickCalls rho hn nd u t = X ++ W ∧ X.length ≤ 1 ∧
      NoOwn (y : Fin (clock ep (pubOf E) hn).toParams.n) s W ∧
      ∀ B acc, FGLabel.block B acc ∈ X → (∀ a ∈ B.fgPayload, a ∈ nd.st.node.fg.atts) ∧
        ∃ w ∈ (rho.tick nd u t).2, ItemOf (ep := ep) rho.hash w B) ∧
      Blocked ok y s (rho.tick nd u t).1.st := by
  by_cases hw : E.awake u t = true
  swap
  · have hw' : E.awake u t = false := by simpa using hw
    rw [Run.tick_of_asleep rho nd u t hw'] at hown ⊢
    refine ⟨⟨[], [], ?_, Nat.zero_le _, noOwn_iff.mpr nofun, nofun⟩, blocked_iff.mpr
      fun w hw i hi ha => absurd (hown w hw i hi ha) List.not_mem_nil⟩
    unfold tickCalls
    rw [tickLog_of_asleep hw]
    exact logCalls_nil
  have hall := (held_tick rho nd u t h hseen hrel).2.2
  let nd₁ : EngineNode ep E := ⟨(Pr ep E).clock nd.st t (mempool rho.inbox u t), nd.seen⟩
  have h₁ : Held ok nd₁.st := held_clock rho u t h
  have hO₁ : OutAc nd₁.st := outAc_iff.mpr fun c hc => outAc_iff.mp hO c hc
  rcases duties_shape (ep := ep) hn t with hno | ⟨s₁, R, hds, hs₁, hR⟩
  · -- no item is released, so none is owned
    have hitem : ∀ c ∈ (rho.tick nd u t).2, ∀ i, c.msg ≠ .item i := by
      rw [Run.tick_of_awake rho nd u t hw]
      exact List.forall_mem_append.mpr
        ⟨runDuties_items rho u _ hno _ hO₁, gossip_items rho _ _ t⟩
    rw [← tickLog_state] at hall ⊢
    obtain ⟨-, hB, hℓ⟩ := (noOwn_ind rho hn u nd).tick (y := u) hw (fun _ _ => trivial) (fun _ =>
      ⟨h₁, blocked_iff.mpr fun w hw i hi ha => absurd hi (hitem w (hown w hw i hi ha) i),
        forall_logCalls_nil⟩) hall
    exact ⟨⟨[], _, rfl, Nat.zero_le _, noOwn_iff.mpr fun B acc hm => hℓ _ hm B acc rfl, nofun⟩,
      hB⟩
  -- the tick is `.tick`, the proposal, the duties `R` and gossip
  let a := dutyStepLog rho u nd₁ (.tick t)
  let b := dutyStepLog rho u a.1.1 (.propose s₁)
  let r := runDutiesLog rho u b.1.1 R
  let g := releaseAllLog rho u none r.1.1 (gossipCandidates (Pr ep E) r.1.1.st t)
  have hT : tickLog rho nd u t =
      ((g.1.1, (a.1.2 ++ (b.1.2 ++ r.1.2)) ++ g.1.2), (a.2 ++ (b.2 ++ r.2)) ++ g.2) := by
    have h : runDutiesLog rho u nd₁ (.tick t :: .propose s₁ :: R) =
        ((r.1.1, a.1.2 ++ (b.1.2 ++ r.1.2)), a.2 ++ (b.2 ++ r.2)) :=
      runDutiesLog_cons₂ rho u _ _ R nd₁
    unfold tickLog
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hw), hds]
    exact congrArg (fun z : (EngineNode ep E × List (Pr ep E).Object) ×
        List (LogEntry (params nd₁.st)) =>
      let g := releaseAllLog rho u none z.1.1 (gossipCandidates (Pr ep E) z.1.1.st t)
      ((g.1.1, z.1.2 ++ g.1.2), z.2 ++ g.2)) h
  unfold tickCalls
  rw [← tickLog_state, hT] at hrel hall hown ⊢
  dsimp only at hrel hall hown ⊢
  obtain ⟨h, hrg⟩ := List.forall_mem_append.mp hrel
  obtain ⟨hra, h⟩ := List.forall_mem_append.mp h
  obtain ⟨hrb, hrr⟩ := List.forall_mem_append.mp h
  -- `.tick` makes no call
  obtain ⟨⟨hat, hOa, -⟩, hca, -⟩ := (own_ind rho hn u (D := (· = .tick t)) ⟨nofun, nofun⟩ nd₁).duty
    (R := []) (ℓ := []) rfl ⟨⟨rfl, hO₁, nofun⟩, forall_logCalls_nil, nofun⟩
  have hca : logCalls a.2 = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    obtain ⟨B, acc, -, -, h⟩ := hca x hx
    cases h
  have hta : a.1.1.st.time = t := ((time_ind rho u t nd₁).duty (R := []) (ℓ := [])
    (d := .tick t) (by rintro u (h | h) <;> cases h; rfl) ⟨rfl, .inl nofun⟩).1
  have hfa : a.1.1.st.node.fg = nd₁.st.node.fg := by
    have h := ((fgChain_ind rho hn u nd₁).duty (R := []) (ℓ := []) (d := .tick t) trivial
      ⟨rfl, logCalls_nil.symm ▸ .nil _⟩).2.eq_fold
    erw [hca, fgFold_nil] at h
    exact congrArg Prod.fst h
  obtain ⟨hX, hsee, hpX⟩ := ownAdmission_propose rho hn u s₁ a.1.1 hat (hfa ▸ hF)
    (hta ▸ slotOf_ge hn hs₁)
  -- what the parts release and leave
  have ea := dutyStepLog_state rho u nd₁ (.tick t)
  have eb := dutyStepLog_state rho u a.1.1 (.propose s₁)
  have er := runDutiesLog_state rho u b.1.1 R
  have hHa := held_dutyStep rho u (.tick t) nd₁ h₁ hseen (ea ▸ hra)
  rw [← ea] at hHa
  have hHb := held_dutyStep rho u (.propose s₁) a.1.1 hHa.1 hHa.2.1 (eb ▸ hrb)
  rw [← eb] at hHb
  have hOb := (dutyStep_queues rho u (.propose s₁) a.1.1 hOa).1
  rw [← eb] at hOb
  have hia := dutyStep_items rho u (.tick t) nofun nd₁ hO₁
  rw [← ea] at hia
  have hir := runDuties_items rho u R hR b.1.1 hOb
  rw [← er] at hir
  have hig := gossip_items rho (rho.ownKey u) r.1.1 t
  rw [← releaseAllLog_state rho u none] at hig
  have hBb : Blocked ok y s b.1.1.st := blocked_iff.mpr fun w hw i hi ha => by
    rcases List.mem_append.mp (hown w hw i hi ha) with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact absurd hi (hia w hm i)
      · exact (List.mem_append.mp hm).elim (hsee w) fun hm => absurd hi (hir w hm i)
    · exact absurd hi (hig w hm i)
  have hI := noOwn_ind (ok := ok) (y := y) (s := s) rho hn u b.1.1
  obtain ⟨-, hB, hℓ⟩ := hI.releaseAll none _ _ _ _ (hI.gossip _ _ _ t (hI.duties R
    (fun _ _ => trivial) ((b.1.1, []), []) fun _ => ⟨hHb.1, hBb, forall_logCalls_nil⟩)) (by
    obtain ⟨h, hg⟩ := List.forall_mem_append.mp hall
    exact List.forall_mem_append.mpr
      ⟨(List.forall_mem_append.mp (List.forall_mem_append.mp h).2).2, hg⟩)
  refine ⟨⟨logCalls b.2, logCalls (r.2 ++ g.2), ?_, hX, noOwn_iff.mpr fun B acc hm =>
    hℓ _ hm B acc rfl, fun B acc hB => ?_⟩, hB⟩
  · rw [List.append_assoc, List.append_assoc, logCalls_append]
    erw [hca, logCalls_append]
    rfl
  · obtain ⟨h1, w, hw, h2⟩ := hpX B acc hB
    exact ⟨fun x hx => hfa ▸ h1 x hx, w,
      List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hw)), h2⟩

end TickOwn

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
