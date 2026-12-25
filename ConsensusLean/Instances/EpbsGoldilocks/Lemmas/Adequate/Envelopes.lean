module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

/-! # Durable envelope receipts -/

namespace Consensus.EpbsGoldilocks

open Model Family CallLog

variable {ep : EpbsParams} {p : Public}

/-- The two logs of payload evidence: envelope receipts and payload stamps. -/
private abbrev payloadLogs {n : Nat} (A : State n) := (A.envelopes, A.observations)

private theorem optimistic_logs (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : payloadLogs (AC.optimistic sp A Φ t) = payloadLogs A := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

theorem optimistic_envelopes (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).envelopes = A.envelopes :=
  congrArg Prod.fst (optimistic_logs sp A Φ t)

theorem optimistic_observations (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).observations = A.observations :=
  congrArg Prod.snd (optimistic_logs sp A Φ t)

private theorem tryHead_logs (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    payloadLogs (AC.tryHead sp A Φ t i).1 = payloadLogs A := by
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : payloadLogs U = payloadLogs A := by
    rw [← show payloadLogs (AC.walk sp A Φ t false).1 = payloadLogs A from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  exact (optimistic_logs ..).trans hU

theorem tryHead_envelopes (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (AC.tryHead sp A Φ t i).1.envelopes = A.envelopes :=
  congrArg Prod.fst (tryHead_logs sp A Φ t i)

theorem tryHead_observations (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (AC.tryHead sp A Φ t i).1.observations = A.observations :=
  congrArg Prod.snd (tryHead_logs sp A Φ t i)

private theorem tick_logs (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    payloadLogs (AC.tick sp A Φ t i).1 = payloadLogs A := by
  unfold AC.tick
  dsimp only
  split
  · rfl
  split
  · exact tryHead_logs ..
  split
  · have hU : payloadLogs (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) =
        payloadLogs A := by
      split
      · rfl
      · unfold AC.regular AC.record
        dsimp only
        split <;> (try split_ifs) <;> rfl
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split <;> exact hU
  · rfl

theorem tick_envelopes (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (AC.tick sp A Φ t i).1.envelopes = A.envelopes :=
  congrArg Prod.fst (tick_logs sp A Φ t i)

theorem tick_observations (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (AC.tick sp A Φ t i).1.observations = A.observations :=
  congrArg Prod.snd (tick_logs sp A Φ t i)

private theorem onBlock_logs (L : Local ep p) (B : Beacon p.n) :
    payloadLogs (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac = payloadLogs L.node.ac := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · rfl
  split
  · rfl
  · refine (tryHead_logs (params L) ..).trans ((optimistic_logs (params L) ..).trans ?_)
    split <;> rfl

theorem onBlock_envelopes (L : Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.envelopes = L.node.ac.envelopes :=
  congrArg Prod.fst (onBlock_logs L B)

private theorem onMessage_logs (L : Local ep p) (m : Message p.n) :
    payloadLogs (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac =
      payloadLogs (AC.receive (params L) (eraseState L.node.ac) L.time m) :=
  (tryHead_logs (params L) ..).trans (optimistic_logs (params L) ..)

theorem onMessage_envelopes (L : Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.envelopes =
      (AC.receive (params L) (eraseState L.node.ac) L.time m).envelopes :=
  congrArg Prod.fst (onMessage_logs L m)

theorem onMessage_observations (L : Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.observations =
      (AC.receive (params L) (eraseState L.node.ac) L.time m).observations :=
  congrArg Prod.snd (onMessage_logs L m)

/-- **An AC call keeps the envelopes and the payload stamps.** -/
theorem step_payload_mono {sp : Goldilocks.AC.ACParams} (self : Fin sp.n) (A : State sp.n)
    (Ψ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call) :
    A.envelopes ⊆ ((epbsAC sp).step self A Ψ t c).1.envelopes ∧
      A.observations ⊆ ((epbsAC sp).step self A Ψ t c).1.observations := by
  classical
  have eq {e o} (he : e = A.envelopes) (ho : o = A.observations) :
      A.envelopes ⊆ e ∧ A.observations ⊆ o := ⟨he ▸ fun _ h => h, ho ▸ fun _ h => h⟩
  have call (U : State sp.n) (h : A.envelopes ⊆ U.envelopes ∧ A.observations ⊆ U.observations) :
      let W := (AC.tryHead sp (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1
      A.envelopes ⊆ W.envelopes ∧ A.observations ⊆ W.observations := by
    dsimp only
    rw [tryHead_envelopes, optimistic_envelopes, tryHead_observations, optimistic_observations]
    exact h
  cases c with
  | tick => exact eq (tick_envelopes ..) (tick_observations ..)
  | proposal =>
    change A.envelopes ⊆ (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.envelopes ∧
      A.observations ⊆ (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.observations
    unfold AC.proposal
    dsimp only
    split <;> exact eq rfl rfl
  | toFG => exact eq rfl rfl
  | restart => exact eq rfl rfl
  | block B => exact call _ (by split <;> exact eq rfl rfl)
  | message m =>
    refine call _ ?_
    cases m <;> simp only [AC.receive] <;> (repeat' split) <;>
      exact ⟨fun _ h => by first | exact h | exact List.mem_cons_of_mem _ h,
        fun _ h => by first | exact h | exact List.mem_cons_of_mem _ h⟩

/-- The payload stamp of an envelope: its slot, root and data. -/
abbrev Envelope.stampId {n : Nat} (P : Envelope n) : SampleObs := ⟨P.slot, P.root, P.payload⟩

/-- Envelope receipts persist, and a new one is stamped now and not rooted at genesis; payload
stamps persist, a new envelope's payload is stamped, and a new payload stamp is stamped now. -/
abbrev Receipts (L U : Local ep p) : Prop :=
  U.time = L.time ∧ L.node.ac.envelopes ⊆ U.node.ac.envelopes ∧
    (∀ x ∈ U.node.ac.envelopes, x ∈ L.node.ac.envelopes ∨
      (x.2 = L.time ∧ x.1.root ≠ ep.genesisRoot)) ∧
    L.node.ac.observations ⊆ U.node.ac.observations ∧
    (∀ x ∈ U.node.ac.envelopes, x ∉ L.node.ac.envelopes →
      ∃ u, (x.1.stampId, u) ∈ U.node.ac.observations) ∧
    ∀ x ∈ U.node.ac.observations, x ∈ L.node.ac.observations ∨ x.2 = L.time

theorem Receipts.of_eq {L U : Local ep p}
    (h : U.node.ac.envelopes = L.node.ac.envelopes) (ht : U.time = L.time)
    (ho : U.node.ac.observations = L.node.ac.observations := by rfl) : Receipts L U := by
  refine ⟨ht, fun _ hx => ?_, fun _ hx => ?_, fun _ hx => ?_, fun _ hx hn => ?_, fun _ hx => ?_⟩
  · rw [h]; exact hx
  · rw [h] at hx; exact Or.inl hx
  · rw [ho]; exact hx
  · rw [h] at hx; exact (hn hx).elim
  · rw [ho] at hx; exact Or.inl hx

theorem Receipts.trans {L U W : Local ep p} (h : Receipts L U) (hu : Receipts U W) :
    Receipts L W := by
  refine ⟨hu.1.trans h.1, fun _ hx => hu.2.1 (h.2.1 hx),
    fun x hx => (hu.2.2.1 x hx).elim (h.2.2.1 x) (fun ht => Or.inr ⟨ht.1.trans h.1, ht.2⟩),
    fun _ hx => hu.2.2.2.1 (h.2.2.2.1 hx), fun x hx hn => ?_,
    fun x hx => (hu.2.2.2.2.2 x hx).elim (h.2.2.2.2.2 x) (fun ht => Or.inr (ht.trans h.1))⟩
  by_cases hU : x ∈ U.node.ac.envelopes
  · obtain ⟨u, hu'⟩ := h.2.2.2.2.1 x hU hn
    exact ⟨u, hu.2.2.2.1 hu'⟩
  · exact hu.2.2.2.2.1 x hx hU

theorem receipts_message (L : Local ep p) (origin) (m : Message p.n) :
    Receipts L (publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  classical
  have h : (publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)).node.ac.envelopes =
      (AC.receive (params L) (eraseState L.node.ac) L.time m).envelopes := onMessage_envelopes L m
  have ho : (publish L origin
      (Goldilocks.Node.onMessage L.key L.node L.time m)).node.ac.observations =
      (AC.receive (params L) (eraseState L.node.ac) L.time m).observations :=
    onMessage_observations L m
  refine ⟨rfl, ?_⟩
  rw [h, ho]
  cases m <;> simp only [AC.receive]
  case envelope P =>
    split
    · exact ⟨fun _ h => h, fun _ hx => Or.inl hx, fun _ h => h, fun _ hx hn => (hn hx).elim,
        fun _ hx => Or.inl hx⟩
    · rename_i hn
      refine ⟨fun _ hx => List.mem_cons_of_mem _ hx, fun x hx =>
        (List.mem_cons.mp hx).elim (fun h => Or.inr ⟨congrArg Prod.snd h,
          h ▸ fun hg => hn (.inr hg)⟩) Or.inl, ?_, fun x hx hx' => ?_, fun x hx => ?_⟩
      · split
        · exact fun _ h => h
        · exact fun _ h => List.mem_cons_of_mem _ h
      · obtain rfl : x = (P, L.time) := (List.mem_cons.mp hx).resolve_right hx'
        split
        · rename_i hs; exact hs
        · exact ⟨L.time, List.mem_cons_self⟩
      · split at hx
        · exact Or.inl hx
        · exact (List.mem_cons.mp hx).elim (fun h => Or.inr (congrArg Prod.snd h)) Or.inl
  all_goals (try split) <;>
    exact ⟨fun _ h => h, fun _ hx => Or.inl hx, fun _ h => h, fun _ hx hn => (hn hx).elim,
      fun _ hx => Or.inl hx⟩

/-- **Every step of the node keeps the receipts.** -/
private theorem receipts_inv (L : Local ep p) : DutyInv AnyObj (Receipts L) where
  pending _ _ _ := trivial
  step {U _ _} s h := by
    cases s with
    | message o m => exact h.trans (receipts_message U o m)
    | block o ds B d =>
      have hB := onBlock_logs (declared U d) B
      exact h.trans (.of_eq (congrArg Prod.fst hB) rfl (congrArg Prod.snd hB))
    | _ => exact h.trans (.of_eq rfl rfl)
  own {U _ _ _} s h := by
    cases s with
    | tick t => exact h.trans (.of_eq (tick_envelopes ..) rfl (tick_observations ..))
    | proposal =>
      have hP : payloadLogs (AC.proposal (params U) (eraseState U.node.ac)
          (eraseFrame (Goldilocks.Node.frame U.node)) U.time).1 = payloadLogs U.node.ac := by
        unfold AC.proposal
        dsimp only
        split <;> rfl
      exact h.trans (.of_eq (congrArg Prod.fst hP) rfl (congrArg Prod.snd hP))
    | _ => exact h.trans (.of_eq rfl rfl)

theorem receipts_release (L : Local ep p) : Receipts L (Family.release L) :=
  (receipts_inv L).release (.of_eq rfl rfl)

theorem receipts_recordOwn (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : Receipts L (Family.recordOwn L o ds) :=
  (receipts_inv L).recordAny (.of_eq rfl rfl)

theorem receipts_act (L : Local ep p) (d : Duty) :
    Receipts (match d with | .receive t => {L with time := t} | _ => L) (Family.act L d).1 := by
  have h (L : Local ep p) (hd : ∀ t, d = .receive t → t = L.time) :
      Receipts L (Family.act L d).1 :=
    (receipts_inv L).act_state (fun _ h => h.trans (.of_eq rfl rfl)) (.of_eq rfl rfl) d
      fun t ht => ⟨.of_eq rfl (hd t ht), fun _ _ _ _ => trivial⟩
  cases d with
  | receive t => exact h {L with time := t} (by simp)
  | _ => exact h L nofun

theorem act_envelopes_mono (L : Local ep p) (d : Duty) :
    L.node.ac.envelopes ⊆ (Family.act L d).1.node.ac.envelopes := by
  have h := receipts_act L d
  cases d <;> exact h.2.1

theorem recordOwn_envelopes_mono (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    L.node.ac.envelopes ⊆ (Family.recordOwn L o ds).node.ac.envelopes :=
  (receipts_recordOwn L o ds).2.1

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

omit [DecidableEq V] in
theorem tick_receive_time {t u : Time}
    (hd : Duty.receive u ∈ (protoOf (epbsFamily ep) E).duties t) : u = t := by
  change Duty.receive u ∈ [Duty.tick t] ++ (if t > 0 ∧ t % (4 * E.ΔAC) = 0 then
    [.propose (t / (4 * E.ΔAC)).toNat] else []) ++
    (if t % (4 * E.ΔAC) = 2 * E.ΔAC then [.offer ((t / (4 * E.ΔAC)).toNat + 1)] else []) ++
    [.receive t, .release, .attest, .retry] at hd
  split_ifs at hd <;> simpa using hd

/-- `Receipts` through an event at `t`, for `U` at any time. -/
private abbrev ReceiptsAt (t : Time) (L U : Local ep p) : Prop :=
  Receipts {L with time := t} {U with time := t}

/-- Receipts through event `i`, including those of the processing of the node's own releases. -/
private theorem receipts_event {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (v : V) (i : Nat) :
    ReceiptsAt (evtTime r i) (Reads.atCut r v i) (Reads.atCut r v (i + 1)) :=
  LogDutyInv.next_cut_valid hv
    (Ok := AnyObj) (I := fun U _ => Receipts {Reads.atCut r v i with time := evtTime r i} U)
    (Q := fun U _ => ReceiptsAt (evtTime r i) (Reads.atCut r v i) U)
    { step := fun s h => (receipts_inv _).step s h
      pending := fun _ _ _ => trivial
      own := fun s _ h => (receipts_inv _).own s h
      start := fun u hu h => h.trans (.of_eq rfl ((hu u (.inr rfl)).trans h.1.symm))
      drain := fun h => h.trans (.of_eq rfl rfl)
      inbox := fun _ _ _ _ _ => trivial }
    ((digestsOk_iff _ _).mpr fun _ _ _ => trivial) (fun h => h.trans (.of_eq rfl h.1.symm))
    (.of_eq rfl rfl) (fun _ => .of_eq rfl rfl) (fun _ => .of_eq rfl rfl)
    (fun _ _ _ _ _ => trivial) (.of_eq rfl rfl)

-- Callers pass `hi`, which the proof does not need.
set_option linter.unusedVariables false in
/-- Envelope receipt stamps persist through each event. Newly added receipts have exactly
the event time, including those added by processing the sender's own release. -/
theorem envelope_step (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (v : V) (i : Nat) (hi : i < ρ.events.length) :
    let before := (Reads.atCut ⟨E, ρ⟩ v i).node.ac.envelopes
    let after := (Reads.atCut ⟨E, ρ⟩ v (i + 1)).node.ac.envelopes
    before ⊆ after ∧ ∀ x ∈ after, x ∈ before ∨ x.2 = ρ.cutTime (i + 1) :=
  have h := receipts_event (r := ⟨E, ρ⟩) hv v i
  ⟨h.2.1, fun x hx => (h.2.2.1 x hx).imp_right And.left⟩

/-- Later event cuts still contain the original envelope receipt, rather than a new stamp. -/
theorem envelope_mono (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid) (v : V)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ ρ.events.length) :
    (Reads.atCut ⟨E, ρ⟩ v i).node.ac.envelopes ⊆ (Reads.atCut ⟨E, ρ⟩ v j).node.ac.envelopes := by
  induction hij with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun _ hx => (envelope_step ρ hv v _ hj).1 (ih (Nat.le_of_succ_le hj) hx)

/-- A durable receipt can be traced back to the cut at its exact stamp. -/
theorem envelope_receipt_cut (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid) (v : V)
    {x : Envelope (Fintype.card V) × Time} {j : Nat} (hj : j ≤ ρ.events.length)
    (hx : x ∈ (Reads.atCut ⟨E, ρ⟩ v j).node.ac.envelopes) :
    ∃ i ≤ j, ρ.cutTime i = x.2 ∧ x ∈ (Reads.atCut ⟨E, ρ⟩ v i).node.ac.envelopes := by
  induction j with
  | zero => exact (List.not_mem_nil hx).elim
  | succ j ih =>
    rcases (envelope_step ρ hv v j hj).2 x hx with hx' | ht
    · obtain ⟨i, hi, hh⟩ := ih (by omega) hx'
      exact ⟨i, hi.trans (Nat.le_succ j), hh⟩
    · exact ⟨j + 1, le_rfl, ht.symm, hx⟩

/-- **Every held envelope's payload is stamped** at the same cut: receiving an envelope stamps
its slot, root and data, and stamps persist. -/
theorem envelope_stamped (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid) (v : V)
    {j : Nat} (hj : j ≤ ρ.events.length) :
    ∀ x ∈ (Reads.atCut ⟨E, ρ⟩ v j).node.ac.envelopes,
      ∃ u, (x.1.stampId, u) ∈ (Reads.atCut ⟨E, ρ⟩ v j).node.ac.observations := by
  induction j with
  | zero => exact fun _ hx => (List.not_mem_nil hx).elim
  | succ j ih =>
    intro x hx
    have h := (receipts_event (r := ⟨E, ρ⟩) hv v j).2
    by_cases hx' : x ∈ (Reads.atCut ⟨E, ρ⟩ v j).node.ac.envelopes
    · obtain ⟨u, hu⟩ := ih (by omega) x hx'
      exact ⟨u, h.2.2.1 hu⟩
    · exact h.2.2.2.1 x hx hx'

/-- A payload stamp retained at a cut was recorded no later than that cut. -/
theorem sample_time_le_cut (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (v : V) {i : Nat} (hi : i ≤ ρ.events.length) {b : PayloadId} {u : Time}
    (h : (b, u) ∈ Reads.samples (Reads.atCut ⟨E, ρ⟩ v i).node.ac) : u ≤ ρ.cutTime i := by
  induction i with
  | zero => exact (List.not_mem_nil h).elim
  | succ i ih =>
    have hm := (sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, ρ⟩ hv
    rcases (receipts_event (r := ⟨E, ρ⟩) hv v i).2.2.2.2.2 _ h with h' | h'
    · exact (ih (by omega) h').trans (hm.cutTime_mono _ _ (Nat.le_succ i) hi)
    · exact h'.le

end Consensus.EpbsGoldilocks

end
