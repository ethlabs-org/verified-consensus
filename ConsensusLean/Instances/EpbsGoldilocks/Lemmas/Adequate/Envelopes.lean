module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd

public section

/-! # Durable envelope receipts -/

namespace Consensus.EpbsGoldilocks

open Model Family

variable {ep : EpbsParams} {p : Public}

theorem optimistic_envelopes (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).envelopes = A.envelopes := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

theorem tryHead_envelopes (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (AC.tryHead sp A Φ t i).1.envelopes = A.envelopes := by
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.envelopes = A.envelopes := by
    rw [← show (AC.walk sp A Φ t false).1.envelopes = A.envelopes from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  exact (optimistic_envelopes ..).trans hU

theorem tick_envelopes (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (AC.tick sp A Φ t i).1.envelopes = A.envelopes := by
  unfold AC.tick
  dsimp only
  split
  · rfl
  split
  · exact tryHead_envelopes ..
  split
  · have hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).envelopes =
        A.envelopes := by
      split
      · rfl
      · unfold AC.regular AC.record
        dsimp only
        split <;> (try split_ifs) <;> rfl
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split <;> exact hU
  · rfl

theorem onBlock_envelopes (L : Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.envelopes = L.node.ac.envelopes := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · rfl
  split
  · rfl
  · rename_i fg hf
    let Φ : Frame p.n := Goldilocks.Node.frame {L.node with fg := fg}
    let A : State p.n := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D, u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C, L.time) :: A.blocks}
    change (AC.tryHead (params L) (AC.optimistic (params L) U (eraseFrame Φ) L.time)
      (eraseFrame Φ) L.time L.key).1.envelopes = _
    refine (tryHead_envelopes ..).trans ((optimistic_envelopes ..).trans ?_)
    dsimp only [U]
    split <;> rfl

theorem onMessage_envelopes (L : Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.envelopes =
      (AC.receive (params L) (eraseState L.node.ac) L.time m).envelopes := by
  let Φ : Frame p.n := Goldilocks.Node.frame L.node
  change (AC.tryHead (params L) (AC.optimistic (params L) (AC.receive (params L)
      (eraseState L.node.ac) L.time m) (eraseFrame Φ) L.time)
    (eraseFrame Φ) L.time L.key).1.envelopes = _
  exact (tryHead_envelopes ..).trans (optimistic_envelopes ..)

theorem optimistic_observations (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).observations = A.observations := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

theorem tryHead_observations (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (AC.tryHead sp A Φ t i).1.observations = A.observations := by
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.observations = A.observations := by
    rw [← show (AC.walk sp A Φ t false).1.observations = A.observations from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  exact (optimistic_observations ..).trans hU

theorem tick_observations (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (AC.tick sp A Φ t i).1.observations = A.observations := by
  unfold AC.tick
  dsimp only
  split
  · rfl
  split
  · exact tryHead_observations ..
  split
  · have hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).observations =
        A.observations := by
      split
      · rfl
      · unfold AC.regular AC.record
        dsimp only
        split <;> (try split_ifs) <;> rfl
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
    split <;> exact hU
  · rfl

private theorem onBlock_observations (L : Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.observations = L.node.ac.observations := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · rfl
  split
  · rfl
  · rename_i fg hf
    let Φ : Frame p.n := Goldilocks.Node.frame {L.node with fg := fg}
    let A : State p.n := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D, u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C, L.time) :: A.blocks}
    change (AC.tryHead (params L) (AC.optimistic (params L) U (eraseFrame Φ) L.time)
      (eraseFrame Φ) L.time L.key).1.observations = _
    refine (tryHead_observations ..).trans ((optimistic_observations ..).trans ?_)
    dsimp only [U]
    split <;> rfl

theorem onMessage_observations (L : Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.observations =
      (AC.receive (params L) (eraseState L.node.ac) L.time m).observations := by
  let Φ : Frame p.n := Goldilocks.Node.frame L.node
  change (AC.tryHead (params L) (AC.optimistic (params L) (AC.receive (params L)
      (eraseState L.node.ac) L.time m) (eraseFrame Φ) L.time)
    (eraseFrame Φ) L.time L.key).1.observations = _
  exact (tryHead_observations ..).trans (optimistic_observations ..)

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

theorem receipts_ingest (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : Receipts L (ingest L o ds) :=
  ingest_ind (.of_eq rfl rfl) (fun _ _ _ _ _ => .of_eq rfl rfl) (fun _ _ => .of_eq rfl rfl)
    (fun _ m _ _ _ _ => receipts_message L (some o) m) (fun _ _ _ _ _ _ _ => .of_eq rfl rfl)
    (fun _ B d _ _ _ _ =>
      .of_eq (onBlock_envelopes (declared L d) B) rfl (onBlock_observations (declared L d) B))

theorem receipts_release (L : Local ep p) : Receipts L (Family.release L) := by
  simp only [Family.release]
  split <;> exact .of_eq rfl rfl

theorem receipts_retry (L : Local ep p) (k : Nat) : Receipts L (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact .of_eq rfl rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact .of_eq rfl rfl
    · rename_i e _
      let U := {L with pending := L.pending.erase e}
      exact ((.of_eq rfl rfl : Receipts L U).trans
        ((receipts_ingest U e.1 e.2).trans (receipts_release _))).trans (ih _)

private theorem receipts_foldl {α : Type} (L : Local ep p) (xs : List α)
    (f : Local ep p → α → Local ep p) (h : ∀ L x, Receipts L (f L x)) :
    Receipts L (xs.foldl f L) := by
  induction xs generalizing L with
  | nil => exact .of_eq rfl rfl
  | cons x xs ih => exact (h L x).trans (ih _)

theorem receipts_process (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : Receipts L (Family.process L o ds) :=
  (.of_eq rfl rfl : Receipts L (Family.noteProposals L o.parts ds)).trans
    (receipts_foldl _ _ _ fun U x =>
      ((receipts_ingest U x ds).trans (receipts_release _)).trans (receipts_retry _ _))

theorem receipts_recordOwn (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : Receipts L (Family.recordOwn L o ds) :=
  Family.recordOwn_ind (Q := Receipts L)
    ((.of_eq rfl rfl : Receipts L (Family.noteProposals L [o] ds)).trans (receipts_ingest _ o ds))
    (fun U h => h.trans (receipts_release U)) (fun k U h => h.trans (receipts_retry U k))

theorem receipts_act (L : Local ep p) (d : Duty) :
    Receipts (match d with | .receive t => {L with time := t} | _ => L) (Family.act L d).1 := by
  cases d with
  | receive t =>
    exact (.of_eq rfl rfl : Receipts {L with time := t} {L with time := t, inbox := []}).trans
      (receipts_foldl _ _ _ (fun U (o, ds) => receipts_process U o ds))
  | release => exact receipts_release L
  | retry => exact receipts_retry _ _
  | tick t => exact .of_eq (tick_envelopes ..) rfl (tick_observations ..)
  | offer s => simp only [Family.act]; split <;> exact .of_eq rfl rfl
  | attest =>
    simp only [Family.act]
    split
    · exact .of_eq rfl rfl
    split
    · exact .of_eq rfl rfl
    · split <;> exact .of_eq rfl rfl
  | propose s =>
    have h : (Goldilocks.Node.acProposal L.node L.time).1.ac.envelopes = L.node.ac.envelopes := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.envelopes = _
      simp only [AC.proposal]
      split <;> rfl
    have ho : (Goldilocks.Node.acProposal L.node L.time).1.ac.observations =
        L.node.ac.observations := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.observations = _
      simp only [AC.proposal]
      split <;> rfl
    simp only [Family.act]
    split <;> exact .of_eq h rfl ho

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

/-- Envelope receipt stamps persist through each event. Newly added receipts have exactly
the event time and are not rooted at genesis, including those added by processing the sender's
own release. -/
private theorem envelope_step_root (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (v : V) (i : Nat) (hi : i < ρ.events.length) :
    let before := (Reads.atCut ⟨E, ρ⟩ v i).node.ac.envelopes
    let after := (Reads.atCut ⟨E, ρ⟩ v (i + 1)).node.ac.envelopes
    let obs := (Reads.atCut ⟨E, ρ⟩ v (i + 1)).node.ac.observations
    before ⊆ after ∧ (∀ x ∈ after, x ∈ before ∨
      (x.2 = ρ.cutTime (i + 1) ∧ x.1.root ≠ ep.genesisRoot)) ∧
      (Reads.atCut ⟨E, ρ⟩ v i).node.ac.observations ⊆ obs ∧
      (∀ x ∈ after, x ∉ before → ∃ u, (x.1.stampId, u) ∈ obs) ∧
      ∀ x ∈ obs, x ∈ (Reads.atCut ⟨E, ρ⟩ v i).node.ac.observations ∨ x.2 = ρ.cutTime (i + 1) := by
  let e := ρ.events[i]
  have he : ρ.events[i]? = some e := List.getElem?_eq_getElem hi
  have ht : ρ.cutTime (i + 1) = e.time := by simp only [Run.cutTime, he]
  let L := (ρ.stateBefore i v).st
  dsimp only [Reads.atCut]
  rw [ρ.stateBefore_succ he, ht]
  have hact (t : Time) (U : Local ep (pubOf E)) (d : Duty) (hu : Receipts {L with time := t} U)
      (hd : ∀ u, d = .receive u → u = t) : Receipts {L with time := t} (Family.act U d).1 := by
    apply hu.trans
    have ha := receipts_act U d
    cases d with
    | receive u =>
      have h := hd u rfl
      subst u
      have ht' : {U with time := t} = U := by cases U; simp_all [Receipts]
      simpa only [ht'] using ha
    | _ => exact ha
  generalize h : e = ev
  have conclude (U : Local ep (pubOf E)) (h : Receipts {L with time := ev.time} U) :
      L.node.ac.envelopes ⊆ U.node.ac.envelopes ∧
        (∀ x ∈ U.node.ac.envelopes, x ∈ L.node.ac.envelopes ∨
          (x.2 = ev.time ∧ x.1.root ≠ ep.genesisRoot)) ∧
        L.node.ac.observations ⊆ U.node.ac.observations ∧
        (∀ x ∈ U.node.ac.envelopes, x ∉ L.node.ac.envelopes →
          ∃ u, (x.1.stampId, u) ∈ U.node.ac.observations) ∧
        ∀ x ∈ U.node.ac.observations, x ∈ L.node.ac.observations ∨ x.2 = ev.time := h.2
  cases ev with
  | tick w t =>
    by_cases hw : v = w
    · subst w
      rw [Run.step, Function.update_self]
      apply conclude
      exact ρ.tick_invariant (fun U => Receipts {L with time := t} U) _ _ _
        (fun U d hd hu => hact t U d hu (fun u he => tick_receive_time (he ▸ hd)))
        (fun U o ds _ hu => hu.trans (receipts_recordOwn U o ds)) (.of_eq rfl rfl)
    · rw [Run.step, Function.update_of_ne hw]
      exact ⟨fun _ hx => hx, fun _ hx => Or.inl hx, fun _ hx => hx, fun _ hx hn => (hn hx).elim,
        fun _ hx => Or.inl hx⟩
  | deliver w o t =>
    by_cases hw : v = w
    · subst w
      rw [Run.step, Function.update_self]
      -- Raw ingress is buffered before the time-carrying receive duty.
      apply conclude
      rw [ρ.deliver_eq]
      let Q := fun U : Local ep (pubOf E) => Receipts {L with time := t} U
      have hrecv : ρ.ownKey v ∈ ρ.sel Role.localDuty := by
        have h := hv.selValid Role.localDuty
        change ρ.sel Role.localDuty = Finset.univ at h
        rw [h]; exact Finset.mem_univ _
      apply releaseAll_invariant (P := protoOf (epbsFamily ep) E) Q _ _ _ _
        (fun U x ds _ hu => hu.trans (receipts_recordOwn U x ds))
      let nd : Model.Node (protoOf (epbsFamily ep) E) :=
        ⟨(protoOf (epbsFamily ep) E).process L o (digests ρ.hash o),
          (ρ.stateBefore i v).seen ++ [o]⟩
      change Q (ρ.runDuties v nd (Duty.receive t :: [Duty.release])).1.st
      have h := ρ.runDuties_cons v nd (Duty.receive t) [Duty.release]
      have hnext : Q (ρ.runDuties v (ρ.dutyStep v nd (.receive t)).1 [.release]).1.st := by
        apply ρ.runDuties_invariant Q v [Duty.release]
        · intro U d hd hu
          cases List.mem_singleton.mp hd
          exact hu.trans (receipts_release U)
        · exact fun U x ds _ hu => hu.trans (receipts_recordOwn U x ds)
        · refine Eq.mpr (congrArg (fun x => Q x.1.st) (ρ.dutyStep_eq v nd (Duty.receive t))) ?_
          simp only [show (protoOf (epbsFamily ep) E).role (.receive t) = .localDuty from rfl,
            hrecv, ↓reduceIte]
          apply releaseAll_invariant (P := protoOf (epbsFamily ep) E) Q _ _ _ _
            (fun U x ds _ hu => hu.trans (receipts_recordOwn U x ds))
          exact receipts_act _ (.receive t)
      exact h.symm ▸ hnext
    · rw [Run.step, Function.update_of_ne hw]
      exact ⟨fun _ hx => hx, fun _ hx => Or.inl hx, fun _ hx => hx, fun _ hx hn => (hn hx).elim,
        fun _ hx => Or.inl hx⟩
  | restart w t =>
    by_cases hw : v = w
    · subst w
      rw [Run.step, Function.update_self]
      exact ⟨fun _ hx => hx, fun _ hx => Or.inl hx, fun _ hx => hx, fun _ hx hn => (hn hx).elim,
        fun _ hx => Or.inl hx⟩
    · rw [Run.step, Function.update_of_ne hw]
      exact ⟨fun _ hx => hx, fun _ hx => Or.inl hx, fun _ hx => hx, fun _ hx hn => (hn hx).elim,
        fun _ hx => Or.inl hx⟩

/-- Envelope receipt stamps persist through each event. Newly added receipts have exactly
the event time, including those added by processing the sender's own release. -/
theorem envelope_step (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (v : V) (i : Nat) (hi : i < ρ.events.length) :
    let before := (Reads.atCut ⟨E, ρ⟩ v i).node.ac.envelopes
    let after := (Reads.atCut ⟨E, ρ⟩ v (i + 1)).node.ac.envelopes
    before ⊆ after ∧ ∀ x ∈ after, x ∈ before ∨ x.2 = ρ.cutTime (i + 1) :=
  have h := envelope_step_root ρ hv v i hi
  ⟨h.1, fun x hx => (h.2.1 x hx).imp_right And.left⟩

/-- Later event cuts still contain the original envelope receipt, rather than a new stamp. -/
theorem envelope_mono (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid) (v : V)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ ρ.events.length) :
    (Reads.atCut ⟨E, ρ⟩ v i).node.ac.envelopes ⊆ (Reads.atCut ⟨E, ρ⟩ v j).node.ac.envelopes := by
  induction j with
  | zero =>
    have h : i = 0 := by omega
    subst i
    exact fun _ hx => hx
  | succ j ih =>
    by_cases h : i ≤ j
    · exact fun _ hx => (envelope_step ρ hv v j hj).1 (ih h (by omega) hx)
    · have h' : i = j + 1 := by omega
      subst i
      exact fun _ hx => hx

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
    have h := envelope_step_root ρ hv v j hj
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
    rcases (envelope_step_root ρ hv v i hi).2.2.2.2 _ h with h' | h'
    · exact (ih (by omega) h').trans (hm.cutTime_mono _ _ (Nat.le_succ i) hi)
    · exact h'.le

/-- The stamp of a held envelope's payload is no later than the envelope's own receipt. -/
theorem envelope_stamped_by (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid) (v : V)
    {j : Nat} (hj : j ≤ ρ.events.length) :
    ∀ x ∈ (Reads.atCut ⟨E, ρ⟩ v j).node.ac.envelopes,
      ∃ u, (x.1.stampId, u) ∈ (Reads.atCut ⟨E, ρ⟩ v j).node.ac.observations ∧ u ≤ x.2 := by
  induction j with
  | zero => exact fun _ hx => (List.not_mem_nil hx).elim
  | succ j ih =>
    intro x hx
    have h := envelope_step_root ρ hv v j hj
    by_cases hx' : x ∈ (Reads.atCut ⟨E, ρ⟩ v j).node.ac.envelopes
    · obtain ⟨u, hu, hle⟩ := ih (by omega) x hx'
      exact ⟨u, h.2.2.1 hu, hle⟩
    · obtain ⟨u, hu⟩ := h.2.2.2.1 x hx hx'
      have ht : x.2 = ρ.cutTime (j + 1) :=
        ((envelope_step ρ hv v j hj).2 x hx).resolve_left hx'
      refine ⟨u, hu, ht ▸ ?_⟩
      rcases h.2.2.2.2 _ hu with h' | h'
      · exact (sample_time_le_cut ρ hv v (by omega) h').trans
          (((sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, ρ⟩ hv).cutTime_mono _ _
            (Nat.le_succ j) hj)
      · exact h'.le

end Consensus.EpbsGoldilocks

end
