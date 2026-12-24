module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ReleaseCounts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
public import ConsensusLean.Lemmas.Model.Candidates
public import ConsensusLean.Lemmas.Model.Credentials
public import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Lemmas.Model.Accepted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Waiting-builder release checks -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-- Retained headers agree with their reservation slot and are the erased images of
the corresponding FG store entries. -/
def Headers (L : Local ep p) : Prop :=
  ∀ e ∈ L.node.ac.blocks, e.1.slot = e.1.acPayload.bid.slot ∧
    e.1.acPayload.paymentEvidence = [] ∧
    ∃ B, L.node.fg.blocks e.1.root = some B ∧ eraseBlock B = e.1

theorem headers_iff (L : Local ep p) : Headers L ↔
    ∀ e ∈ L.node.ac.blocks, e.1.slot = e.1.acPayload.bid.slot ∧
      e.1.acPayload.paymentEvidence = [] ∧
      ∃ B, L.node.fg.blocks e.1.root = some B ∧ eraseBlock B = e.1 := Iff.rfl

private theorem eraseState_blocks_of_headers {A : State p.n}
    (h : ∀ e ∈ A.blocks, e.1.acPayload.paymentEvidence = []) :
    (eraseState A).blocks = A.blocks := by
  simp only [eraseState]
  conv_rhs => rw [← List.map_id A.blocks]
  apply List.map_congr_left
  rintro ⟨B, t⟩ hB
  have he := h (B, t) hB
  change (eraseBlock B, t) = (B, t)
  congr 1
  cases B
  simp [eraseBlock] at he ⊢
  cases ‹Header p.n›
  simp_all

/-- `Headers` of a node state, whose log also holds the entries `S`. -/
private def Kept {hn : 0 < p.n} (S : List (Beacon p.n × Time)) (st : NodeSt ep p hn) : Prop :=
  (∀ e ∈ st.ac.blocks, e.1.slot = e.1.acPayload.bid.slot ∧ e.1.acPayload.paymentEvidence = [] ∧
    ∃ B, st.fg.blocks e.1.root = some B ∧ eraseBlock B = e.1) ∧ S ⊆ st.ac.blocks

/-- A step logs at most the admitted block that it stores. -/
private theorem kept_inv {hn : 0 < p.n} (S : List (Beacon p.n × Time)) (k : Fin p.n) :
    NodeInv (ep := ep) (hn := hn) k (Kept S) := by
  intro st st' hs ⟨h, hS⟩
  have he : (eraseState st.ac).blocks = st.ac.blocks :=
    eraseState_blocks_of_headers fun e he => (h e he).2.1
  have hl : ∀ B ∈ st.ac.blocks.map Prod.fst, st.fg.blocks B.root ≠ none := by
    rintro _ hB hn
    obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hB
    obtain ⟨-, -, D, hD, -⟩ := h e hm
    cases hn.symm.trans hD
  rcases hs.log hl with ⟨hf, ha⟩ | ⟨B, t, hB, hf, ha⟩
  · have ha : st'.ac.blocks = st.ac.blocks := ha.elim id (·.trans he)
    unfold Kept
    rw [ha, hf]
    exact ⟨h, hS⟩
  · unfold Kept
    rw [ha, hf, he]
    refine ⟨fun e hm => ?_, fun _ hm => List.mem_cons_of_mem _ (hS hm)⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨hB.slot, congrArg (·.acPayload.paymentEvidence) hB.erased.symm, B,
        Function.update_self .., hB.erased⟩
    · obtain ⟨hs, hp, D, hD, heq⟩ := h e hm
      refine ⟨hs, hp, D, ?_, heq⟩
      rwa [Function.update_of_ne fun hr => hl _ (List.mem_map_of_mem hm) (by
        rw [show e.1.root = B.root from hr]; exact hB.fresh)]

private theorem kept_duty (hn : 0 < p.n) (S : List (Beacon p.n × Time)) :
    DutyInv (ep := ep) (p := p) AnyObj fun L => Kept (hn := hn) S L.node :=
  NodeInv.duty (kept_inv S)

private theorem Headers.erase {L : Local ep p} (h : Headers L) :
    (eraseState L.node.ac).blocks = L.node.ac.blocks :=
  eraseState_blocks_of_headers fun e he => (h e he).2.1

theorem headers_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) : Headers (Reads.atCut r v i) := by
  refine ((kept_inv (ep := ep) (hn := Nat.zero_lt_of_lt (r.2.ownKey v).isLt) [] _).stateBefore
    (rho := r.2) (v := v) (fun own => ⟨fun e he => ?_, List.nil_subset _⟩) i).1
  cases List.mem_singleton.mp he
  exact ⟨rfl, rfl, _, ite_eq_left rfl, rfl⟩

/-- Canonical debit attribution only needs one locally retained header per root and a
reservation slot matching its header. Both facts also hold across restarts. -/
theorem retained_headers {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    let blocks := (Reads.atCut r v i).node.ac.blocks.map Prod.fst
    (∀ B ∈ blocks, B.slot = B.acPayload.bid.slot) ∧
    ∀ B ∈ blocks, ∀ C ∈ blocks, B.root = C.root → B = C := by
  have h := headers_atCut r v i
  refine ⟨?_, ?_⟩
  · intro B hB
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
    exact (h e he).1
  · intro B hB C hC hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hC
    obtain ⟨D, hD, hDe⟩ := (h e he).2.2
    obtain ⟨D', hD', hDe'⟩ := (h e' he').2.2
    rw [hr] at hD
    obtain rfl := Option.some.inj (hD.symm.trans hD')
    exact hDe.symm.trans hDe'

/-- The retained AC path uses the same headers as the FG store, with payment evidence erased.
The correspondence holds even for headers pruned from the current frame. -/
theorem retained_header_in_store {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst) :
    ∃ D, (Reads.atCut r v i).node.fg.blocks B.root = some D ∧ eraseBlock D = B := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
  exact (headers_atCut r v i e he).2.2

/-! ## Queued envelopes come from release checks -/

/-- The envelope `P` is queued. -/
private def Queued (L : Local ep p) (P : Envelope p.n) : Prop :=
  ∃ cs, (.data (.ac (.envelope P)), cs) ∈ L.outbox

private theorem not_queued {L : Local ep p} (h : L.outbox = []) (P : Envelope p.n) :
    ¬ Queued L P := by
  rintro ⟨_, hm⟩
  rw [h] at hm
  cases hm

/-- A retained header matches `P`, and a logged check of it allowed the release: for an external
waiting builder the check is timely and reaches the release count. -/
private def QueuedFromCheck (L : Local ep p) (P : Envelope p.n) : Prop :=
  ∃ B ∈ L.node.ac.blocks.map Prod.fst, B.parent.isSome = true ∧
    B.acPayload.bid.builder = P.signer ∧ B.slot = P.slot ∧ B.root = P.root ∧
    ∃ q ∈ L.releaseChecks, q.root = B.root ∧ q.slot = B.slot ∧
      (B.proposer ≠ P.signer → ep.eager P.signer.val = false →
        q.time ≤ 4 * p.ΔAC * q.slot + p.ΔAC + min p.ΔAC (ep.builderDelay : Time) ∧
        releaseCount (min p.n ep.headSeats) ≤ q.signers.card)

open Classical in
/-- Every envelope newly queued by `release` has a matching logged check for the
chosen header. The chosen header, not just its reservation, determines the check. -/
private theorem queued_release {L : Local ep p} {P : Envelope p.n}
    (h : Queued (Family.release L) P) : Queued L P ∨ QueuedFromCheck (Family.release L) P := by
  obtain ⟨cs, hout⟩ := h
  simp only [QueuedFromCheck, release_node]
  simp only [Family.release] at hout ⊢
  split at hout
  · exact .inl ⟨cs, hout⟩
  rename_i B hchosen
  simp only [hchosen]
  refine (List.mem_append.mp hout).imp (⟨cs, ·⟩) fun hout => ?_
  cases List.mem_singleton.mp hout
  split at hchosen
  · contradiction
  have hB := List.mem_filter.mp (List.mem_of_find?_eq_some hchosen)
  have hfields := hB.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hfields
  have hk : B.acPayload.bid.builder = L.key := beq_iff_eq.mp hfields.1.1
  have hslot : B.slot = (params L).slot L.time := hfields.1.2
  refine ⟨B, hB.1, hfields.2, hk, hslot, rfl, _, List.mem_append_left _ (List.mem_reverse.mpr
    (List.mem_map_of_mem (List.mem_filter.mpr hB))), rfl, hslot.symm, fun hext hwait => ?_⟩
  have he := List.find?_some hchosen
  have hchosen' : if B.proposer = L.key then _ else _ := of_decide_eq_true he
  rw (config := {transparency := .default}) [ite_eq_right hext] at hchosen'
  rw (config := {transparency := .default}) [hwait] at hchosen'
  exact hchosen'.2

/-- AC calls emit ballots, never an envelope. -/
private theorem step_emits_ballot {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (c : (epbsAC sp).Call) (P : Envelope sp.n) :
    ∀ e ∈ ((epbsAC sp).step k A Φ t c).2, e.msg ≠ .envelope P := by
  classical
  have head (U : State sp.n) : ∀ e ∈ (AC.tryHead sp U (eraseFrame Φ) t k).2,
      e.msg ≠ .envelope P := fun e he h => by
    obtain ⟨_, hv⟩ := AC.tryHead_emits _ _ _ _ k e he
    cases h.symm.trans hv
  cases c with
  | tick =>
    change ∀ e ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t k).2, _
    unfold AC.tick
    dsimp only
    split_ifs
    all_goals first
      | exact fun _ he => (List.not_mem_nil he).elim
      | exact head _
      | exact fun _ he => List.mem_singleton.mp he ▸ nofun
  | proposal | toFG | restart => exact fun _ he => (List.not_mem_nil he).elim
  | message | block => exact head _

/-- AC calls emit ballots, so publishing them queues no envelope. -/
private theorem queued_publish {L : Local ep p} (o : Option (Object p.n))
    {r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))}
    {P : Envelope p.n} (hr : ∀ l, .ac l ∈ r.2 → ∃ A Φ t c,
      l.emits = ((epbsAC (params L)).step L.key A Φ t c).2)
    (h : Queued (publish L o r) P) : Queued L P := by
  obtain ⟨cs, hm⟩ := h
  refine ⟨cs, (List.mem_append.mp hm).resolve_right fun hm => ?_⟩
  obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
  cases c with
  | fg => cases hm
  | ac l =>
    obtain ⟨A, Φ, t, c, he⟩ := hr l hc
    obtain ⟨e, hm, heq⟩ := List.mem_map.mp hm
    have heq : e.msg = .envelope P := by injection heq with h; injection h with h; injection h
    exact step_emits_ballot A Φ t L.key c P e (he ▸ hm) heq

/-- Handling an object checks no release and queues no envelope. -/
private theorem ingest_checks (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (Family.ingest L o ds).releaseChecks = L.releaseChecks ∧
      ∀ P, Queued (Family.ingest L o ds) P → Queued L P := by
  refine ingest_ind (Q := fun U => U.releaseChecks = L.releaseChecks ∧ ∀ P, Queued U P → Queued L P)
    ⟨rfl, fun _ => id⟩ (fun _ _ _ _ _ => ⟨rfl, fun _ => id⟩) (fun _ _ => ⟨rfl, fun _ => id⟩)
    (fun _ m _ _ _ r => ⟨rfl, fun P h => ?_⟩) (fun _ _ _ _ _ _ _ => ⟨rfl, fun _ => id⟩)
    (fun _ B d _ _ _ _ => ⟨rfl, fun P h => ?_⟩)
  · exact queued_publish (L := {L with seen := o :: L.seen, relay := r}) _ (fun l hl => by
      cases List.mem_singleton.mp hl
      exact ⟨_, _, _, .message m, rfl⟩) h
  · refine queued_publish (L := declared {L with seen := o :: L.seen} d) (some o) (fun l hl => ?_) h
    unfold Goldilocks.Node.onBlock at hl
    split at hl
    · cases hl
    split at hl
    · cases List.mem_singleton.mp hl
    · cases (List.mem_cons.mp hl).resolve_left nofun with
      | head => exact ⟨_, _, _, .block B, rfl⟩
      | tail _ h => cases h

private theorem release_checks_subset (L : Local ep p) :
    L.releaseChecks <:+ (Family.release L).releaseChecks := by
  unfold Family.release
  dsimp only
  split <;> exact ⟨_, rfl⟩

/-- A duty that handles no object checks no release and sends no envelope. -/
private theorem own_checks (L : Local ep p) {d : Duty} (hd : OwnDuty d) :
    (Family.act L d).1.releaseChecks = L.releaseChecks ∧ (Family.act L d).1.outbox = L.outbox ∧
      ∀ P cs, (.data (.ac (.envelope P)), cs) ∉ (Family.act L d).2 := by
  classical
  rcases hd with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl <;> unfold Family.act <;> dsimp only <;>
    repeat' split
  all_goals exact ⟨rfl, rfl, by simp⟩

/-- The headers are retained, and every envelope that is queued or in `S` comes from a check. -/
private def Checked (S : Envelope p.n → Prop) (L : Local ep p) : Prop :=
  Headers L ∧ ∀ P, S P ∨ Queued L P → QueuedFromCheck L P

private theorem Checked.next {S S' : Envelope p.n → Prop} {L U : Local ep p} (h : Checked S L)
    (hr : Kept (hn := Nat.zero_lt_of_lt L.key.isLt) L.node.ac.blocks U.node)
    (hs : L.releaseChecks ⊆ U.releaseChecks)
    (hq : ∀ P, S' P ∨ Queued U P → (S P ∨ Queued L P) ∨ QueuedFromCheck U P) : Checked S' U := by
  refine ⟨hr.1, fun P hP => (hq P hP).elim (fun hP => ?_) id⟩
  obtain ⟨B, hm, hp, hb, hs', hroot, q, hq, hqual⟩ := h.2 P hP
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact ⟨e.1, List.mem_map_of_mem (hr.2 he), hp, hb, hs', hroot, q, hs hq, hqual⟩

private theorem Checked.keep {S : Envelope p.n → Prop} {L : Local ep p} (h : Checked S L) :
    Kept (hn := Nat.zero_lt_of_lt L.key.isLt) L.node.ac.blocks L.node := ⟨h.1, List.Subset.refl _⟩

private theorem Checked.ingest {S : Envelope p.n → Prop} (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (h : Checked S L) : Checked S (Family.ingest L o ds) :=
  h.next ((kept_duty _ _).ingest h.keep trivial) ((ingest_checks L o ds).1 ▸ List.Subset.refl _)
    fun P hP => .inl (hP.imp_right ((ingest_checks L o ds).2 P))

private theorem Checked.release {S : Envelope p.n → Prop} (L : Local ep p) (h : Checked S L) :
    Checked S (Family.release L) :=
  h.next ((kept_duty _ _).release h.keep) (release_checks_subset L).subset fun _ hP =>
    hP.elim (.inl ∘ .inl) fun hP => (queued_release hP).imp_left .inr

private theorem Checked.retry {S : Envelope p.n → Prop} (k : Nat) (L : Local ep p)
    (h : Checked S L) : Checked S (Family.retry k L) :=
  retry_ind (fun _ _ _ h => h) Checked.ingest Checked.release k h

/-- A duty also accounts for the envelopes that it sends. -/
private theorem Checked.act {S : Envelope p.n → Prop} {L : Local ep p} (h : Checked S L)
    (d : Duty) : Checked (fun P => S P ∨ ∃ cs, (.data (.ac (.envelope P)), cs) ∈ (Family.act L d).2)
      (Family.act L d).1 := by
  have drain {U : Local ep p} (hU : Checked S U) (he : Family.act L d = ({U with
      outbox := [], forwards := []}, U.outbox ++ U.forwards.map forwardCandidate)) :
      Checked (fun P => S P ∨ ∃ cs, (.data (.ac (.envelope P)), cs) ∈ (Family.act L d).2)
        (Family.act L d).1 := by
    rw [he]
    exact ⟨hU.1, fun P hP => hU.2 P ((hP.resolve_right (not_queued rfl P)).imp_right fun ⟨cs, h⟩ =>
      ⟨cs, mem_outbox_of_mem_drain h⟩)⟩
  have quiet (hd : OwnDuty d) : Checked (fun P => S P ∨
      ∃ cs, (.data (.ac (.envelope P)), cs) ∈ (Family.act L d).2) (Family.act L d).1 :=
    h.next ((kept_duty _ _).ownDuty h.keep hd) ((own_checks L hd).1 ▸ List.Subset.refl _)
      fun P hP => .inl (hP.imp (·.resolve_right fun ⟨cs, h⟩ => (own_checks L hd).2.2 P cs h)
        fun ⟨cs, h⟩ => ⟨cs, (own_checks L hd).2.1 ▸ h⟩)
  cases d with
  | receive t =>
    exact drain (List.foldlRecOn (motive := Checked S) L.inbox _ (b := {L with
      time := t, inbox := []}) h fun _ hU e _ => process_ind (fun _ _ _ h => h)
        (fun _ _ _ h => h) Checked.ingest Checked.release hU e.1 e.2) rfl
  | release => exact drain (h.release L) rfl
  | retry => exact drain (h.retry _ L) rfl
  | tick t =>
    have hk := (kept_duty _ L.node.ac.blocks).own (.tick L t) h.keep
    refine drain (h.next (S' := S) hk (List.Subset.refl _) fun P hP => ?_) rfl
    refine .inl (hP.imp_right (queued_publish none fun l hl => ?_))
    cases List.mem_singleton.mp hl
    exact ⟨_, _, _, .tick, rfl⟩
  | propose s => exact quiet (.inl ⟨s, rfl⟩)
  | offer s => exact quiet (.inr (.inl ⟨s, rfl⟩))
  | attest => exact quiet (.inr (.inr rfl))

section Released

variable {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

private noncomputable abbrev RunProto := protoOf (epbsFamily ep) r.1

/-- A valid run follows the rules of a run, wherever a lemma needs only those. -/
instance _root_.Consensus.EpbsGoldilocks.coeRules {r : (epbsSystem ep V).Run} :
    CoeOut ((epbsSystem ep V).Valid r) r.2.StructuralValid :=
  ⟨Model.Run.ExecutionValid.toStructuralValid⟩

/-- Every part of an object communicated in a run (released or received by some node) is
observed: it is in the view, after that event, of a node honest then. -/
theorem observed_of_communicated (hv : r.2.StructuralValid)
    {o : Object (Fintype.card V)} (ho : ∃ v t outer,
      (r.2.releases v outer t ∨ r.2.receives v outer t) ∧ o ∈ outer.parts) :
    o ∈ r.2.Observed := by
  obtain ⟨v, t, outer, hcomm, hpart⟩ := ho
  have observe (i : Nat) (e : Event V (Object (Fintype.card V)))
      (he : r.2.events[i]? = some e) (hw : e.node = v)
      (hc : o ∈ r.2.ViewIdx v (i + 1)) : o ∈ r.2.Observed := by
    have ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he
    refine ⟨v, i + 1, hlt, ?_, hc⟩
    change v ∉ r.2.faultyAt (r.2.cutTime (i + 1))
    have hh := hv.honest_only e (hget ▸ List.getElem_mem hlt)
    have ht : r.2.cutTime (i + 1) = e.time := by simp only [Run.cutTime, he]; rfl
    exact fun hf => hh (hw.symm ▸ (ht ▸ hf))
  rcases hcomm with ⟨i, hs, ho⟩ | ⟨i, hi⟩
  · have hc : o ∈ r.2.ViewIdx v (i + 1) :=
      r.2.mem_viewIdx_iff.mpr ⟨i, outer, Nat.lt_succ_self _, Or.inl ⟨t, hs, ho⟩, hpart⟩
    rcases hs with he | ⟨x, he⟩
    · exact observe i (.tick v t) he rfl hc
    · exact observe i (.deliver v x t) he rfl hc
  · exact observe i (.deliver v outer t) hi rfl
      (r.2.mem_viewIdx_iff.mpr ⟨i, outer, Nat.lt_succ_self _, Or.inr ⟨t, hi⟩, hpart⟩)

/-- Root identity determines the full admitted header among observed wire proposals. -/
theorem wire_proposal_unique (hv : r.2.StructuralValid)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {B C : Beacon (Fintype.card V)}
    (hB : WireProposal ep r B) (hC : WireProposal ep r C) (hroot : B.root = C.root) : B = C := by
  obtain ⟨v, t, o, hcomm, x, hx, i, hxi, hxa, hBi⟩ := hB
  obtain ⟨w, u, p, hcomm', y, hy, j, hyj, hya, hCj⟩ := hC
  have ho := observed_of_communicated r hv ⟨v, t, o, hcomm, hx⟩
  have hp := observed_of_communicated r hv ⟨w, u, p, hcomm', hy⟩
  have item_eq (z : Object (Fintype.card V)) (k : Item (Fintype.card V))
      (hm : z.msg = .item k) : z.item? = some k := by
    cases z
    change _ = _ at hm
    cases hm
    rfl
  have hi := item_eq x i hxi
  have hj := item_eq y j hyj
  have hh : r.2.hash i = r.2.hash j := by
    rw [hBi, hCj] at hroot
    change taggedRoot ep.genesisRoot (r.2.hash i) = taggedRoot ep.genesisRoot (r.2.hash j) at hroot
    unfold taggedRoot at hroot
    split_ifs at hroot <;> omega
  have he : i = j := by
    by_contra hne
    exact hnc ⟨i, j, hne, ⟨x, ho, hi⟩, ⟨y, hp, hj⟩, hh⟩
  subst j
  have hs : C.slot = B.slot := by rw [hBi, hCj]; rfl
  have hks := r.2.selected_of_observed ho (Obj.Contains.refl x) hxa
  have hks' := r.2.selected_of_observed hp (Obj.Contains.refl y) hya
  rw [hs] at hks'
  have hcard : (r.2.sel (.proposer B.slot)).card ≤ 1 := by
    have h := hv.selValid (.proposer B.slot)
    change (r.2.sel (.proposer B.slot)).card = min 1 (Fintype.card V) at h
    exact h.le.trans (min_le_left ..)
  have hk := Finset.card_le_one.mp hcard _ hks _ hks'
  rw [hBi, hCj, hk]

/-- The envelopes among the objects `os`. -/
private def EnvIn (os : List (Object (Fintype.card V))) (P : Envelope (Fintype.card V)) : Prop :=
  ∃ o ∈ os, o.msg = .data (.ac (.envelope P))

private theorem checked_eventInd (v : V) (nd : Model.Node (RunProto r)) :
    CallLog.EventInd r.2 v (fun _ => True) nd fun nd R _ cs =>
      Checked (p := pubOf r.1) (EnvIn (R ++ cs)) nd.st where
  record nd R _ c cs d h := by
    erw [CallLog.recordOwnLog_state, List.append_assoc]
    exact recordOwn_ind (L := nd.st) (Checked.ingest (Family.noteProposals nd.st [c] _) _ _ h)
      Checked.release Checked.retry
  skip nd R _ c cs _ h := ⟨h.1, fun P hP => h.2 P (hP.imp_left fun ⟨o, ho, hm⟩ => ⟨o,
    (List.append_subset.mpr ⟨List.subset_append_left _ _, fun _ h =>
      List.mem_append_right _ (List.mem_cons_of_mem _ h)⟩) ho, hm⟩)⟩
  act nd R _ d _ h := by
    erw [CallLog.actLog_state]
    refine ⟨(h.act d).1, fun P hP => (h.act d).2 P (hP.imp_left ?_)⟩
    rintro ⟨o, ho, hm⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact .inl ⟨o, List.mem_append_left _ ho, hm⟩
    · obtain ⟨m, cs, hc, -, -, rfl⟩ := r.2.mem_signedCandidate_msgs.mp ho
      cases (show m = _ from hm)
      exact .inr ⟨cs, hc⟩
  gossip nd R _ t h := by
    refine ⟨h.1, fun P hP => h.2 P (hP.imp_left ?_)⟩
    rintro ⟨o, ho, hm⟩
    refine ⟨o, (List.mem_append.mp ho).elim (List.mem_append_left _) fun ho => ?_, hm⟩
    obtain ⟨mc, hc, rfl⟩ := mem_gossipCandidates.mp ho
    change mc ∈ (if nd.st.relay.isEmpty then []
      else [(.data .forwarded, nd.st.relay)]) at hc
    split at hc
    · cases hc
    · cases List.mem_singleton.mp hc
      cases hm

/-- **From cut to cut**, the envelopes released in between come from checks too. -/
private theorem checked_next (v : V) (i : Nat) (h : Checked (fun _ => False) (Reads.atCut r v i)) :
    ∃ R, Checked (p := pubOf r.1) (EnvIn R) (Reads.atCut r v (i + 1)) ∧
      ∀ t, r.2.SendsAt v i t → r.2.releasesAt i = R := by
  have start {L : Local ep (pubOf r.1)} (h : Checked (fun _ => False) L) : Checked (EnvIn []) L :=
    ⟨h.1, fun P hP => h.2 P (hP.imp_left nofun)⟩
  have ind := checked_eventInd r v (r.2.stateBefore i v)
  have fin {R : List (Object (Fintype.card V))} {L : Local ep (pubOf r.1)}
      (h : Checked (p := pubOf r.1) (EnvIn (R ++ [])) L) : Checked (p := pubOf r.1) (EnvIn R) L :=
    List.append_nil R ▸ h
  refine CallLog.next_cut_released (r := r) (I := fun U R _ => Checked (p := pubOf r.1) (EnvIn R) U)
    (start h) (fun t _ => ?_) (fun o t _ => fin (ind.deliver (fun _ _ => trivial) (start h)))
    fun t _ => ⟨?_, fun P hP => (hP.resolve_right (not_queued rfl P)).elim nofun⟩
  · by_cases hw : r.1.awake v t = true
    · exact fin (ind.tick hw (fun _ _ => trivial) (start h))
    · dsimp only
      rw [CallLog.tickLog_of_asleep hw]
      exact start h
  · exact (kept_inv [] _ _ _ (.call _ t .restart nofun) ⟨h.1, List.nil_subset _⟩).1

private theorem checked_atCut (v : V) (i : Nat) :
    Checked (fun _ => False) (Reads.atCut r v i) := by
  induction i with
  | zero => exact ⟨headers_atCut r v 0, fun P hP => (hP.resolve_right (not_queued rfl P)).elim⟩
  | succ i ih =>
    obtain ⟨R, h, -⟩ := checked_next r v i ih
    exact ⟨h.1, fun P hP => h.2 P (hP.imp_left nofun)⟩

/-- Release checks are never dropped, and each belongs to an actual event's check list. -/
private theorem release_check_source (v : V) (i : Nat) {q : ReleaseCheck (Fintype.card V)}
    (hq : q ∈ (Reads.atCut r v i).releaseChecks) : ∃ j < i, q ∈ Reads.releaseChecksAt r v j := by
  induction i with
  | zero => cases hq
  | succ i ih =>
    let pre := (Reads.atCut r v i).releaseChecks
    let post := (Reads.atCut r v (i + 1)).releaseChecks
    have hs : pre <:+ post := by
      have steps : CallLog.Steps (Reads.atCut r v i) (fun _ _ => True)
          fun (L : Local ep (pubOf r.1)) _ => pre <:+ L.releaseChecks :=
        { note := fun _ _ _ _ h => h
          ingest := fun L _ o ds g _ h => by
            rw [CallLog.ingestLog_state, (ingest_checks L o ds).1]; exact h
          release := fun L _ h => h.trans (release_checks_subset L)
          pop := fun _ _ _ h => h
          take := fun _ _ _ h => h
          drain := fun _ _ h => h
          own := fun L _ d h₁ h₂ h => by
            rw [CallLog.actLog_state]
            cases d with
            | receive t => exact (h₁ t rfl).elim
            | retry => exact (h₂ rfl).elim
            | tick => exact h
            | release => exact h.trans (release_checks_subset L)
            | propose s => rwa [(own_checks L (.inl ⟨s, rfl⟩)).1]
            | offer s => rwa [(own_checks L (.inr (.inl ⟨s, rfl⟩))).1]
            | attest => rwa [(own_checks L (.inr (.inr rfl))).1] }
      exact steps.next_cut (r := r) ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩
        ((CallLog.digestsOk_iff _ _).mpr fun _ _ _ => trivial) (List.suffix_refl _)
        (fun _ _ => List.suffix_refl _) (fun _ => List.suffix_refl _) fun _ => List.suffix_refl _
    change q ∈ post at hq
    rw [← List.suffix_iff_eq_append.mp hs] at hq
    rcases List.mem_append.mp hq with hnew | hold
    · exact ⟨i, Nat.lt_succ_self _, List.mem_reverse.mpr hnew⟩
    · obtain ⟨j, hj, hq⟩ := ih hold
      exact ⟨j, hj.trans (Nat.lt_succ_self _), hq⟩

end Released

/-! ## The held view is covered by a check -/

private theorem stamp_ne_top_source {α : Type} (entries : List (α × Time)) (ok : α → Prop)
    (h : State.stamp entries ok ≠ ⊤) : ∃ e ∈ entries, ok e.1 := by
  classical
  by_contra hn
  apply h
  unfold State.stamp
  refine List.foldlRecOn (motive := fun x => x = ⊤) _ _ rfl ?_
  intro u rfl e he
  exact ite_eq_right (fun ho => (hn ⟨e, he, ho⟩).elim)

private theorem headView_source {n : Nat} (A : State n) (Φ : Frame n) (s : Nat)
    (a : HeadVote n) (ha : a ∈ (A.headView Φ s ⊤).support) :
    (∃ t, (a, t) ∈ A.heads) ∧ A.headStamp Φ a < ⊤ := by
  unfold State.headView Pool.read at ha
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter] at ha
  obtain ⟨⟨⟨w, t⟩, ⟨he, _⟩, hwa⟩, hstamp⟩ := ha
  exact ⟨⟨t, hwa ▸ he⟩, hstamp⟩

private theorem backed_view_retained {L : Local ep p} {B : Beacon p.n}
    (matchRoot : ∀ C ∈ L.node.ac.blocks.map Prod.fst, C.root = B.root → C = B)
    {seats : Finset (Fin p.n)}
    (hne : (exactSigners B seats (fun a => backed L.seen (.head a))
      (L.node.ac.headView (Goldilocks.Node.frame L.node) B.slot ⊤).support).Nonempty) :
    B ∈ L.node.ac.blocks.map Prod.fst ∧ ∃ e ∈ L.node.ac.heads, e.1.slot = B.slot := by
  classical
  obtain ⟨k, hk⟩ := hne
  simp only [exactSigners, Finset.mem_filter] at hk
  obtain ⟨_, a, ha, _, _, hslot, hroot⟩ := hk
  obtain ⟨⟨t, he⟩, hstamp⟩ := headView_source _ _ _ a ha
  unfold State.headStamp at hstamp
  split at hstamp
  swap
  · exact (lt_irrefl _ hstamp).elim
  have hb : State.stamp L.node.ac.blocks (fun C => C.root = a.target.root) < ⊤ := by
    unfold State.targetStamp at hstamp
    split at hstamp
    · exact lt_of_le_of_lt (le_max_left ..) hstamp
    · exact hstamp
  obtain ⟨b, hb, hr⟩ := stamp_ne_top_source _ _ hb.ne
  have hm := List.mem_map_of_mem (f := Prod.fst) hb
  exact ⟨matchRoot b.1 hm (hr.trans hroot) ▸ hm, (a, t), he, hslot⟩

private noncomputable def heldSigners (B : Beacon p.n) (seats : Finset (Fin p.n))
    (L : Local ep p) : Finset (Fin p.n) :=
  exactSigners B seats (fun a => backed L.seen (.head a))
    (L.node.ac.headView (Goldilocks.Node.frame L.node) B.slot ⊤).support

private def Covered (B : Beacon p.n) (seats : Finset (Fin p.n)) (L : Local ep p) : Prop :=
  (heldSigners B seats L).Nonempty → ∃ q ∈ L.releaseChecks,
    q.root = B.root ∧ q.slot = B.slot ∧ q.time ≤ L.time ∧ heldSigners B seats L ⊆ q.signers

open Classical in
/-- A release call checks every retained candidate of its slot, even if the slot has
already been used or the builder has not offered the bid. -/
private theorem release_covers {L : Local ep p} {B : Beacon p.n} {seats : Finset (Fin p.n)}
    (hb : B.acPayload.bid.builder = L.key) (hp : B.parent.isSome = true)
    (hroot : ∀ C ∈ L.node.ac.blocks.map Prod.fst, C.root = B.root → C = B)
    (hheads : ∀ e ∈ L.node.ac.heads, e.1.slot ≤ (params L).slot L.time)
    (hs : (params L).slot L.time ≤ B.slot) : Covered B seats (Family.release L) := by
  have he : heldSigners B seats (Family.release L) = heldSigners B seats L := by
    unfold Family.release
    dsimp only
    split <;> rfl
  intro hn
  rw [he] at hn ⊢
  obtain ⟨hB, e, he', hslot⟩ := backed_view_retained hroot hn
  have hs : B.slot = (params L).slot L.time := (hslot ▸ hheads e he').antisymm hs
  have hmatch : (B.acPayload.bid.builder == L.key &&
      B.slot == (params L).slot L.time && B.parent.isSome) = true := by
    simp [hb, hs, hp]
  rw [show (Family.release L).time = L.time from (release_fields L).2.2.1]
  have hcount (i) (hi : i ∈ heldSigners B seats L) :
      i ∈ ({a ∈ (L.node.ac.headView (Goldilocks.Node.frame L.node)
        ((params L).slot L.time) ⊤).support |
        a.target.root = B.root}).image Ballot.signer := by
    simp only [heldSigners, exactSigners, Finset.mem_filter] at hi
    obtain ⟨_, a, ha, _, hk, _, hr⟩ := hi
    rw [← hs]
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hr⟩, hk⟩
  unfold Family.release
  dsimp only
  split <;>
    exact ⟨_, List.mem_append_left _ (List.mem_reverse.mpr
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨hB, hmatch⟩))), rfl, hs.symm, le_rfl, hcount⟩

/-- Without pooled heads nothing is held. -/
private theorem covered_of_no_heads {L : Local ep p} (B : Beacon p.n) (seats : Finset (Fin p.n))
    (h : L.node.ac.heads = []) : Covered B seats L := by
  rintro ⟨i, hi⟩
  simp only [heldSigners, exactSigners, Finset.mem_filter] at hi
  obtain ⟨_, a, ha, _⟩ := hi
  obtain ⟨⟨u, hu⟩, _⟩ := headView_source _ _ _ a ha
  rw [h] at hu
  cases hu

private theorem Covered.attest {L : Local ep p} {B : Beacon p.n} {seats : Finset (Fin p.n)}
    (h : Covered B seats L) (hh : Headers L) : Covered B seats (Family.act L .attest).1 := by
  have he : eraseState L.node.ac = L.node.ac := by
    cases hA : L.node.ac
    have hb := hh.erase
    simp only [hA, eraseState] at hb ⊢
    rw [hb]
  have hU (st : NodeSt ep p _) (ha : st.ac = eraseState L.node.ac)
      (hf : Goldilocks.Node.frame st = Goldilocks.Node.frame L.node) :
      Covered B seats {L with node := st} := by
    unfold Covered heldSigners at h ⊢
    rwa [ha, he, hf]
  unfold Family.act
  dsimp only
  split
  · exact h
  split
  · exact hU _ rfl rfl
  · split <;> exact hU _ rfl rfl

/-- A call in a slot at most `s` leaves the pooled heads at slots at most `s`. -/
private theorem step_heads {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (i : Fin sp.n) (c : (epbsAC sp).Call) {s : Nat} (ht : sp.slot t ≤ s)
    (h : ∀ e ∈ A.heads, e.1.slot ≤ s) :
    ∀ e ∈ ((epbsAC sp).step i A Φ t c).1.heads, e.1.slot ≤ s := by
  classical
  have receive {A : State sp.n} (h : ∀ e ∈ A.heads, e.1.slot ≤ s) (m : Message sp.n) :
      ∀ e ∈ (AC.receive sp A t m).heads, e.1.slot ≤ s := by
    cases m with
    | head a =>
      simp only [AC.receive, Pool.receive]
      split
      · rename_i htest
        exact List.forall_mem_cons.mpr ⟨htest.2.1.trans ht, h⟩
      · exact h
    | ptc | observation => exact h
    | envelope | bid => dsimp only [AC.receive]; split <;> exact h
  have head {A : State sp.n} (h : ∀ e ∈ A.heads, e.1.slot ≤ s) (Φ : Frame sp.n) :
      ∀ e ∈ (AC.tryHead sp A Φ t i).1.heads, e.1.slot ≤ s := by
    unfold AC.tryHead
    dsimp only
    generalize hw : AC.walk sp A Φ t false = w
    obtain ⟨U, H, d⟩ := w
    have hU : ∀ e ∈ U.heads, e.1.slot ≤ s := by
      rw [show U = (AC.walk sp A Φ t false).1 by rw [hw]]
      exact h
    split
    · exact h
    split
    · exact h
    split
    · exact hU
    rw [AC.optimistic_heads]
    refine receive ?_ _
    exact hU
  have head' {A : State sp.n} (h : ∀ e ∈ A.heads, e.1.slot ≤ s) :
      ∀ e ∈ (AC.tryHead sp (AC.optimistic sp A (eraseFrame Φ) t) (eraseFrame Φ) t i).1.heads,
        e.1.slot ≤ s := head (by rwa [AC.optimistic_heads]) _
  have tick {A : State sp.n} {Φ : Frame sp.n} (h : ∀ e ∈ A.heads, e.1.slot ≤ s) :
      ∀ e ∈ (AC.tick sp A Φ t i).1.heads, e.1.slot ≤ s := by
    unfold AC.tick
    dsimp only
    split
    · exact h
    split
    · exact head h _
    split
    · have hU : ∀ e ∈ (if sp.slot t = 0 then A else
          AC.regular sp A Φ t (sp.slot t - 1)).heads, e.1.slot ≤ s := by
        split
        · exact h
        · unfold AC.regular AC.record
          dsimp only
          split <;> (try split_ifs) <;> exact h
      generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU
      split <;> exact hU
    · exact h
  cases c with
  | message m => exact head' (receive (A := eraseState A) h m)
  | block B => exact head' (by split <;> exact h)
  | toFG => exact h
  | restart => exact fun _ he => (List.not_mem_nil he).elim
  | proposal =>
    change ∀ e ∈ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.heads, _
    unfold AC.proposal
    dsimp only
    split <;> exact h
  | tick => exact tick (A := eraseState A) h

/-! ## What a node has seen -/

def SeenFrom (hash : Item p.n → Nat) (ok : Object p.n → Prop) (L : Local ep p) : Prop :=
  (∀ o ∈ L.seen, ok o) ∧
  (∀ e ∈ L.pending ++ L.inbox, (∀ o ∈ e.1.parts, ok o) ∧ ∀ x ∈ e.2, x.2 = hash x.1) ∧
  (∀ P, L.node.ac.holds P → backed L.seen (.envelope P)) ∧
  ∀ e ∈ L.node.ac.blocks, e.1.parent.isSome = true ∨ e.1.root ≠ ep.genesisRoot →
    ∃ o ∈ L.seen, ∃ i : Item p.n, o.msg = .item i ∧
      o.auth = .signed e.1.proposer (.proposer e.1.slot) ∧
      e.1 = i.beacon ep.genesisRoot (hash i) e.1.proposer

/-- The components of `SeenFrom`: seen objects satisfy `ok`, queued entries have `ok` parts and
true digests, held envelopes are backed by seen objects, and every retained non-genesis header is
the beacon of a seen proposer-signed item at its hash. -/
theorem seenFrom_iff (hash : Item p.n → Nat) (ok : Object p.n → Prop) (L : Local ep p) :
    SeenFrom hash ok L ↔ (∀ o ∈ L.seen, ok o) ∧
  (∀ e ∈ L.pending ++ L.inbox, (∀ o ∈ e.1.parts, ok o) ∧ ∀ x ∈ e.2, x.2 = hash x.1) ∧
  (∀ P, L.node.ac.holds P → backed L.seen (.envelope P)) ∧
  ∀ e ∈ L.node.ac.blocks, e.1.parent.isSome = true ∨ e.1.root ≠ ep.genesisRoot →
    ∃ o ∈ L.seen, ∃ i : Item p.n, o.msg = .item i ∧
      o.auth = .signed e.1.proposer (.proposer e.1.slot) ∧
      e.1 = i.beacon ep.genesisRoot (hash i) e.1.proposer := Iff.rfl

/-- What is asked of a handled object and its digests. -/
private def SeenOk (hash : Item p.n → Nat) (ok : Object p.n → Prop) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Prop := (∀ x ∈ o.parts, ok x) ∧ ∀ x ∈ ds, x.2 = hash x.1

/-- The conditions on the stores in `SeenFrom`, after a step that changes the node only. -/
private theorem SeenFrom.node {hash : Item p.n → Nat} {ok : Object p.n → Prop} {L U : Local ep p}
    (h : SeenFrom hash ok L) (hs : U.seen = L.seen)
    (hq : U.pending ++ U.inbox = L.pending ++ L.inbox)
    (he : ∀ e ∈ U.node.ac.envelopes, e ∈ L.node.ac.envelopes ∨ backed L.seen (.envelope e.1))
    (hb : ∀ e ∈ U.node.ac.blocks, e ∈ L.node.ac.blocks ∨ ∃ o ∈ L.seen, ∃ i : Item p.n,
      o.msg = .item i ∧ o.auth = .signed e.1.proposer (.proposer e.1.slot) ∧
        e.1 = i.beacon ep.genesisRoot (hash i) e.1.proposer) : SeenFrom hash ok U := by
  unfold SeenFrom
  rw [hs, hq]
  exact ⟨h.1, h.2.1, fun P ⟨t, hP⟩ => (he _ hP).elim (fun hP => h.2.2.1 P ⟨t, hP⟩) id,
    fun e hm hp => (hb e hm).elim (fun hm => h.2.2.2 e hm hp) id⟩

/-- No other call changes the log. -/
private theorem acCall_blocks {L : Local ep p} (h : Headers L) (t : Time)
    (c : (epbsAC (params L)).Call) (hc : ∀ B, c ≠ .block B) :
    (Goldilocks.Node.acCall L.key L.node t c).1.ac.blocks = L.node.ac.blocks :=
  (AC.step_blocks (params L) L.key L.node.ac _ t c hc).trans h.erase

/-- A block call logs at most its own block. -/
private theorem onBlock_blocks {L : Local ep p} (h : Headers L) {B : Beacon p.n}
    (hs : ¬ (params L).slot L.time < B.slot) (hB : L.node.fg.blocks B.root = none) :
    ∀ e ∈ (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.blocks,
      e ∈ L.node.ac.blocks ∨ e.1 = eraseBlock B := by
  rcases CallLog.onBlock_cases hs with ⟨-, he⟩ | ⟨fg, -, he⟩ <;> rw [he]
  · exact fun _ => .inl
  · have hnew := AC.step_block_blocks (params L) L.key L.node.ac
      (Goldilocks.Node.frame { L.node with fg := fg }) L.time B (by
        rw [h.erase]
        rintro ⟨C, u, hm, hr⟩
        obtain ⟨-, -, D, hD, -⟩ := h _ hm
        cases hB.symm.trans (hr ▸ hD))
    intro e hm
    rcases List.mem_cons.mp (h.erase ▸ hnew ▸ hm) with rfl | hm
    exacts [.inr rfl, .inl hm]

private theorem receive_envelopes {sp : Goldilocks.AC.ACParams} {A : State sp.n} {t : Time}
    {m : Message sp.n} {e} (he : e ∈ (AC.receive sp A t m).envelopes) :
    e ∈ A.envelopes ∨ m = .envelope e.1 := by
  cases m with
  | envelope P =>
    simp only [AC.receive] at he
    split at he
    · exact .inl he
    · exact (List.mem_cons.mp he).symm.imp_right fun he => by rw [he]
  | bid => simp only [AC.receive] at he; split at he <;> exact .inl he
  | head | ptc | observation => exact .inl he

private theorem SeenFrom.message {hash : Item p.n → Nat} {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom hash ok L) (hh : Headers L) {Ok} {origin} {m : Message p.n}
    (src : Source Ok L origin m) :
    SeenFrom hash ok (publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  have hb : (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.blocks = L.node.ac.blocks :=
    acCall_blocks hh L.time (.message m) nofun
  refine h.node rfl rfl (fun e he => ?_) fun e he => .inl (by rw [← hb]; exact he)
  refine (receive_envelopes (A := eraseState L.node.ac)
    (onMessage_envelopes L m ▸ he)).imp_right fun he => ?_
  obtain ⟨o, _, ho, hm, ha, -⟩ := src.object
  rw [he] at hm ha
  exact ⟨o, src.seen o ho, hm, ha⟩

private theorem SeenFrom.block {hash : Item p.n → Nat} {ok : Object p.n → Prop} {L : Local ep p}
    (h : SeenFrom hash ok L) (hh : Headers L) {o : Object p.n} {ds : List (Item p.n × Nat)}
    {B : Beacon p.n} {d} (ho : o ∈ L.seen) (hds : ∀ x ∈ ds, x.2 = hash x.1)
    (hc : Carries L o ds B d) (hs : ¬ (params L).slot L.time < B.slot) :
    SeenFrom hash ok (publish (declared L d) (some o)
      (Goldilocks.Node.onBlock L.key (declared L d).node L.time B)) := by
  classical
  obtain ⟨i, k, s, dg, hi, ha, hd, rfl, hnew, hslot, -⟩ := hc
  refine h.node rfl rfl (fun e he => .inl (onBlock_envelopes (declared L d) _ ▸ he))
    fun e he => (onBlock_blocks (L := declared L d) hh hs hnew e he).imp_right fun he => ?_
  have hdg : dg = hash i := by
    obtain ⟨l₁, l₂, hEq, _⟩ := List.lookup_eq_some_iff.mp hd
    exact hds (i, dg) (hEq ▸ List.mem_append_right _ List.mem_cons_self)
  subst hdg
  have he : e.1 = i.beacon ep.genesisRoot (hash i) k := he
  exact ⟨o, ho, i, hi, by simpa only [he, Wire.Item.beacon, hslot] using ha, by rw [he]; rfl⟩

private theorem SeenFrom.own {hash : Item p.n → Nat} {ok : Object p.n → Prop} {L U : Local ep p}
    {d ℓ} (h : SeenFrom hash ok L) (hh : Headers L) (s : OwnStep L U d ℓ) :
    SeenFrom hash ok U := by
  have blocks (t) (c : (epbsAC (params L)).Call) (hc) (e)
      (he : e ∈ (Goldilocks.Node.acCall L.key L.node t c).1.ac.blocks) : e ∈ L.node.ac.blocks :=
    acCall_blocks hh t c hc ▸ he
  cases s with
  | tick t => exact h.node rfl rfl (fun e he => .inl (tick_envelopes (params L)
      (eraseState L.node.ac) _ t L.key ▸ he)) fun e he => .inl (blocks t .tick nofun e he)
  | proposal =>
    refine h.node rfl rfl (fun e he => .inl ?_) fun e he =>
      .inl (blocks L.time .proposal nofun e he)
    change e ∈ (AC.proposal (params L) (eraseState L.node.ac) _ L.time).1.envelopes at he
    unfold AC.proposal at he
    dsimp only at he
    split at he <;> exact he
  | toFG =>
    exact h.node rfl rfl (fun _ he => .inl he) fun e he => .inl (blocks L.time .toFG nofun e he)
  | record | offer => exact h

/-- Everything a node handles is `ok` with true digests, so what it keeps is backed. -/
private theorem seen_inv (hash : Item p.n → Nat) (ok : Object p.n → Prop) :
    DutyInv (SeenOk hash ok) fun L : Local ep p => SeenFrom hash ok L ∧ Headers L where
  pending h e he := h.1.2.1 e (List.mem_append_left _ he)
  own {L _ _ _} s h := ⟨h.1.own h.2 s, ((kept_duty (Nat.zero_lt_of_lt L.key.isLt) []).own s
    ⟨h.2, List.nil_subset _⟩).1⟩
  step {L U _} s := by
    classical
    rintro ⟨h, hh⟩
    refine ⟨?_, ((kept_duty (Nat.zero_lt_of_lt L.key.isLt) []).step s.any
      ⟨hh, List.nil_subset _⟩).1⟩
    have queue {pd} (hpd : ∀ e ∈ pd, e ∈ L.pending ∨ SeenOk hash ok e.1 e.2) :
        ∀ e ∈ pd ++ L.inbox, (∀ o ∈ e.1.parts, ok o) ∧ ∀ x ∈ e.2, x.2 = hash x.1 := fun e he =>
      (List.mem_append.mp he).elim (fun he => (hpd e he).elim
        (fun he => h.2.1 e (List.mem_append_left _ he)) id)
        fun he => h.2.1 e (List.mem_append_right _ he)
    cases s with
    | quiet | receipts | relay | attestation | envelope => exact h
    | defer o ds pd ho _ hpd =>
      exact ⟨h.1, queue fun e he => ((hpd e).mp he).imp_right fun he => by rw [he]; exact ho, h.2.2⟩
    | drop e => exact ⟨h.1, queue fun _ he => .inl (List.mem_of_mem_erase he), h.2.2⟩
    | take o ds pd ho _ hpd =>
      have mono {Q : Object p.n → Prop} : (∃ x ∈ L.seen, Q x) → ∃ x ∈ o :: L.seen, Q x :=
        fun ⟨x, hx, hQ⟩ => ⟨x, List.mem_cons_of_mem _ hx, hQ⟩
      exact ⟨List.forall_mem_cons.mpr ⟨ho.1 o (Obj.Contains.refl o), h.1⟩,
        queue fun _ he => .inl (hpd he), fun P hP => mono (h.2.2.1 P hP),
        fun e he hp => mono (h.2.2.2 e he hp)⟩
    | message origin m src => exact h.message hh src
    | block o ds B d ho hds hc _ hs => exact h.block hh ho hds.2 hc hs

section Run

variable {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run) (v : V)

private def Communicated (x : (RunProto r).Object) : Prop :=
  ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts

private abbrev Seen (L : Local ep (pubOf r.1)) : Prop :=
  SeenFrom r.2.hash (Communicated r) L ∧ Headers L

private theorem seenOk_digests {o x : (RunProto r).Object} (hx : x ∈ o.parts)
    (h : ∀ y ∈ o.parts, Communicated r y) :
    SeenOk (p := pubOf r.1) r.2.hash (Communicated r) x (digests r.2.hash o) :=
  ⟨fun y hy => h y (Obj.Contains.trans hx hy), fun _ hy => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; rfl⟩

/-- The start of a receive duty. -/
private theorem Seen.receive {L : Local ep (pubOf r.1)} (h : Seen r L) (t : Time) :
    Seen r {L with time := t, inbox := []} ∧ ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts,
      SeenOk (p := pubOf r.1) r.2.hash (Communicated r) x e.2 :=
  ⟨⟨⟨h.1.1, fun e he => h.1.2.1 e (List.mem_append_left _ (by simpa using he)), h.1.2.2⟩, h.2⟩,
    fun e he x hx => ⟨fun y hy => (h.1.2.1 e (List.mem_append_right _ he)).1 y
      (Obj.Contains.trans hx hy), (h.1.2.1 e (List.mem_append_right _ he)).2⟩⟩

private theorem Seen.act {L : Local ep (pubOf r.1)} (h : Seen r L) (d : Duty) :
    Seen r (Family.act L d).1 :=
  (seen_inv _ _).act_state (fun _ h => h) h d fun t _ => Seen.receive r h t

private theorem Seen.deliver {L : Local ep (pubOf r.1)} (h : Seen r L) {o : (RunProto r).Object}
    (ho : ∀ x ∈ o.parts, Communicated r x) :
    Seen r ((RunProto r).process L o (digests r.2.hash o)) := by
  refine ⟨⟨h.1.1, fun e he => ?_, h.1.2.2⟩, h.2⟩
  change e ∈ L.pending ++ (L.inbox ++ [_]) at he
  rw [← List.append_assoc] at he
  rcases List.mem_append.mp he with he | he
  · exact h.1.2.1 e he
  · cases List.mem_singleton.mp he
    exact seenOk_digests r (Obj.Contains.refl o) ho

/-- All parts of the objects `R` are communicated: so it is for the releases of an event. -/
private def Sent (R : List (RunProto r).Object) : Prop := ∀ o ∈ R, ∀ x ∈ o.parts, Communicated r x

private theorem sent_releases {i : Nat} {t : Time} (h : r.2.SendsAt v i t) :
    Sent r (r.2.releasesAt i) := fun o ho _ hx => ⟨v, t, o, .inl ⟨i, h, ho⟩, hx⟩

private theorem seen_eventInd (nd : Model.Node (RunProto r)) :
    CallLog.EventInd r.2 v (fun _ => True) nd fun nd R _ _ => Sent r R → Seen r nd.st where
  record nd R _ c cs d h hR := by
    erw [CallLog.recordOwnLog_state]
    exact (seen_inv _ _).recordOwn (h fun o ho => hR o (List.mem_append_left _ ho))
      (seenOk_digests r (Obj.Contains.refl c) (hR c (List.mem_append_right _ List.mem_cons_self)))
  skip _ _ _ _ _ _ h := h
  act nd R _ d _ h hR := by
    erw [CallLog.actLog_state]
    exact Seen.act r (h hR) d
  gossip _ _ _ _ h := h

private theorem seen_atCut (i : Nat) : Seen r (Reads.atCut r v i) := by
  induction i with
  | zero =>
    refine ⟨⟨nofun, nofun, fun P ⟨_, h⟩ => (List.not_mem_nil h).elim, fun e he hp => ?_⟩,
      headers_atCut r v 0⟩
    cases List.mem_singleton.mp he
    exact (hp.elim nofun fun h => h rfl : False).elim
  | succ i ih =>
    have ind := seen_eventInd r v (r.2.stateBefore i v)
    refine CallLog.next_cut_cases (r := r) (I := fun U _ => Seen r U) ih (fun t he => ?_)
      (fun o t he => ?_) fun t _ => ?_
    · by_cases hw : r.1.awake v t = true
      · refine ind.tick hw (fun _ _ => trivial) (fun _ => ih) ?_
        have := sent_releases r v (i := i) (t := t) (.inl he)
        simp only [Run.releasesAt, he] at this
        rwa [CallLog.tickLog_state]
      · rw [CallLog.tickLog_of_asleep hw]
        exact ih
    · refine ind.deliver (fun _ _ => trivial)
        (fun _ => Seen.deliver r ih fun x hx => ⟨v, t, o, .inr ⟨i, he⟩, hx⟩) ?_
      have := sent_releases r v (i := i) (t := t) (.inr ⟨o, he⟩)
      simp only [Run.releasesAt, he] at this
      rwa [CallLog.deliverLog_state]
    · exact ⟨⟨ih.1.1, nofun, ih.1.2.2.1, fun e he => ih.1.2.2.2 e (ih.2.erase ▸ he)⟩,
        (kept_inv [] _ _ _ (.call _ t .restart nofun) ⟨ih.2, List.nil_subset _⟩).1⟩

/-! ## Coverage from cut to cut -/

/-- During an event at `t`: the clock is at most `t`, and no head is pooled for a later slot. -/
private def Clocked (k : Fin p.n) (t : Time) (L : Local ep p) : Prop :=
  L.key = k ∧ L.time ≤ t ∧ ∀ e ∈ L.node.ac.heads, e.1.slot ≤ (params L).slot t

private theorem onBlock_heads {L : Local ep p} {B : Beacon p.n} {s : Nat}
    (hs : ¬ (params L).slot L.time < B.slot) (ht : (params L).slot L.time ≤ s)
    (h : ∀ e ∈ L.node.ac.heads, e.1.slot ≤ s) :
    ∀ e ∈ (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.heads, e.1.slot ≤ s := by
  rcases CallLog.onBlock_cases hs with ⟨-, he⟩ | ⟨fg, -, he⟩ <;> rw [he]
  · exact h
  · exact step_heads (sp := params L) L.node.ac _ _ _ (.block B) ht h

private theorem clocked_inv (L₀ : Local ep p) (k : Fin p.n) (t : Time) :
    LogDutyInv L₀ (DutyAt t) AnyObj fun L _ => Clocked k t L where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h
  start u hu h := ⟨h.1, (hu u (.inr rfl)).le, h.2.2⟩
  step {L _ _ _} s h := by
    refine ⟨by cases s <;> exact h.1, by cases s <;> exact h.2.1, ?_⟩
    have ht := params_slot_mono L h.2.1
    cases s with
    | message o m => exact step_heads (sp := params L) _ _ _ _ (.message m) ht h.2.2
    | block o ds B d _ _ _ _ hs =>
      exact onBlock_heads (L := declared L d) hs ht h.2.2
    | _ => exact h.2.2
  own {L _ _ _ _} s hd h := by
    refine ⟨by cases s <;> exact h.1, by cases s <;> exact h.2.1, ?_⟩
    have ht := params_slot_mono L h.2.1
    cases s with
    | tick u =>
      obtain rfl := hd u (.inl rfl)
      exact step_heads (sp := params L) _ _ _ _ .tick le_rfl h.2.2
    | proposal => exact step_heads (sp := params L) L.node.ac _ _ L.key .proposal ht h.2.2
    | _ => exact h.2.2

variable {B : Beacon (Fintype.card V)}

/-- **A release at the slot of a wire proposal covers it.** -/
private theorem release_covers_wire (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) (hB : WireProposal ep r B)
    (hkey : r.2.ownKey v = B.acPayload.bid.builder) {L : Local ep (pubOf r.1)}
    (ht : (params L).slot L.time ≤ B.slot) (h : Clocked (r.2.ownKey v) L.time L)
    (seen : Seen r L) : Covered B (r.2.sel (.c1 B.slot)) (Family.release L) := by
  have proposal := hB
  obtain ⟨_, _, _, _, _, _, i, _, _, hBi⟩ := proposal
  have hg : B.root ≠ ep.genesisRoot := by
    rw [hBi]; change taggedRoot ep.genesisRoot (r.2.hash i) ≠ _
    unfold taggedRoot
    split <;> omega
  refine release_covers (hkey.symm.trans h.1.symm) (by rw [hBi]; rfl) (fun C hC hr => ?_) h.2.2 ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hC
  obtain ⟨x, hx, source⟩ := seen.1.2.2.2 e he (Or.inr (hr ▸ hg))
  obtain ⟨w, u, o, ho, hm⟩ := seen.1.1 x hx
  exact wire_proposal_unique r hv hnc ⟨w, u, o, ho, x, hm, source⟩ hB hr

variable (B) in
/-- The state during an event at `t`. The clock is at `t` in phase `a`, and `B` is covered in phase
`c`, which starts with the release duty. -/
private def Covering (t : Time) (a c : Prop) (nd : Model.Node (RunProto r))
    (R : List (RunProto r).Object) : Prop :=
  Sent r R → Seen r nd.st ∧ Clocked (p := pubOf r.1) (r.2.ownKey v) t nd.st ∧
    (a → nd.st.time = t) ∧ (c → Covered B (r.2.sel (.c1 B.slot)) nd.st)

variable (B) in
/-- Every release at `t` covers `B`. -/
private def ReleaseCovers (t : Time) : Prop := ∀ L : Local ep (pubOf r.1), L.time = t →
  Clocked (p := pubOf r.1) (r.2.ownKey v) t L → Seen r L →
    Covered (p := pubOf r.1) B (r.2.sel (.c1 B.slot)) (Family.release L)

variable {t : Time}

/-- What each step of handling keeps at time `t`. -/
private theorem watch_inv (t : Time) : LocalInv (SeenOk r.2.hash (Communicated r))
    fun L : Local ep (pubOf r.1) =>
      L.time = t ∧ Clocked (p := pubOf r.1) (r.2.ownKey v) t L ∧ Seen r L where
  step {L _ _} s h := ⟨(time_inv t).step s.any h.1,
    (clocked_inv L _ t).step (ℓ := []) s.any h.2.1, (seen_inv _ _).step s h.2.2⟩
  pending h := (seen_inv _ _).pending h.2.2

/-- One duty may set the clock (`receive`) or cover the view (`release`). -/
private theorem Covering.act (check : ReleaseCovers r v B t) {a c a' c' : Prop}
    {nd : Model.Node (RunProto r)} {R}
    (h : Covering r v B t a c nd R) {d : Duty} (hd : DutyAt t d) (ha : a' → a ∨ d = .receive t)
    (hc : c' → a ∧ (d = .release ∨ c ∧ (d = .attest ∨ d = .retry))) :
    Covering r v B t a' c' ⟨(Family.act nd.st d).1, nd.seen⟩ R := by
  intro hR
  obtain ⟨hS, hC, hat, hcov⟩ := h hR
  refine ⟨Seen.act r hS d, ?_, fun h => ?_, fun h => ?_⟩
  · have := (clocked_inv nd.st (r.2.ownKey v) t).act (ℓ := []) hC hd
    erw [CallLog.actLog_state] at this
    exact this
  · refine (congrArg Prod.snd (act_key_time nd.st d)).trans ?_
    rcases ha h with h | rfl
    · cases d with
      | receive u => exact hd u (.inr rfl)
      | _ => exact hat h
    · rfl
  · obtain ⟨h, rfl | ⟨hc', rfl | rfl⟩⟩ := hc h
    · exact check _ (hat h) hC hS
    · exact (hcov hc').attest hS.2
    · have hU := (watch_inv r v t).retry_release nd.st.pending.length ⟨hat h, hC, hS⟩
      change Covered _ _ (Family.retry _ nd.st)
      rcases hU with he | ⟨U, ⟨h₁, h₂, h₃⟩, he⟩ <;> rw [he]
      exacts [hcov hc', check U h₁ h₂ h₃]

private theorem covering_eventInd (check : ReleaseCovers r v B t) (c : Prop)
    (nd : Model.Node (RunProto r)) :
    CallLog.EventInd r.2 v (fun d => DutyAt t d ∧ (c → d = .attest ∨ d = .retry)) nd
      fun nd R _ _ => Covering r v B t True c nd R where
  record nd R _ o cs d h hR := by
    obtain ⟨hS, hC, hat, hcov⟩ := h fun o ho => hR o (List.mem_append_left _ ho)
    have ho := seenOk_digests r (Obj.Contains.refl o)
      (hR o (List.mem_append_right _ List.mem_cons_self))
    erw [CallLog.recordOwnLog_state]
    have h := (watch_inv r v t).recordOwn ⟨hat trivial, hC, hS⟩ ho
    obtain ⟨U, ⟨h₁, h₂, h₃⟩, he⟩ := (watch_inv r v t).recordOwn_release ⟨hat trivial, hC, hS⟩ ho
    exact ⟨h.2.2, h.2.1, fun _ => h.1, fun _ => by
      change Covered _ _ (Family.recordOwn nd.st o _)
      rw [he]
      exact check U h₁ h₂ h₃⟩
  skip _ _ _ _ _ _ h := h
  act nd R _ d hd h := by
    erw [CallLog.actLog_state]
    exact Covering.act r v check h hd.1 (fun _ => .inl trivial)
      fun h => ⟨trivial, .inr ⟨h, hd.2 h⟩⟩
  gossip _ _ _ _ h := h

/-- One selected duty, which may start the next phase. -/
private theorem covering_duty (check : ReleaseCovers r v B t) {a c c' : Prop}
    {nd₀ nd : Model.Node (RunProto r)} {R} {ℓ : List (LogEntry (params nd₀.st))}
    (h : Covering r v B t a c nd R) {d : Duty}
    (hd : DutyAt t d) (ha : a ∨ d = .receive t) (hc : c' → a ∧ d = .release)
    (hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role d)) :
    Covering r v B t True c' (CallLog.dutyStepLog r.2 v nd d).1.1
      (R ++ (CallLog.dutyStepLog r.2 v nd d).1.2) := by
  unfold CallLog.dutyStepLog
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)]
  refine (covering_eventInd r v check c' nd₀).releaseAll (some d) _ _ R ℓ ?_
  erw [CallLog.actLog_state]
  exact Covering.act r v check h hd (fun _ => ha) fun h => ⟨(hc h).1, .inl (hc h).2⟩

/-- The duties from the release duty on, and the gossip. -/
private theorem covering_tail (check : ReleaseCovers r v B t) (hv : (epbsSystem ep V).Valid r)
    {nd₀ nd : Model.Node (RunProto r)} {R} (ℓ : List (LogEntry (params nd₀.st)))
    (h : Covering r v B t True False nd R)
    (ds : List Duty) (hds : ∀ d ∈ ds, d = .attest ∨ d = .retry) :
    let z := (Duty.release :: ds).foldl (fun (z : (CallLog.EngineNode ep r.1 ×
      List (RunProto r).Object) × List (LogEntry (params nd₀.st))) d =>
        let u := CallLog.dutyStepLog r.2 v z.1.1 d
        ((u.1.1, z.1.2 ++ u.1.2), z.2 ++ u.2)) ((nd, R), ℓ)
    let g := CallLog.releaseAllLog r.2 v none z.1.1 (gossipCandidates (RunProto r) z.1.1.st t)
    Covering r v B t True True g.1.1 (z.1.2 ++ g.1.2) := by
  have hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role .release) := by
    change r.2.ownKey v ∈ r.2.sel .builder
    rw [show r.2.sel .builder = Finset.univ from hv.selValid .builder]
    exact Finset.mem_univ _
  have ind := covering_eventInd (B := B) r v check True nd₀
  exact ind.releaseAll none _ _ _ [] (ind.duties ds (fun d hd => ⟨by
    rcases hds d hd with rfl | rfl <;> nofun, fun _ => hds d hd⟩) ((_, _), _)
      (covering_duty r v check (nd₀ := nd₀) (ℓ := ℓ) h nofun (.inl trivial)
        (fun _ => ⟨trivial, rfl⟩) hsel))

/-- A tick: the clock is set from the start, and the duties before the release duty are `before`. -/
private theorem covering_tick (check : ReleaseCovers r v B t) (hv : (epbsSystem ep V).Valid r)
    {nd : Model.Node (RunProto r)} (h : Covering r v B t True False nd [])
    {all before ds : List Duty} (he : all = before ++ .release :: ds)
    (hb : ∀ d ∈ before, DutyAt t d) (hds : ∀ d ∈ ds, d = .attest ∨ d = .retry) :
    let z := CallLog.runDutiesLog r.2 v nd all
    let g := CallLog.releaseAllLog r.2 v none z.1.1 (gossipCandidates (RunProto r) z.1.1.st t)
    Covering r v B t True True g.1.1 (z.1.2 ++ g.1.2) := by
  subst he
  have h₁ := (covering_eventInd r v check False nd).duties before
    (fun d h => ⟨hb d h, nofun⟩) ((nd, []), []) h
  unfold CallLog.runDutiesLog CallLog.foldLog
  rw [List.foldl_append]
  exact covering_tail r v check hv _ h₁ ds hds

private theorem covered_atCut (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hB : WireProposal ep r B) (hkey : r.2.ownKey v = B.acPayload.bid.builder) {i : Nat}
    (hi : i ≤ r.2.events.length)
    (ht : (params (r.2.stateBefore 0 v).st).slot (r.2.cutTime i) ≤ B.slot) :
    Clocked (r.2.ownKey v) (r.2.cutTime i) (Reads.atCut r v i) ∧
      Covered B (r.2.sel (.c1 B.slot)) (Reads.atCut r v i) := by
  induction i with
  | zero => exact ⟨⟨rfl, le_rfl, nofun⟩, covered_of_no_heads _ _ rfl⟩
  | succ i ih =>
    have hle : r.2.cutTime i ≤ r.2.cutTime (i + 1) :=
      ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i (i + 1)
        (Nat.le_succ i) hi
    have hm := params_slot_mono (r.2.stateBefore i v).st hle
    obtain ⟨⟨hk, htime, hheads⟩, hc⟩ := ih (Nat.le_of_succ_le hi) (hm.trans ht)
    have hC : Clocked (r.2.ownKey v) (r.2.cutTime (i + 1)) (Reads.atCut r v i) :=
      ⟨hk, htime.trans hle, fun e he => (hheads e he).trans hm⟩
    have check : ReleaseCovers r v B (r.2.cutTime (i + 1)) := fun L hL h hS =>
      release_covers_wire r v hv hnc hB hkey (hL ▸ ht) (hL ▸ h) hS
    have hS := seen_atCut r v i
    refine CallLog.next_cut_cases (r := r) (I := fun U _ =>
        Clocked (p := pubOf r.1) (r.2.ownKey v) (r.2.cutTime (i + 1)) U ∧
        Covered (p := pubOf r.1) B (r.2.sel (.c1 B.slot)) U) ⟨hC, hc⟩ (fun t he => ?_)
      (fun o t he => ?_) fun t he => ?_ <;>
      obtain rfl : r.2.cutTime (i + 1) = t := evtTime_of_getElem he
    · by_cases hw : r.1.awake v (r.2.cutTime (i + 1)) = true
      swap
      · rw [CallLog.tickLog_of_asleep hw]
        exact ⟨⟨hk, le_rfl, hC.2.2⟩, fun hn => (hc hn).imp fun _ h =>
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans hC.2.1, h.2.2.2.2⟩⟩
      let start : Model.Node (RunProto r) := ⟨(RunProto r).clock (r.2.stateBefore i v).st
        (r.2.cutTime (i + 1)) (mempool r.2.inbox v (r.2.cutTime (i + 1))),
        (r.2.stateBefore i v).seen⟩
      have h₀ : Covering r v B (r.2.cutTime (i + 1)) True False start [] :=
        fun _ => ⟨hS, ⟨hk, le_rfl, hC.2.2⟩, fun _ => rfl, nofun⟩
      obtain ⟨before, hd⟩ : ∃ before, (RunProto r).duties (r.2.cutTime (i + 1)) =
          before ++ .release :: [.attest, .retry] :=
        ⟨_, (List.append_assoc _ [Duty.receive _] _).symm⟩
      have h := covering_tick r v check hv h₀ hd
        (fun d h => duties_at (.inl (hd ▸ List.mem_append_left _ h)))
        fun d hd => (List.mem_cons.mp hd).imp_right List.mem_singleton.mp
      have hR := sent_releases r v (i := i) (.inl he)
      simp only [Run.releasesAt, he] at hR
      rw [← CallLog.tickLog_state] at hR
      unfold CallLog.tickLog at hR ⊢
      dsimp only at hR ⊢
      rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at hR ⊢
      exact ⟨(h hR).2.1, (h hR).2.2.2 trivial⟩
    · let start : Model.Node (RunProto r) := ⟨(RunProto r).process (r.2.stateBefore i v).st o
        (digests r.2.hash o), (r.2.stateBefore i v).seen ++ [o]⟩
      have h₀ : Covering r v B (r.2.cutTime (i + 1)) False False start [] := fun _ =>
        ⟨Seen.deliver r hS fun x hx => ⟨v, _, o, .inr ⟨i, he⟩, hx⟩, hC, nofun, nofun⟩
      have h₁ := covering_duty r v check (nd₀ := r.2.stateBefore i v) (ℓ := []) (c' := False) h₀
        (d := .receive (r.2.cutTime (i + 1))) (by rintro u (h | h) <;> cases h; rfl) (.inr rfl)
        nofun (by
          change r.2.ownKey v ∈ r.2.sel .localDuty
          rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
          exact Finset.mem_univ _)
      have h₂ (ℓ) := covering_tail r v check hv (nd₀ := r.2.stateBefore i v) ℓ h₁ [] nofun
      have hR := sent_releases r v (i := i) (.inr ⟨o, he⟩)
      simp only [Run.releasesAt, he] at hR
      rw [← CallLog.deliverLog_state] at hR
      exact ⟨(h₂ _ hR).2.1, (h₂ _ hR).2.2.2 trivial⟩
    · exact ⟨⟨hk, le_rfl, nofun⟩, covered_of_no_heads _ _ rfl⟩

set_option linter.unusedVariables false in
open Classical in
/-- At the waiting cutoff, a nonempty held view is covered by one actual check for
the wire proposal. Empty held views are below any positive release threshold. -/
theorem heldHeads_below_release (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hB : WireProposal ep r B) (hw : Waiting ep r B) :
    let cutoff := 4 * r.1.ΔAC * B.slot + r.1.ΔAC + min r.1.ΔAC (ep.builderDelay : Time)
    let v := r.2.key B.acPayload.bid.builder
    let n := (r.2.sel (.c1 B.slot)).card
    0 < n → (∀ i < r.2.events.length, ∀ q ∈ Reads.releaseChecksAt r v i,
      q.time ≤ cutoff → q.slot = B.slot → q.root = B.root → q.signers.card < releaseCount n) →
    (heldHeads ep r v cutoff B).card < releaseCount n := by
  intro cutoff v n hn checks
  let i := ((epbsSystem ep V).trace r).endCut cutoff
  have hi : i ≤ r.2.events.length := Nat.findGreatest_le _
  have hd : (0 : Int) < r.1.ΔAC := r.1.ΔAC_pos
  have hm : 0 ≤ min r.1.ΔAC (ep.builderDelay : Time) := le_min hd.le (Int.natCast_nonneg _)
  have hm' : min r.1.ΔAC (ep.builderDelay : Time) ≤ r.1.ΔAC := min_le_left _ _
  have hstart : 4 * r.1.ΔAC * (B.slot : Int) ≤ cutoff := by linarith
  have ht : r.2.cutTime i ≤ cutoff := Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ cutoff)
    (Nat.zero_le r.2.events.length)
    ((mul_nonneg (mul_nonneg (by decide) hd.le) (Int.natCast_nonneg _)).trans hstart)
  have hs : (params (r.2.stateBefore 0 v).st).slot (r.2.cutTime i) ≤ B.slot := by
    refine (params_slot_mono _ ht).trans (ProtocolBlocks.slot_of_mem _ _ hstart ?_).le
    change cutoff < 4 * r.1.ΔAC * ((B.slot + 1 : Nat) : Int)
    push_cast
    linarith
  let L := Reads.atCut r v i
  change (heldSigners B (r.2.sel (.c1 B.slot)) L).card < releaseCount n
  by_cases hne : (heldSigners B (r.2.sel (.c1 B.slot)) L).Nonempty
  · obtain ⟨⟨-, htime, -⟩, hcov⟩ :=
      covered_atCut r v hv hnc hB (r.2.key.symm_apply_apply _) hi hs
    obtain ⟨q, hq, hr, hslot, hle, hkeys⟩ := hcov hne
    obtain ⟨j, hj, hjq⟩ := release_check_source r v i hq
    exact (Finset.card_le_card hkeys).trans_lt (checks j (hj.trans_le hi) q hjq
      (hle.trans (htime.trans ht)) hslot hr)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    unfold releaseCount
    omega

end Run

theorem releaseAll_invariant_digests {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (Q : Local ep (pubOf r.1) → Prop)
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (cs : List (Object (Fintype.card V)))
    (hrec : ∀ s o, o ∈ (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).2 →
      Q s → Q (Family.recordOwn s o (digests (P := protoOf (epbsFamily ep) r.1) r.2.hash o)))
    (h : Q nd.st) : Q (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
      cs).1.st := by
  induction cs generalizing nd with
  | nil => exact h
  | cons c cs ih =>
    simp only [releaseAll] at hrec ⊢
    split
    · rename_i hf
      simp only [hf, ↓reduceIte] at hrec
      exact ih _ (fun s o ho => hrec s o (List.mem_cons_of_mem _ ho))
        (hrec _ c List.mem_cons_self h)
    · rename_i hf
      simp only [hf] at hrec
      exact ih _ hrec h

theorem runDuties_invariant_digests {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (Q : Local ep (pubOf r.1) → Prop)
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (ds : List Duty)
    (hact : ∀ s d, Q s → Q (Family.act s d).1)
    (hrec : ∀ s o, o ∈ (r.2.runDuties v nd ds).2 →
      Q s → Q (Family.recordOwn s o (digests (P := protoOf (epbsFamily ep) r.1) r.2.hash o)))
    (h : Q nd.st) : Q (r.2.runDuties v nd ds).1.st := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons] at hrec ⊢
    apply ih _ (fun s o ho => hrec s o (List.mem_append_right _ ho))
    rw (config := {transparency := .default}) [r.2.dutyStep_msgs] at hrec ⊢
    split
    · rename_i hk
      simp only [hk, ↓reduceIte] at hrec
      exact releaseAll_invariant_digests r v Q _ _
        (fun s o ho => hrec s o (List.mem_append_left _ ho)) (hact _ d h)
    · exact h

/-- Protocol-local signature backing only uses parts from actual network objects. -/
theorem seenFrom_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    SeenFrom r.2.hash (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts)
      (Reads.atCut r v i) := (seen_atCut r v i).1

/-- Every object a node has seen is a part of an object communicated in the run. -/
theorem seen_communicated {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) {x : Object (Fintype.card V)}
    (hx : x ∈ (Reads.atCut r v i).seen) :
    ∃ w t o, (r.2.releases w o t ∨ r.2.receives w o t) ∧ x ∈ o.parts :=
  (seenFrom_atCut r v i).1 x hx

/-- Protocol-local signature backing only uses parts from actual network objects. -/
theorem seen_disclosed {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) {m : Message (Fintype.card V)}
    (hm : backed (Reads.atCut r v i).seen m) : Disclosed ep r m := by
  obtain ⟨x, hx, hmsg, hauth⟩ := hm
  obtain ⟨w, t, o, ho, hp⟩ := (seenFrom_atCut r v i).1 x hx
  exact ⟨w, t, o, ho, x, hp, hmsg, hauth⟩

/-- Envelopes in the AC store entered through authenticated wire ingestion. -/
theorem held_envelope_disclosed {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) {P : Envelope (Fintype.card V)}
    (hP : (Reads.atCut r v i).node.ac.holds P) : Disclosed ep r (.envelope P) :=
  seen_disclosed r v i ((seenFrom_atCut r v i).2.2.1 P hP)

/-- A released envelope comes from a logged check for an actual wire proposal.
For an external waiting builder, that check is timely and reaches the release count. -/
theorem released_envelope_check {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (o : Object (Fintype.card V)) (t : Time)
    (P : Envelope (Fintype.card V)) (hm : o.msg = .data (.ac (.envelope P)))
    (ho : r.2.releases v o t) :
    ∃ B : Beacon (Fintype.card V), WireProposal ep r B ∧ B.acPayload.bid.builder = P.signer ∧
      B.slot = P.slot ∧ B.root = P.root ∧
      ∃ j < r.2.events.length, ∃ q ∈ Reads.releaseChecksAt r v j,
        q.root = B.root ∧ q.slot = B.slot ∧
        (B.proposer ≠ P.signer → ep.eager P.signer.val = false →
          q.time ≤ 4 * (pubOf r.1).ΔAC * q.slot + (pubOf r.1).ΔAC +
            min (pubOf r.1).ΔAC (ep.builderDelay : Time) ∧
          releaseCount (min (Fintype.card V) ep.headSeats) ≤ q.signers.card) := by
  obtain ⟨i, hs, hoi⟩ := ho
  obtain ⟨R, h, hR⟩ := checked_next r v i (checked_atCut r v i)
  obtain ⟨B, hB, hp, hb, hs', hr, q, hq, hqual⟩ := h.2 P (.inl ⟨o, hR t hs ▸ hoi, hm⟩)
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
  have seen := seenFrom_atCut r v (i + 1)
  obtain ⟨x, hx, source⟩ := seen.2.2.2 e he (Or.inl hp)
  obtain ⟨w, u, z, hz, hpart⟩ := seen.1 x hx
  obtain ⟨j, hj, hq'⟩ := release_check_source r v (i + 1) hq
  have hi : i < r.2.events.length := by
    rcases hs with he | ⟨_, he⟩ <;> exact (List.getElem?_eq_some_iff.mp he).1
  exact ⟨e.1, ⟨w, u, z, hz, x, hpart, source⟩, hb, hs', hr, j, by omega, q, hq', hqual⟩

end Consensus.EpbsGoldilocks.Family

end
