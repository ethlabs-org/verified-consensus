module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgAdmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Canonical.Unforgeable
import ConsensusLean.Lemmas.Model.NodeInduction
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

public section

/-! # What a node bids is its mempool

The digest in a bid that a node releases is the transactions it had received (`released_bid`), and
so is the digest in a proposal for which it builds the payload itself (`released_self_bid`). A node
signs a bid only in its offer duty: no other candidate that it queues is a bid (`NoBid`). -/

namespace Consensus.EpbsGoldilocks
open Goldilocks Model Family Wire

variable {ep : EpbsParams}

section Local
variable {p : Model.Public}

private theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x y : α}
    (h : x ∈ if c then [] else [y]) : x = y := by
  split at h
  · cases h
  · exact List.mem_singleton.1 h

/-- No queued candidate is a bid. -/
private def NoBid (L : Local ep p) : Prop :=
  ∀ b cs, ((.data (.ac (.bid b)), cs) : Candidate p.n) ∉ L.outbox

/-- No cut emits a bid. -/
private def BidFree {sp : AC.ACParams} (cs : List (Cut (epbsAC sp))) : Prop :=
  ∀ l, .ac l ∈ cs → ∀ em ∈ l.emits, ∀ b, em.msg ≠ .bid b

private theorem bidFree_call {sp : AC.ACParams} (self : Fin sp.n) (st : NodeState (epbsAC sp))
    (t : Time) (c : (epbsAC sp).Call) : BidFree [(Node.acCall self st t c).2] := by
  intro l hl em hem b hb
  obtain rfl := Cut.ac.inj (List.mem_singleton.1 hl)
  rcases AC.step_emits_self _ self st.ac (Node.frame st) t c em hem with ⟨a, ha, -⟩ | ⟨a, ha, -⟩ <;>
    rw [hb] at ha <;> cases ha

private theorem bidFree_message {sp : AC.ACParams} (self : Fin sp.n) (st : NodeState (epbsAC sp))
    (t : Time) (m : (epbsAC sp).Msg) : BidFree (Node.onMessage self st t m).2 :=
  bidFree_call self st t (.message m)

private theorem bidFree_block {sp : AC.ACParams} (self : Fin sp.n) (st : NodeState (epbsAC sp))
    (t : Time) (B : (epbsAC sp).Blk) : BidFree (Node.onBlock self st t B).2 := by
  unfold Node.onBlock
  split
  · intro l hl; cases hl
  split
  · intro l hl; cases List.mem_singleton.1 hl
  · intro l hl
    rcases List.mem_cons.1 hl with hl | hl
    · cases hl
    · exact bidFree_call self _ t _ l hl

private theorem NoBid.publish {L : Local ep p} (h : NoBid L) (o : Option (Object p.n))
    {r : NodeState (epbsAC (params L)) × List (Cut (epbsAC (params L)))} (hr : BidFree r.2) :
    NoBid (Family.publish L o r) := by
  intro b cs hc
  change _ ∈ L.outbox ++ _ at hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h b cs hc
  · obtain ⟨c, hcr, hc⟩ := List.mem_flatMap.1 hc
    cases c with
    | fg _ => cases hc
    | ac l =>
      obtain ⟨em, hem, he⟩ := List.mem_map.1 hc
      injection he with he
      injection he with he
      injection he with he
      exact hr l hcr em hem b he

private theorem NoBid.ingest {L : Local ep p} (h : NoBid L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : NoBid (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · split
    · apply NoBid.publish
      · exact h
      · exact bidFree_message _ _ _ _
    · exact h
  · split
    · intro b cs hc
      change _ ∈ L.outbox ++ _ at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact h b cs hc
      · simp [Node.onAttestation] at hc
    · exact h
  · exact h
  · split
    · split
      · generalize hU : Family.publish _ _ _ = U
        have hU : NoBid U := by
          rw [← hU]
          apply NoBid.publish
          · exact h
          · exact bidFree_block _ _ _ _
        split
        · exact hU
        · exact hU
      · exact h
    · exact h

private theorem NoBid.release {L : Local ep p} (h : NoBid L) : NoBid (Family.release L) := by
  intro b cs hc
  simp only [Family.release] at hc
  split at hc
  · exact h b cs hc
  · exact h b cs (by simpa using hc)

private theorem NoBid.retry {L : Local ep p} (h : NoBid L) (k : Nat) :
    NoBid (Family.retry k L) := by
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · apply ih
      apply NoBid.release
      apply NoBid.ingest
      exact h

/-- The encoded transactions and the absence of queued bids. -/
private def Quiet (d : Nat) (L : Local ep p) : Prop := L.node.ac.input = d ∧ NoBid L

private theorem Quiet.step {d : Nat} {L : Local ep p} (h : Quiet d L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (k : Local ep p → Nat) :
    Quiet d (Family.retry (k (Family.release (Family.ingest L o ds)))
      (Family.release (Family.ingest L o ds))) := by
  refine ⟨?_, (h.2.ingest o ds).release.retry _⟩
  rw [← localInput_iff, input_retry, input_release, input_ingest, localInput_iff]
  exact h.1

private theorem Quiet.process {d : Nat} {L : Local ep p} (h : Quiet d L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Quiet d (Family.process L o ds) := by
  have h' : Quiet d (Family.noteProposals L o.parts ds) := h
  unfold Family.process
  apply List.foldlRecOn (motive := Quiet d) _ _ h'
  intro U hU x _
  exact hU.step x ds fun W => W.pending.length

private theorem Quiet.recordOwn {d : Nat} {L : Local ep p} (h : Quiet d L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Quiet d (Family.recordOwn L o ds) := by
  have H := Family.recordOwn_ind (Q := fun U => localInput U = d ∧ NoBid U)
    ⟨(input_ingest (Family.noteProposals L [o] ds) o ds).trans ((localInput_iff _).trans h.1),
      NoBid.ingest (L := Family.noteProposals L [o] ds) h.2 o ds⟩
    (fun U h => ⟨(input_release U).trans h.1, h.2.release⟩)
    (fun k U h => ⟨(input_retry U k).trans h.1, h.2.retry k⟩)
  exact ⟨(localInput_iff _).symm.trans H.1, H.2⟩

/-- A duty keeps the input and queues no bid. Only the offer duty signs one, and it is the input. -/
private theorem Quiet.act {d : Nat} {L : Local ep p} (h : Quiet d L) (u : Duty) :
    Quiet d (Family.act L u).1 ∧
      ∀ b cs, ((.data (.ac (.bid b)), cs) : Candidate p.n) ∈ (Family.act L u).2 →
        (∃ s, u = .offer s) ∧ b.digest = d := by
  have drain {U : Local ep p} (hU : Quiet d U) :
      Quiet d ({ U with outbox := [], forwards := [] } : Local ep p) ∧
        ∀ b cs, ((.data (.ac (.bid b)), cs) : Candidate p.n) ∈
          U.outbox ++ U.forwards.map forwardCandidate → (∃ s, u = .offer s) ∧ b.digest = d := by
    refine ⟨⟨hU.1, fun _ _ => List.not_mem_nil⟩, fun b cs hc => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact absurd hc (hU.2 b cs)
    · exact absurd hc not_mem_forwards_ac
  cases u with
  | retry =>
    refine drain ⟨?_, h.2.retry _⟩
    rw [← localInput_iff, input_retry, localInput_iff]
    exact h.1
  | receive t =>
    refine drain ?_
    have h' : Quiet d ({ L with time := t, inbox := [] } : Local ep p) := h
    apply List.foldlRecOn (motive := Quiet d) _ _ h'
    intro U hU e _
    exact hU.process e.1 e.2
  | tick t =>
    have hi : (Family.act L (.tick t)).1.node.ac.input = d := (input_act_tick L t).trans h.1
    exact drain ⟨hi, h.2.publish none (bidFree_call _ _ _ _)⟩
  | release =>
    refine drain ⟨?_, h.2.release⟩
    rw [← localInput_iff, input_release, localInput_iff]
    exact h.1
  | propose s =>
    have hin : (Node.acProposal L.node L.time).1.ac.input = L.node.ac.input := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Node.frame L.node)) L.time).1.input = _
      simp only [AC.proposal]
      split <;> rfl
    simp only [Family.act]
    split
    · exact ⟨⟨hin.trans h.1, h.2⟩, fun b cs hc => by cases hc⟩
    · refine ⟨⟨hin.trans h.1, h.2⟩, fun b cs hc => ?_⟩
      cases List.mem_singleton.1 hc
  | offer s =>
    simp only [Family.act]
    split
    · refine ⟨h, fun b cs hc => ?_⟩
      cases List.mem_singleton.1 hc
      exact ⟨⟨s, rfl⟩, h.1⟩
    · exact ⟨h, fun b cs hc => by cases hc⟩
  | attest =>
    simp only [Family.act]
    split
    · exact ⟨h, fun b cs hc => by cases hc⟩
    split
    · exact ⟨h, fun b cs hc => by cases hc⟩
    · split
      · exact ⟨h, fun b cs hc => by cases hc⟩
      · refine ⟨h, fun b cs hc => ?_⟩
        cases List.mem_singleton.1 hc

/-- A proposal for which the proposer builds the payload itself commits to its own input. -/
private theorem propose_self_bid {L : Local ep p} {s : Nat} {it : Item p.n} {cs}
    (h : (.item it, cs) ∈ (Family.act L (.propose s)).2)
    (hb : it.header.bid.builder = L.node.ac.proposerKey) : it.header.bid.digest = it.input := by
  classical
  simp only [Family.act] at h
  split at h
  · cases h
  · rename_i d hd he
    cases List.mem_singleton.1 h
    change hd.bid.builder = _ at hb
    change hd.bid.digest = L.node.ac.input
    change (AC.proposal (params L) (eraseState L.node.ac)
      (eraseFrame (Node.frame L.node)) L.time).2 = some (d, hd) at he
    simp only [AC.proposal] at he
    split at he
    · cases he
    · cases he
      dsimp only at hb ⊢
      cases hf : ((eraseState L.node.ac).offers.filter fun b => b.slot = (params L).slot L.time ∧
          b.builder ≠ (eraseState L.node.ac).proposerKey).head? with
      | none => rw [Option.getD_none]; rfl
      | some b =>
        rw [hf, Option.getD_some] at hb
        have := (List.mem_filter.1 (List.mem_of_head? hf)).2
        simp only [decide_eq_true_eq] at this
        exact absurd hb this.2

end Local

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

private theorem noBid_stateBefore (rho : Model.Run (epbsFamily ep) E) (v : V) (i : Nat) :
    NoBid (rho.stateBefore i v).st := by
  have act {d : Nat} {L : Local ep (pubOf E)} (h : Quiet d L) (u : Duty) := (h.act u).1
  refine rho.node_induction v (Q := fun _ nd => NoBid nd.st) (fun _ _ => List.not_mem_nil)
    (fun _ _ _ h => h) (fun i t _ h => ?_) (fun i o t _ h => ?_)
    (fun _ _ _ _ _ _ => List.not_mem_nil) i
  · exact (rho.tick_invariant (Quiet (Blocks.encodeTxs (mempool rho.inbox v t))) _ _ _
      (fun _ u _ hU => act hU u) (fun _ o hs _ hU => hU.recordOwn o hs) ⟨rfl, h⟩).2
  · exact (rho.deliver_invariant (Quiet (rho.stateBefore i v).st.node.ac.input) _ _ _ _
      (fun _ u _ hU => act hU u) (fun _ o hs _ hU => hU.recordOwn o hs) ⟨rfl, h⟩).2

/-- **A bid that a node releases is its mempool.** -/
theorem released_bid (rho : Model.Run (epbsFamily ep) E) {u : V} {t : Time}
    {o : Wire.Object (Fintype.card V)} (hr : rho.releases u o t) {b : Bid (Fintype.card V)}
    (hm : o.msg = .data (.ac (.bid b))) : b.digest = Blocks.encodeTxs (mempool rho.inbox u t) := by
  obtain ⟨auth, msg, cs⟩ := o
  change msg = _ at hm
  subst hm
  have act {d : Nat} {L : Local ep (pubOf E)} (h : Quiet d L) (u : Duty) := (h.act u).1
  have candidate {st : Local ep (pubOf E)} {d : Duty}
      (hc : (.mk auth (.data (.ac (.bid b))) cs : Wire.Object (Fintype.card V)) ∈
        rho.signedCandidate u d ((protoOf (epbsFamily ep) E).act st d).2) :
      ((.data (.ac (.bid b)), cs) : Candidate (Fintype.card V)) ∈ (Family.act st d).2 := by
    obtain ⟨r, m, cs', hmem, -, -, he⟩ := (rho.mem_signedCandidate).1 hc
    obtain ⟨⟨m', cs''⟩, hc', hw⟩ := List.mem_map.1 hmem
    cases he
    cases hw
    exact hc'
  rcases rho.releases_provenance hr with ⟨i, -, hd | hg⟩ | ⟨i, q, -, hd | hg⟩
  · obtain ⟨d, -, st, hst, hc⟩ := (rho.dutyCandidate_iff).1 hd
    have hQ : Quiet (Blocks.encodeTxs (mempool rho.inbox u t)) st :=
      hst.invariant (Quiet _) ⟨rfl, noBid_stateBefore rho u i⟩ (fun _ d _ h => act h d)
        fun _ o hs h => h.recordOwn o hs
    exact ((hQ.act d).2 b cs (candidate hc)).2
  · obtain ⟨⟨m, cs'⟩, hmem, he⟩ := (mem_gossipCandidates).1 hg
    cases he
    cases mem_ite_nil hmem
  · obtain ⟨d, hdt, st, hst, hc⟩ := (rho.deliverCandidate_iff).1 hd
    have hQ : Quiet (rho.stateBefore i u).st.node.ac.input st :=
      hst.invariant (Quiet _) ⟨rfl, noBid_stateBefore rho u i⟩ (fun _ d _ h => act h d)
        fun _ o hs h => h.recordOwn o hs
    obtain ⟨⟨s, rfl⟩, -⟩ := (hQ.act d).2 b cs (candidate hc)
    change Duty.offer s ∈ [Duty.receive t, .release] at hdt
    simp at hdt
  · obtain ⟨⟨m, cs'⟩, hmem, he⟩ := (mem_gossipCandidates).1 hg
    cases he
    cases mem_ite_nil hmem

/-- **A payload that a proposer builds itself is its mempool.** -/
theorem released_self_bid (rho : Model.Run (epbsFamily ep) E) {u : V} {j : Nat} {t : Time}
    {o : Wire.Object (Fintype.card V)} (hse : rho.SendsAt u j t) (ho : o ∈ rho.releasesAt j)
    {it : Item (Fintype.card V)} (hm : o.msg = .item it) {k : Fin (Fintype.card V)} {s : Nat}
    (ha : o.auth = .signed k (.proposer s)) (hb : it.header.bid.builder = rho.ownKey u) :
    it.header.bid.digest = Blocks.encodeTxs (mempool rho.inbox u t) := by
  obtain ⟨hpos, rfl, he⟩ := released_proposer_item_tick_at (r := ⟨E, rho⟩) hse ho hm ha
  obtain ⟨-, ⟨args, hmem, -⟩, -, -, reach⟩ :=
    released_item_propose_read (r := ⟨E, rho⟩) hpos he ho hm
  have hQ := reach (fun U => OffersOk U ∧ U.key = rho.ownKey u)
    (fun U d h => ⟨h.1.act d, (congrArg Prod.fst (act_key_time U d)).trans h.2⟩)
    (fun U o ds h => ⟨h.1.recordOwn o ds,
      (congrArg Prod.fst (recordOwn_key_time U o ds)).trans h.2⟩)
    (fun U _ _ h => ⟨(offersOk_iff _).2 ((offersOk_iff U).1 h.1), h.2⟩)
    ⟨offersOk_atCut ⟨E, rho⟩ u j,
      FGProjection.RunCuts.key_stateBefore rho (Fintype.card_pos_iff.mpr ⟨u⟩) j u⟩
  exact (propose_self_bid hmem (hb.trans (hQ.2.symm.trans ((offersOk_iff _).1 hQ.1).1.symm))).trans
    (released_item_input (r := ⟨E, rho⟩) hpos he ho hm)

end Consensus.EpbsGoldilocks
end
