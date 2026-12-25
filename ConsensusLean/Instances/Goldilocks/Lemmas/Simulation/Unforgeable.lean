module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Steps
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ReleaseTick
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeDeliveryOrigin

public section

/-! # Own cuts behind released and processed blocks and votes

A block or vote that an engine event releases genuinely comes from a cut of that event, and a
block or AC message processed while its signer is honest comes from an earlier own cut of the
signer. These arguments read only the engine run and its simulating trace. The fault model
enters through premises: the ticking node's honesty at time zero and its proposal's
releasability for a release, and the signer's release analysis for a processed object.
Constant faults (`RunSchedule`) and growing faults (`Growing/Simulation/Blocks`,
`Growing/Simulation/Votes`) supply them. -/

namespace Consensus.Goldilocks.NodeAsChainShape.CanonicalTrace

open Blocks Shape Node

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
variable {O : OutputSchema} {I : Type} [DecidableEq I] [Countable I]
variable {F : ChainShapeFamily O I} {p : Params} {hN : p.n = Fintype.card V}
variable {hn : 1 ≤ Fintype.card V}
variable {A : NodeAC (paramsAtCount p (Fintype.card V) hN hn)}
variable (e : Encoding F E p hN hn A) (rho : Model.Run (compiled F) E)

/-- A block call comes from an own proposal cut or from a decoded delivery part. -/
theorem blockCall_origin {y : Fin (Fintype.card V)} {k : Nat} {b : A.Blk}
    (hc : (simTrace e rho).BlockCallAt y k b) :
    (∃ i v t r, rho.events[i]? = some (.tick v t) ∧ cutMap e rho i ≤ k ∧
      r ∈ eventCuts e rho i ∧ (∃ acc, r.label = .fg (.block b acc)) ∧
      (simTrace e rho).time k = t ∧ (simTrace e rho).OwnBlockAt b.proposer k b) ∨
    ∃ i v o t w, rho.events[i]? = some (.deliver v o t) ∧ cutMap e rho i ≤ k ∧
      (simTrace e rho).time k = t ∧ engineObj e w ∈ o.parts ∧
      decodeBlock e.codec.decode e.codec.carried A.validPayload (Model.digests rho.hash o) w =
        some b := by
  obtain ⟨acc, hn', hl⟩ := hc
  obtain ⟨i, ev, r, he, hstart, hr, hlabel, ht, hnode, hpos, _, _⟩ := labelled_cut_origin e rho hl
  have hm := List.mem_of_getElem? hr
  cases ev with
  | tick v t =>
    rcases mem_eventCuts_tick e rho he hm with ⟨-, hg⟩ | ⟨a, -, st, _, -, hg⟩
    · rw [groupRecs_eq] at hg
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hg
      have hl' := hlabel
      simp only [List.getElem_mapIdx, List.getElem_zip] at hlabel hpos
      obtain ⟨hp, _, _, hk⟩ := Compose.tick_block_cut_fields _ _ _ _ _ _ _
        ((List.getElem?_eq_getElem _).trans (congrArg some hlabel))
      exact Or.inl ⟨i, v, t, _, he, hstart, hm, ⟨acc, hl'⟩, ht,
        ⟨acc, hnode.trans hp.symm, hl⟩, hpos ▸ hk⟩
    · have hc := (mem_groupRecs_fields _ _ _ _ _ _ _ hg).1
      simp [hlabel, exec, onAttestation] at hc
  | deliver v o t =>
    obtain ⟨w, hw, hd⟩ := blockCall_delivered e rho he hm hlabel
    exact Or.inr ⟨i, v, o, t, w, he, hstart, ht, hw, hd⟩
  | restart v t =>
    rw [eventCuts_restart e rho i v t he] at hm
    have hc := (mem_groupRecs_fields _ _ _ _ _ _ _ hm).1
    simp [hlabel, exec, Node.restart, acCall] at hc

end Consensus.Goldilocks.NodeAsChainShape.CanonicalTrace

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape Node
open Consensus.Model (pubOf)
open AC (ACParams Vote Payload)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- A handler's cut is the label of a cut of its group, at the same position. -/
private theorem group_cut {sp : ACParams} {pr : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {y : Fin sp.n}
    {st : NodeState (goldilocksNode sp)} {t : Time} (id : Nat) {e : Event (goldilocksNode sp)}
    {c : Cut (goldilocksNode sp)} (hc : c ∈ (exec pr dg y st t e).2) :
    ∃ r ∈ groupRecs pr dg y st t id e, r.label = c ∧
      (exec pr dg y st t e).2[r.pos]? = some c := by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc
  have hm' : m < (groupRecs pr dg y st t id e).length := by rwa [length_groupRecs]
  obtain ⟨-, -, -, hpos, hlab⟩ := getElem_groupRecs pr dg y st t id e m hm'
  exact ⟨_, List.getElem_mem hm', hlab, by rw [hpos, List.getElem?_eq_getElem hm]⟩

/-- A cut of an engine event is a call of the trace before the event's end cut. -/
private theorem call_of_mem_eventCuts {i : Nat} {ev} (he : rho.events[i]? = some ev)
    {r : CutRec (S.params (pubOf E) hn)} (hr : r ∈ eventCuts S rho hn i) :
    ∃ k < cutMap S rho hn (i + 1), (simTrace S rho hn).CallAt (rho.ownKey ev.node) k r.label ∧
      (simTrace S rho hn).pos k = r.pos := by
  have hnode := (mem_eventCuts S rho hn he hr).2.1
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hr
  have hk := allCuts_getElem?_add S rho hn i m (List.getElem?_eq_some_iff.mp he).1 hm
  rw [List.getElem?_eq_getElem hm] at hk
  refine ⟨cutMap S rho hn i + m, by rw [cutMap_succ]; omega, ⟨?_, ?_⟩, ?_⟩
  · rw [simTrace_node, hk]; exact hnode
  · rw [simTrace_label, hk]; rfl
  · rw [simTrace_pos, hk]; rfl

/-- A signed release that is neither a forward nor an attestation is an own block of a tick cut
of its event, or a vote that a cut of its event emits. Premises as for `released_block_cut_of`. -/
private theorem release_origin (hv : rho.ExecutionValid)
    {i : Nat} {v : V} {t : Time} (hs : rho.SendsAt v i t)
    (hv' : rho.events[i]? = some (.tick v t) → v ∉ rho.faultyAt 0)
    (hpre : rho.events[i]? = some (.tick v t) →
      ∀ s (hs : 0 < s), (skeleton (pubOf E) S.vote).proposeAt t = [.propose s hs] →
        rho.ownKey v ∈ rho.sel (.proposer s) → ∀ par info cs,
        (propose (shapeOf S hn (preNode S rho v (rho.stateBefore i v) t)) s).2 =
          some (par, info, cs) →
        ∀ o ∈ cs, o ∈ Model.closure (preNode S rho v (rho.stateBefore i v) t).seen)
    {o : (Model.protoOf (compiled (goldilocks S)) E).Object} (ho : o ∈ rho.releasesAt i)
    (hsigned : o.auth ≠ .none)
    (hvote : ∀ b, o.msg = .data b → ∃ m : Vote (Fintype.card V), b = .vote (encodeVote m)) :
    (∃ C : Blk (S.params (pubOf E) hn), o = blockObj (S.params (pubOf E) hn) C ∧
      C.parent ≠ none ∧ C.RootOk (digestOf S rho) ∧
      ∃ k < cutMap S rho hn (i + 1), (simTrace S rho hn).OwnBlockAt C.proposer k C) ∨
    ∃ m : Vote (Fintype.card V), o = pollObj S rho v (.vote (encodeVote m)) ∧
      ∃ k < cutMap S rho hn (i + 1), (simTrace S rho hn).EmitAt (rho.ownKey v) k m := by
  have hnil := outbox_empty S rho hn hv v i
  have hflush : ∀ st, o ∉ relFlush S rho hn v st t := by
    intro st h
    rw [relFlush_eq] at h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    simpa using hvote _ rfl
  rcases hs with he | ⟨x, he⟩
  · by_cases hp : (S.params (pubOf E) hn).toParams.IsPublic t
    · obtain ⟨_, _, Q, R4, F, G, hr, _, _, hF, hG, _, hQ, hR4, _⟩ :=
        tick_public_analysis S rho hn hv (hv' he) he hp (hpre he)
      have hsrc : o ∈ R4 ∨ ∃ b ∈ Q, o = pollObj S rho v b := by
        simp only [hr, hnil, List.head?_nil, relHead_eq S rho v none, Option.elim_none,
          List.nil_append, List.mem_append] at ho
        rcases ho with ((ho | (ho | ho) | ho) | ho) | ho
        · exact Or.inl ho
        · obtain ⟨b, hb, heq⟩ := mem_relHead S rho ho
          exact Or.inr ⟨b, List.mem_of_mem_head? hb, heq⟩
        · rcases hF _ ho with ⟨τ, cs, rfl⟩ | ⟨τ, m, w, rfl⟩ <;> simpa using hvote _ rfl
        · exact (hflush _ ho).elim
        · obtain ⟨b, hb, heq⟩ := mem_relHead S rho ho
          exact Or.inr ⟨b, List.mem_of_mem_tail (List.mem_of_mem_head? hb), heq⟩
        · exact (hsigned (hG _ ho)).elim
      have hrec {r} (h : r ∈ groupRecs _ _ _ _ _ _ _) := call_of_mem_eventCuts S rho hn he
        (eventCuts_tick_public S rho hn i v t he hp ▸ List.mem_append_left _ h)
      rcases hsrc with ho | ⟨b, hb, rfl⟩
      · rw [hR4] at ho
        obtain ⟨C, acc, hc, rfl⟩ := mem_blockObjs.mp ho
        obtain ⟨r, hr, hl, hpos⟩ := group_cut (Nat.pair i 0) hc
        obtain ⟨hself, hroot, hpar, h0⟩ := Compose.tick_block_cut_fields _ _ _ _ _ _ _ hpos
        obtain ⟨k, hk, hcall, hkpos⟩ := hrec hr
        exact Or.inl ⟨C, rfl, hpar, hroot, k, hk, ⟨acc, hself ▸ hl ▸ hcall⟩, hkpos ▸ h0⟩
      · obtain ⟨m, rfl⟩ := hvote b rfl
        rw [hQ, List.mem_append] at hb
        obtain ⟨ℓ, hc, hem⟩ := mem_emitted.mp <| hb.resolve_right fun h => by
          split at h <;> simp [vote_not_mem_attBodies] at h
        obtain ⟨r, hr, hl, -⟩ := group_cut (Nat.pair i 0) hc
        obtain ⟨k, hk, hcall, -⟩ := hrec hr
        exact Or.inr ⟨m, rfl, k, hk, ℓ, hl ▸ hcall, hem⟩
    · rcases tick_other_releases S rho hn hv (hv' he) he hp _ ho with h | h | h
      · obtain ⟨b, hb, _⟩ := mem_relHead S rho h
        simp [hnil] at hb
      · exact (hflush _ h).elim
      · exact (hsigned h).elim
  · have hnow : (stateAt S rho hn v i).now = t :=
      (now_eq_lastClock S rho hn hv v i).trans (lastClock_of_deliver S rho hv v he)
    simp only [Model.Run.releasesAt, he, Model.Run.deliver,
      deliverDuties_eq S t (hv.in_horizon _ (List.mem_of_getElem? he)).1] at ho
    rcases List.mem_append.mp ho with ho | ho
    · erw [Model.Run.runDuties_cons, Model.Run.runDuties_nil, List.append_nil] at ho
      rcases dutyStep_poll_sub S rho hn v _ _ _ ho with
        ⟨b, hb, rfl⟩ | ⟨τ, cs, rfl⟩ | ⟨τ, m, w, -, rfl⟩ | ⟨a, -, rfl⟩
      · have hf : (process (stateAt S rho hn v i) x (Model.digests rho.hash x)).fgDue = false :=
          (process_fgDue _ _ _).trans (fgDue_eq_false S rho hn v i)
        change (pollPre (process ((rho.stateBefore i v).st.1 hn) x
          (Model.digests rho.hash x)) (S.release (pubOf E))).outbox.head? = some b at hb
        rw [← stateAt_eq S rho hn v i, pollPre_eq, hf] at hb
        replace hb := List.mem_of_mem_head? hb
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        rw [process_outbox_eq (stateAt S rho hn v i) x (Model.digests rho.hash x)] at hb
        rcases process_outbox_source (runProposer S rho hn) (digestOf S rho)
          (Model.digests rho.hash x) t i _ (stateAt S rho hn v i) 0
          hnow _ hb with hb | ⟨r, hr, ℓ, hl, em, hem, rfl⟩
        · simp [hnil] at hb
        · rw [self_eq_ownKey S rho hn v i] at hr
          obtain ⟨k, hk, hcall, -⟩ := call_of_mem_eventCuts S rho hn he
            ((eventCuts_deliver S rho hn i v x t he).symm ▸ hr)
          exact Or.inr ⟨em.msg, rfl, k, hk, ℓ, hl ▸ hcall, em, hem, rfl⟩
      all_goals simpa using hvote _ rfl
    · exact (hsigned (gossip_unsigned S rho _ _ _ _ ho)).elim

/-- A block that an engine event releases genuinely is an own block of a tick cut of that
event. Premises: `hv'`, a ticking node is honest at time zero; `hpre`, its proposal carries
only objects it has seen (`preNode_releasable` for constant faults, `preNode_releasable_at`
for growing faults); `huniq`, `B` is the only rooted block with a parent that has its wire
object (`blockObj_fields`). -/
theorem released_block_cut_of (hv : rho.ExecutionValid)
    {i : Nat} {v : V} {t : Time} (hs : rho.SendsAt v i t)
    (hv' : rho.events[i]? = some (.tick v t) → v ∉ rho.faultyAt 0)
    (hpre : rho.events[i]? = some (.tick v t) →
      ∀ s (hs : 0 < s), (skeleton (pubOf E) S.vote).proposeAt t = [.propose s hs] →
        rho.ownKey v ∈ rho.sel (.proposer s) → ∀ par info cs,
        (propose (shapeOf S hn (preNode S rho v (rho.stateBefore i v) t)) s).2 =
          some (par, info, cs) →
        ∀ o ∈ cs, o ∈ Model.closure (preNode S rho v (rho.stateBefore i v) t).seen)
    {B : Blk (S.params (pubOf E) hn)}
    (huniq : ∀ C : Blk (S.params (pubOf E) hn), C.parent ≠ none →
      C.RootOk (digestOf S rho) →
      blockObj (S.params (pubOf E) hn) (binding := S.vote) B =
        blockObj (S.params (pubOf E) hn) C → B = C)
    (hb : blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i) :
    ∃ k < cutMap S rho hn (i + 1), (simTrace S rho hn).OwnBlockAt B.proposer k B := by
  rcases release_origin S rho hn hv hs hv' hpre hb nofun nofun with
    ⟨C, heq, hpar, hroot, hk⟩ | ⟨m, heq, _⟩
  · exact huniq C hpar hroot heq ▸ hk
  · cases congrArg Model.Obj.msg heq

/-- A block that a node processes at cut `k`, while its proposer is honest at the cut's time,
is the proposer's own block at or before `k`. Premise `hrel`: a release of the block's wire
object at an engine event of the proposer comes from an own block cut of that event
(`released_block_cut_of`, with the fault model's premises). -/
theorem blockCall_ownBlock_of_released (hv : rho.ExecutionValid) {y : Fin (Fintype.card V)}
    {k : Nat} {B : Blk (S.params (pubOf E) hn)} (hc : (simTrace S rho hn).BlockCallAt y k B)
    (hhon : rho.key B.proposer ∉ rho.faultyAt ((simTrace S rho hn).time k))
    (hrel : ∀ {j t}, rho.SendsAt (rho.key B.proposer) j t → B.parent ≠ none →
      B.RootOk (digestOf S rho) → blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt j →
      ∃ q < cutMap S rho hn (j + 1), (simTrace S rho hn).OwnBlockAt B.proposer q B) :
    ∃ j ≤ k, (simTrace S rho hn).OwnBlockAt B.proposer j B := by
  obtain ⟨htr, hcut⟩ := simTrace_encoding S rho hn
  rcases NodeAsChainShape.CanonicalTrace.blockCall_origin _ rho (htr ▸ hc) with
    ⟨_, _, _, _, _, _, _, _, _, hown⟩ | ⟨i, v, o, t, w, he, hk, ht, hw, hd⟩
  · exact ⟨k, le_rfl, htr ▸ hown⟩
  · rw [← hcut] at hk
    rw [htr, ht] at hhon
    -- the carried object is `B`'s canonical object, and the digests of `o` root `B`
    have hd := traceEncoding_induction S hn (fun e _ => ∀ w,
      NodeAsChainShape.decodeBlock e.codec.decode e.codec.carried
        (goldilocksNode (S.params (pubOf E) hn)).validPayload (Model.digests rho.hash o) w =
          some B →
      decodeBlock (S.params (pubOf E) hn) (Model.digests rho.hash o)
        (NodeAsChainShape.CanonicalTrace.engineObj e w) = some B) (fun _ _ h => by
      rw (config := { transparency := .default })
        [NodeAsChainShape.CanonicalTrace.engineObj_eq, cast_eq]
      exact h) w hd
    rw [eq_blockObj_of_decodeBlock hd] at hw
    obtain ⟨hroot, hpar, -⟩ := decodeBlock_wire hd
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hpar
    rw [rootOf_digests_of_mem S rho o (headerOf (S.params (pubOf E) hn) B)
      (List.mem_filterMap.mpr ⟨_, hw, rfl⟩), Option.map_some, Option.some.injEq] at hroot
    have hdg : B.RootOk (digestOf S rho) := by
      rw [digestOf_eq]
      change B.root = dgOf rho.hash S.genesisRoot B.parent B.slot B.input B.fgPayload B.acPayload
      erw [dgOf_eq, ← hroot]
      simp only [headerOf_eq, hr]
    obtain ⟨j, _, hj, hs, hb⟩ := hv.unforgeable i v o t he _ hw _ rfl hhon
    obtain ⟨q, hq, hown⟩ := hrel hs hpar hdg hb
    exact ⟨q, hq.le.trans ((cutMap_mono S rho hn hj).trans hk), hown⟩

/-- A vote that an engine event releases genuinely comes from an emission of that event
before its end cut. Premises `hv'` and `hpre` as for `released_block_cut_of`. -/
theorem released_vote_cut_of (hv : rho.ExecutionValid)
    {i : Nat} {v : V} {t : Time} (hs : rho.SendsAt v i t)
    (hv' : rho.events[i]? = some (.tick v t) → v ∉ rho.faultyAt 0)
    (hpre : rho.events[i]? = some (.tick v t) →
      ∀ s (hs : 0 < s), (skeleton (pubOf E) S.vote).proposeAt t = [.propose s hs] →
        rho.ownKey v ∈ rho.sel (.proposer s) → ∀ par info cs,
        (propose (shapeOf S hn (preNode S rho v (rho.stateBefore i v) t)) s).2 =
          some (par, info, cs) →
        ∀ o ∈ cs, o ∈ Model.closure (preNode S rho v (rho.stateBefore i v) t).seen)
    {m : Vote (Fintype.card V)} (hb : voteObj m ∈ rho.releasesAt i) :
    ∃ k < cutMap S rho hn (i + 1), (simTrace S rho hn).EmitAt (rho.ownKey v) k m := by
  rcases release_origin S rho hn hv hs hv' hpre hb nofun
    (fun _ h => ⟨m, (Model.Msg.data.inj h).symm⟩) with ⟨C, heq, _⟩ | ⟨m', heq, hk⟩
  · cases congrArg Model.Obj.msg heq
  · have h := congrArg (decodeVote (Fintype.card V))
      (Body.vote.inj (Model.Msg.data.inj (congrArg Model.Obj.msg heq)))
    rw [decodeVote_encodeVote, decodeVote_encodeVote] at h
    exact Option.some.inj h ▸ hk

/-- An AC message that a node receives at cut `k`, while its signer is honest at the cut's
time, was emitted by the signer at an earlier cut. Premise `hrel`: a release of the vote at an
engine event of the signer comes from an own emission cut of that event
(`released_vote_cut_of`, with the fault model's premises). -/
theorem msgCall_emit_of_released (hv : rho.ExecutionValid) {y : Fin (Fintype.card V)}
    {k : Nat} {m : Vote (Fintype.card V)} (hc : (simTrace S rho hn).MsgCallAt y k m)
    (hhon : rho.key m.val ∉ rho.faultyAt ((simTrace S rho hn).time k))
    (hrel : ∀ {j t}, rho.SendsAt (rho.key m.val) j t → voteObj m ∈ rho.releasesAt j →
      ∃ q < cutMap S rho hn (j + 1), (simTrace S rho hn).EmitAt m.val q m) :
    ∃ j < k, (simTrace S rho hn).EmitAt m.val j m := by
  obtain ⟨htr, hcut⟩ := simTrace_encoding S rho hn
  rw [htr, ← NodeAsChainShape.CanonicalTrace.simTraceAt_eq] at hc hhon
  obtain ⟨i, v, o, t, w, he, hw, hm, hk, ht⟩ :=
    NodeAsChainShape.CanonicalTrace.simTraceAt_msgCall_delivered (traceEncoding S hn) rho hc
  rw [← hcut] at hk
  rw [ht] at hhon
  have hobj := traceEncoding_induction S hn (fun e _ => ∀ w, e.codec.message w = some m →
    NodeAsChainShape.CanonicalTrace.engineObj e w = voteObj (binding := S.vote) m) (fun _ w h => by
      obtain rfl := eq_voteObj_of_decodeVoteObj h
      rw (config := { transparency := .default })
        [NodeAsChainShape.CanonicalTrace.engineObj_eq, cast_eq]) w hm
  rw [hobj] at hw
  obtain ⟨j, _, hj, hs, hb⟩ := hv.unforgeable i v o t he _ hw _ rfl hhon
  obtain ⟨q, hq, hem⟩ := hrel hs hb
  exact ⟨q, hq.trans_le ((cutMap_mono S rho hn hj).trans hk), hem⟩

end Consensus.Goldilocks.Simulation
