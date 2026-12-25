module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Outputs
import all ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeDeliveryOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Unforgeable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Events
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Visit
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The votes that a node holds

On the trace of a network run: a vote that a node receives is in its view (`msg_in_view`), and a
vote object that is delivered to a node is received (`delivered_vote_called`). -/

namespace Consensus.Goldilocks.NodeAsChainShape.CanonicalTrace
open Shape Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
variable {O : OutputSchema} {I : Type} [DecidableEq I] [Countable I]
variable {F : ChainShapeFamily O I} {p : Params} {hN : p.n = Fintype.card V}
variable {hn : 1 ≤ Fintype.card V}
variable {A : NodeAC (paramsAtCount p (Fintype.card V) hN hn)} (e : Encoding F E p hN hn A)
variable (rho : Model.Run (compiled F) E)

/-- A message call comes from a delivery to that node of an object with the message as a part. -/
theorem msgCall_delivered_to {y : Fin (Fintype.card V)} {k : Nat} {m : A.Msg}
    (hc : (simTraceAt e rho).MsgCallAt y k m) :
    ∃ i v o t w, rho.events[i]? = some (.deliver v o t) ∧ y = rho.ownKey v ∧
      engineObj e w ∈ o.parts ∧ e.codec.message w = some m ∧ cutMap e rho i ≤ k := by
  rw [simTraceAt_eq] at hc
  obtain ⟨l, ⟨hnode, hl⟩, hm⟩ := hc
  rw [simTrace_node] at hnode
  rw [simTrace_label] at hl
  cases hr : (allCuts e rho)[k]? with
  | none => simp [hr] at hl
  | some r =>
    rw [hr] at hl hnode
    have hrl : r.label = .ac l := Option.some.inj hl
    have hcut := hr
    rw [allCuts_eq] at hcut
    obtain ⟨i, hi, hstart, hmem⟩ := cut_event e rho _ _ _ hcut
    have ht := List.getElem?_eq_getElem hi
    have hn := (eventCut_node_time e rho ht hmem).2
    cases he : rho.events[i] with
    | tick v t =>
      rw [he] at ht
      rcases mem_eventCuts_tick e rho ht hmem with ⟨-, hmem⟩ | ⟨a, -, st, s, -, hmem⟩
      · exact (tick_no_message _ _ _ _ _ _
          (hrl ▸ (mem_groupRecs_fields _ _ _ _ _ _ _ hmem).1) hm).elim
      · have hh := (mem_groupRecs_fields _ _ _ _ _ _ _ hmem).1
        rw [hrl] at hh
        simp [Node.exec, Node.onAttestation] at hh
    | restart v t =>
      rw [he] at ht
      rw [eventCuts_restart e rho i v t ht] at hmem
      have hh := (mem_groupRecs_fields _ _ _ _ _ _ _ hmem).1
      rw [hrl] at hh
      simp [Node.exec, Node.restart, Node.acCall] at hh
      subst l
      cases hm
    | deliver v o t =>
      rw [he] at ht hn
      obtain ⟨w, hw, hd, _⟩ := msgCall_delivered e rho ht hmem hrl hm
      exact ⟨i, v, o, t, w, ht, hnode.symm.trans hn, hw, hd, hstart⟩

end Consensus.Goldilocks.NodeAsChainShape.CanonicalTrace

namespace Consensus.Goldilocks.Simulation
open AsChainShape Shape Blocks
open Consensus.Model (pubOf)
open AC (Vote)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **A vote that a node receives is in its view.** -/
theorem msg_in_view {v : V} {k i : Nat} {m : Vote (Fintype.card V)}
    (hc : (simTraceAt S rho hn).MsgCallAt (rho.ownKey v) k m) (hk : k < cutMap S rho hn i) :
    (voteObj m : (Model.protoOf (compiled (goldilocks S)) E).Object) ∈ rho.ViewIdx v i := by
  obtain ⟨htr, hcut⟩ := simTrace_encoding S rho hn
  rw [simTraceAt_eq, htr, ← NodeAsChainShape.CanonicalTrace.simTraceAt_eq] at hc
  obtain ⟨j, v', o, t, w, he, hy, hw, hm, hj⟩ :=
    NodeAsChainShape.CanonicalTrace.msgCall_delivered_to (traceEncoding S hn) rho hc
  obtain rfl : v = v' := rho.key.symm.injective hy
  rw [← hcut] at hj
  have hobj := traceEncoding_induction S hn (fun e _ => ∀ w, e.codec.message w = some m →
    NodeAsChainShape.CanonicalTrace.engineObj e w = voteObj (binding := S.vote) m) (fun _ w h => by
      obtain rfl := eq_voteObj_of_decodeVoteObj h
      rw (config := { transparency := .default })
        [NodeAsChainShape.CanonicalTrace.engineObj_eq, cast_eq]) w hm
  rw [hobj] at hw
  refine rho.mem_viewIdx_iff.2 ⟨j, o, ?_, Or.inr ⟨t, he⟩, hw⟩
  by_contra h
  exact absurd (((cutMap_mono S rho hn (not_lt.1 h)).trans hj).trans_lt hk) (lt_irrefl _)

/-- **A delivered vote is received**, at a cut of the delivery. -/
theorem delivered_vote_called (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    {m : Vote (Fintype.card V)}
    (he : rho.events[i]? = some (.deliver v (voteObj m) t)) :
    ∃ k, cutMap S rho hn i ≤ k ∧ k < cutMap S rho hn (i + 1) ∧
      (simTraceAt S rho hn).time k = t ∧ (simTraceAt S rho hn).MsgCallAt (rho.ownKey v) k m := by
  have hseq := simTraceAt_deliver S rho hn hv.toStructuralValid he
  obtain ⟨rest, hrest⟩ := visit_head (Model.digests rho.hash (voteObj m))
    (stateAt S rho hn v i) (voteObj m)
  have hparts : delivered (Model.digests rho.hash (voteObj m)) (stateAt S rho hn v i) (voteObj m) =
      voteObj m :: rest := (delivered_eq _ _ _).trans hrest
  replace hseq : DeliverSeq _ _ _ _ _ _ (voteObj m :: rest) _ _ := hparts ▸ hseq
  have hc := canonEvent_voteObj (sp := S.params (pubOf E) hn) (binding := S.vote)
    (Model.digests rho.hash (voteObj m)) m
  generalize cutMap S rho hn i = a at hseq ⊢
  generalize cutMap S rho hn (i + 1) = b at hseq ⊢
  cases hseq with
  | drop h _ => exact absurd (h.symm.trans hc) nofun
  | noCut event h hz _ =>
    obtain rfl := Option.some.inj (h.symm.trans hc)
    simp [Node.exec, Node.onMessage] at hz
  | event event h hg htail =>
    obtain rfl := Option.some.inj (h.symm.trans hc)
    have hlen : (Node.exec (runProposer S rho hn) (digestOf S rho) (rho.ownKey v)
        ((simTraceAt S rho hn).state (rho.ownKey v) a) t (.message m)).2.length = 1 := by
      simp [Node.exec, Node.onMessage]
    obtain ⟨hnode, htime, _, _, hl⟩ := hg.2.1 0 (hlen ▸ Nat.one_pos)
    have hbound := (deliverSeq_cover htail).1
    refine ⟨a, le_rfl, by omega, by simpa using htime, ?_⟩
    exact ⟨_, ⟨by simpa using hnode, by simpa [Node.exec, Node.onMessage, Node.acCall] using hl⟩,
      rfl⟩

end Consensus.Goldilocks.Simulation
end
