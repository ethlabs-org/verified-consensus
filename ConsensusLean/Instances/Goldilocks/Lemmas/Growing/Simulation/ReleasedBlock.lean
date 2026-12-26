module
public import ConsensusLean.Lemmas.Shape.Roles
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Shape.Payload
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EngineSteps

public section

/-! # When a block is released

`released_block`: a block of the compiled chain shape is released only at the start of its slot,
with its proposer's transactions. -/

namespace Consensus.Goldilocks.Simulation
open Model AsChainShape Shape

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

private theorem propose_time {n : Nat} (sk : Skeleton n) {t : Time} {st : Step sk.Kind} {s : Nat}
    {hs : 0 < s} (h : ShapeDuty.propose s hs ∈ sk.stepAt t st) : t = sk.grid.slotTime s := by
  cases st with
  | propose =>
    change _ ∈ sk.proposeAt t at h
    rcases Skeleton.proposeAt_cases sk t with ⟨e, -⟩ | ⟨s', h', e, ht⟩ <;> rw [e] at h
    · cases h
    · cases List.mem_singleton.1 h
      exact ht
  | kind k =>
    obtain ⟨a, -, ha⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
    cases ha
  | pollPropose =>
    change _ ∈ (if 0 ≤ t then [ShapeDuty.pollPropose t.toNat] else []) at h
    split at h
    · cases List.mem_singleton.1 h
    · cases h
  | poll =>
    change _ ∈ (if 0 ≤ t then [ShapeDuty.poll t.toNat] else []) at h
    split at h
    · cases List.mem_singleton.1 h
    · cases h

private theorem act_block {pub : Public} {st : (compiled (goldilocks S) pub).State}
    {d : (compiled (goldilocks S) pub).Duty} {h : Blocks.Header Info} {cs}
    (hm : (.item h, cs) ∈ (Shape.send (goldilocks S pub) st d).2) :
    ∃ hs, d = ShapeDuty.propose h.pos hs := by
  cases d with
  | propose s hs =>
    change _ ∈ (withMempool st.2 _ ((goldilocks S pub).propose st.1 s)).2 at hm
    unfold withMempool at hm
    obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hm)
    cases hx
    exact ⟨hs, rfl⟩
  | act s k =>
    have hm : (Msg.item h, cs) ∈
        (Option.map (fun (b, cs) => (.data b, cs)) ((goldilocks S pub).act st.1 s k).2).toList := hm
    obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hm)
    cases hx
  | pollPropose t =>
    have hm : _ ∈ (Option.map _ ((goldilocks S pub).pollPropose st.1 (t : Time)).2).toList := hm
    obtain ⟨x, h1, -⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hm)
    have h2 : ((goldilocks S pub).pollPropose st.1 (t : Time)).2 = none := by
      refine (congrArg Prod.snd (goldilocks_pollPropose_eq S pub st.1 (t : Time))).trans ?_
      split <;> rfl
    exact absurd (h2.symm.trans h1) nofun
  | poll t =>
    obtain ⟨x, -, hx⟩ := List.mem_map.1 hm
    cases hx

/-- A block is released only at the start of its slot, with its proposer's transactions. -/
theorem released_block (rho : Model.Run (compiled (goldilocks S)) E)
    (hv : rho.ExecutionValid) {u : V} {t : Time} {k : Fin (Fintype.card V)} {r}
    {h : Blocks.Header Info} {cs} (hr : rho.releases u (Obj.mk (.signed k r) (.item h) cs) t) :
    t = (goldilocks S (pubOf E)).skel.grid.slotTime h.pos ∧
      h.input = Blocks.encodeTxs (mempool rho.inbox u t) := by
  refine ⟨?_, released_item_payload hv hr⟩
  rcases rho.releases_provenance hr with ⟨i, -, hd | hc⟩ | ⟨i, q, hi, hd | hc⟩
  · obtain ⟨d, hdt, st, -, hc⟩ := (rho.dutyCandidate_iff).mp hd
    obtain ⟨m, cs', hact, -, -, he⟩ := (rho.mem_signedCandidate_act).mp hc
    injection he with _ hm
    subst hm
    obtain ⟨hs, rfl⟩ := act_block hact
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 hdt
    exact propose_time _ ha
  · obtain ⟨mc, -, he⟩ := Model.mem_gossipCandidates.mp hc
    injection he with ha
    cases ha
  · obtain ⟨d, hdt, st, -, hc⟩ := (rho.deliverCandidate_iff).mp hd
    obtain ⟨m, cs', hact, -, -, he⟩ := (rho.mem_signedCandidate_act).mp hc
    injection he with _ hm
    subst hm
    obtain ⟨hs, rfl⟩ := act_block hact
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 hdt
    exact propose_time _ ha
  · obtain ⟨mc, -, he⟩ := Model.mem_gossipCandidates.mp hc
    injection he with ha
    cases ha

end Consensus.Goldilocks.Simulation
end
