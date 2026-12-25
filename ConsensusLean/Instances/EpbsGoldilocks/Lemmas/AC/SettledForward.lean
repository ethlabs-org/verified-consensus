module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledSuffix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Lemmas.Model.Candidates

/-! # Engine steps that end final

A duty whose act leaves a final node with safe candidates leaves a final node after its records
(`duty_final`). The attestation duty and the gossip of a final node are such steps. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public} {V : Type} [Fintype V] [DecidableEq V]

/-- **A selected duty** whose act leaves a final node with safe candidates leaves a final node after
its records. -/
theorem duty_final (r : (epbsSystem ep V).Run) (v : V) {s : Nat}
    {nd : Model.Node (protoOf (epbsFamily ep) r.1)} {d : Duty}
    (hk : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role d))
    (h : Final s (Family.act nd.st d).1 ∧
      ∀ c ∈ (Family.act nd.st d).2, FinalCand (Family.act nd.st d).1 c.1) :
    Final s (r.2.dutyStep v nd d).1.st ∧
      (r.2.dutyStep v nd d).1.st.atTick = (Family.act nd.st d).1.atTick := by
  rw (config := { transparency := .default }) [r.2.dutyStep_msgs]
  simp only [hk, ↓reduceIte]
  refine h.1.releaseAll r v fun o ho => ?_
  obtain ⟨m, cs, hmc, -, -, rfl⟩ := r.2.mem_signedMsgs.mp ho
  exact h.2 (m, cs) hmc

/-- **The attestation duty at a tick** on a final node leaves a final node with safe candidates. -/
theorem attest_final {s : Nat} {L : Local ep p} (h : Final s L) (ha : L.atTick = true) :
    (Final s (act L .attest).1 ∧
      ∀ c ∈ (act L .attest).2, FinalCand (act L .attest).1 c.1) ∧
      (act L .attest).1.atTick = true := by
  have done (R) : Final s { L with node := { (Goldilocks.Node.acToFG L.node L.time).1 with
      record := R } } :=
    have hN := h.setNode (nd := { (Goldilocks.Node.acToFG L.node L.time).1 with record := R })
      (tal := L.node.ac.tallies) rfl h.headers.eraseState_eq
    (h.same hN.1 hN.2).1
  by_cases hp : (params L).toParams.IsPublic L.time
  · rw [act_attest_of_public L hp]
    dsimp only
    split
    · exact ⟨⟨done _, List.forall_mem_nil _⟩, ha⟩
    · split
      · exact ⟨⟨done _, List.forall_mem_nil _⟩, ha⟩
      · exact ⟨⟨done _, List.forall_mem_singleton.mpr ⟨nofun, fun _ _ => ha, nofun⟩⟩, ha⟩
  · rw [act_attest_of_not_public L hp]
    exact ⟨⟨h, List.forall_mem_nil _⟩, ha⟩

/-- **Gossip records** keep a final node final. -/
theorem gossip_final (r : (epbsSystem ep V).Run) (v : V) {s : Nat}
    {nd : Model.Node (protoOf (epbsFamily ep) r.1)} (t : Time) (h : Final s nd.st) :
    Final s (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)).1.st := by
  refine (h.releaseAll r v fun o ho => ?_).1
  obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp ho
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · rw [List.mem_singleton.mp hmc]
    exact ⟨nofun, nofun, nofun⟩

end Consensus.EpbsGoldilocks.Family

end
