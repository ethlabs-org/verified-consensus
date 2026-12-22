module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.GoldilocksLink
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.HealthyFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.OnRuns
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Dynasties: the quorum facts of a healthy run

`compiled_quorumFacts`: on a valid run without a hash collision, the bound on the tables in use
(`FaultsBelow`) gives all four facts that the healthy proofs use about the quorum rule and the
faulty validators (`QuorumFacts`). It needs nothing else of the healthy regime, and it does not
bound the number of faulty validators. `compiled_healthyFacts` adds the healthy service and gives
`HealthyFacts`, the premise of the healthy and healed rows. -/

namespace Consensus.Goldilocks.DynastyRule
open FG TableRule ProtocolBlocks Consensus.Goldilocks.Store

section Trace
variable {P : Params} {A : NodeAC P} {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
  {U : Set A.Blk}

open Classical in
/-- Below a third of both tables is below two thirds of one. -/
theorem TablesBelow.short (h : TablesBelow tr H b) : TablesShort tr H b := by
  rw [tablesShort_iff]
  rw [tablesBelow_iff, tablesBelowAt_iff] at h
  intro y k X Y hX hk hY hp p hr
  have hT : p.2.current ∈ p.2.installed := by simp [Tables.installed]
  have hb := h y k X Y hX hk hY hp p hr _ hT
  refine ⟨_, hT, Or.inr ?_⟩
  have h1 := hb.1
  have h2 : 3 * (mass (p.2.current.weights P.n)
      (Finset.univ.filter (· ∉ H (tr.time k))) : ℚ) < total (p.2.current.weights P.n) := by
    linarith [hb.2]
  have h3 : 3 * mass (p.2.current.weights P.n) (Finset.univ.filter (· ∉ H (tr.time k))) <
      total (p.2.current.weights P.n) := by exact_mod_cast h2
  omega

/-- **`SameEntry`**: held chains at one height with one entry block have the same tables, whatever
the faults. -/
theorem sameEntry_onRun (hQ : P.fg.quorum = quorum P.fg)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H) :
    SameEntry tr H b := by
  rintro y i X z k W ⟨t, ht, -, hi, hy, hX⟩ ⟨u, hu, -, hk, hz, hW⟩ hh hT S hS
  have r1 := held_reachable hr hst ht hi hy
  have r2 := held_reachable hr hst hu hk hz
  obtain ⟨p, hp, e1⟩ := held_run hQ r1 hX
  obtain ⟨q, hq, e2⟩ := held_run hQ r2 hW
  have h := (same_entry P.fg hp hq (held_unforked r1 r2 hr.coherent.1
    (held_tree_subset hr hst ht hi hy) (held_tree_subset hr hst hu hk hz) hX hW)
    (by rw [e1, e2]; exact hh) (by rw [e1, e2]; exact hT) S).1
  change P.fg.quorum.On _ _ at hS ⊢
  rw [hQ] at hS ⊢
  exact h hS

/-- **All quorum facts of a healthy run**, from tables that are below the bound when they are used.
`own` says that an honest proposer is the first honest node to accept its block. -/
theorem quorumFacts_of_tablesBelow (hQ : P.fg.quorum = quorum P.fg)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (own : ∀ y k X, y ∈ H (tr.time k) → tr.ProposesAt y k X → tr.FirstAcceptAt H y k X)
    (h : TablesBelow tr H b) : QuorumFacts tr H b where
  faulty := faultyFail_of_tablesShort hQ h.short
  pass := honestPass_of_tablesBelow hQ hr hst own h
  agree := certsAgree_inUse hQ hr hst h
  entry := sameEntry_onRun hQ hr hst

end Trace

section Run
open Model AsChainShape Shape Simulation
variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **The quorum facts of Goldilocks with dynasties**, through every time `b`, from the bound on the
tables in use. -/
theorem compiled_quorumFacts {K : Advert} (hβ : K.params.β ≤ 1 / 3)
    (rho : Model.Run (compiled (goldilocks (withDynasties S))) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
    (bound : FaultsBelow K dynasty (compiledHost (withDynasties S) (pubOf E) hn) rho) (b : Time) :
    QuorumFacts (simTraceAt (withDynasties S) rho hn) (honestKeysAt (withDynasties S) rho) b := by
  have L := compiled_link rho hn hv hc
  have hQ : (compiledHost (withDynasties S) (pubOf E) hn).P.fg.quorum =
      quorum (compiledHost (withDynasties S) (pubOf E) hn).P.fg :=
    (dynasty.quorum_rule _ _).symm.trans (dynasty_quorum _)
  have hrun := simTraceAt_goldilocksRun (withDynasties S) rho hn hv
  exact quorumFacts_of_tablesBelow hQ L.local_ L.stores
    (fun _ _ _ hy hX => Growing.LocalRun.firstAccept_of_proposesAt hrun.toLocalRun
      (noCollRun_simTraceAt (withDynasties S) rho hn hv hc) hrun.genesis_root_ok
      (fun y => Compose.requirements_from _ (hrun.vstart y)) hy hX)
    (L.tablesBelow hv hβ bound b)

/-- **The healthy regime of Goldilocks with dynasties gives `HealthyFacts`**: the healthy service
from GST `gst` and the bound on the tables in use, on a valid run without a hash collision. -/
theorem compiled_healthyFacts (A : ContractAssumptions (withDynasties S))
    (rho : Model.Run (compiled (goldilocks (withDynasties S))) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {gst : Time}
    (service : HealthyService (shapeLeaders (withDynasties S)) (goldilocksAdvert A) rho gst)
    (bound : FaultsBelow (goldilocksAdvert A) dynasty
      (compiledHost (withDynasties S) (pubOf E) hn) rho) :
    Generic.HealthyFacts (goldilocksRunMap (withDynasties S) rho hn hv)
      (Obligations.K (withDynasties S) A) gst := by
  obtain ⟨sync, awake, slow, com⟩ := service
  have hβ : (goldilocksAdvert A).params.β ≤ 1 / 3 :=
    (Obligations.meetsObligations_optimalFaultTolerance (withDynasties S) A).β_eq.le
  have q := compiled_quorumFacts hβ rho hn hv hc bound rho.horizon
  refine healthyFacts_iff.2 ⟨(Model.sysOf_delivers_iff rho _ _).2 sync, awake,
    (Model.sysOf_slowWithin_iff rho _ _).2 slow, ?_,
    q.faulty, q.pass, q.agree, q.entry⟩
  rw [← selected_eq (shapeLeaders_observes (withDynasties S)) rho] at com
  exact com

end Run
end Consensus.Goldilocks.DynastyRule
end
