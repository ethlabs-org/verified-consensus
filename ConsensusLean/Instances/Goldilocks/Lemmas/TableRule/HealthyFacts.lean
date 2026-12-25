module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.HealthyFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.OnRuns
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The quorum facts of a healthy run

`compiled_quorumFacts`: on a valid run without a hash collision, the bound on the tables in use
(`FaultsBelow`) gives all four facts that the healthy proofs use about the quorum rule and the
faulty validators (`QuorumFacts`). It needs nothing else of the healthy regime, and it does not
bound the number of faulty validators. `compiled_healthyFacts` adds the healthy service and gives
`HealthyFacts`, the premise of the healthy and healed rows. -/

namespace Consensus.Goldilocks.TableRule
open FG ProtocolBlocks Consensus.Goldilocks.Store

section Trace
variable {M : Mechanism} {P : Params} {A : NodeAC P} {tr : RunTrace A} {H : Time → Set (Fin P.n)}
  {b : Time} {U : Set A.Blk}

open Classical in
/-- Below a third of every table is below two thirds of one. -/
theorem TablesBelow.short (h : TablesBelow M tr H b) : TablesShort M tr H b := by
  rw [tablesShort_iff]
  rw [tablesBelow_iff, tablesBelowAt_iff] at h
  intro y k X Y hX hk hY hp
  refine or_iff_not_imp_left.mpr fun h0 => ?_
  obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil _ h0
  have hb := h y k X Y hX hk hY hp T hT
  refine ⟨T, hT, Or.inr ?_⟩
  have h1 := hb.1
  have h2 : 3 * (mass (Valset.weightsOf P.n T)
      (Finset.univ.filter (· ∉ H (tr.time k))) : ℚ) < total (Valset.weightsOf P.n T) := by
    linarith [hb.2]
  have h3 : 3 * mass (Valset.weightsOf P.n T) (Finset.univ.filter (· ∉ H (tr.time k))) <
      total (Valset.weightsOf P.n T) := by exact_mod_cast h2
  omega

/-- **`SameEntry`**: held chains at one height with one entry block have the same tables, whatever
the faults. -/
theorem sameEntry_onRun (hM : M.HandsOver) (hQ : P.fg.quorum = M.quorum P.fg)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H) :
    SameEntry tr H b := by
  rintro y i X z k W ⟨t, ht, -, hi, hy, hX⟩ ⟨u, hu, -, hk, hz, hW⟩ hh hT S D E hS
  have r1 := held_reachable hr hst ht hi hy
  have r2 := held_reachable hr hst hu hk hz
  obtain ⟨p, hp, e1⟩ := held_run hQ r1 hX
  obtain ⟨q, hq, e2⟩ := held_run hQ r2 hW
  have h := (hM.same_entry hp hq (held_unforked r1 r2 hr.coherent.1
    (held_tree_subset hr hst ht hi hy) (held_tree_subset hr hst hu hk hz) hX hW)
    (by rw [e1, e2]; exact hT) S D E).1
  change P.fg.quorum.On _ _ at hS ⊢
  rw [hQ] at hS ⊢
  exact h hS

/-- **All quorum facts of a healthy run**, from tables that are below the bound when they are used.
`own` says that an honest proposer is the first honest node to accept its block. -/
theorem quorumFacts_of_tablesBelow (hM : M.HandsOver) (hQ : P.fg.quorum = M.quorum P.fg)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (own : ∀ y k X, y ∈ H (tr.time k) → tr.ProposesAt y k X → tr.FirstAcceptAt H y k X)
    (h : TablesBelow M tr H b) : QuorumFacts tr H b where
  faulty := faultyFail_of_tablesShort hQ h.short
  pass := honestPass_of_tablesBelow hM.forward hQ hr hst own h
  agree := certsAgree_inUse hM hQ hr hst h
  entry := sameEntry_onRun hM hQ hr hst

end Trace

section Run
open Model AsChainShape Shape Simulation
variable {S : Setup} {M : Mechanism} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- **The quorum facts of Goldilocks**, through every time `b`, from the bound on the
tables in use. -/
theorem compiled_quorumFacts (hS : S.quorum = M.quorum) (hM : M.HandsOver) {K : Advert}
    (hβ : K.params.β ≤ 1 / 3) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ (pubOf E).n)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
    (bound : FaultsBelow K M (compiledHost S (pubOf E) hn) rho) (b : Time) :
    QuorumFacts (simTraceAt S rho hn) (honestKeysAt S rho) b := by
  have L := compiled_link rho hn hv hc
  have hQ : (compiledHost S (pubOf E) hn).P.fg.quorum =
      M.quorum (compiledHost S (pubOf E) hn).P.fg :=
    host_counts hS
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  exact quorumFacts_of_tablesBelow hM hQ L.local_ L.stores
    (fun _ _ _ hy hX => Growing.LocalRun.firstAccept_of_proposesAt hrun.toLocalRun
      (noCollRun_simTraceAt S rho hn hv hc) hrun.genesis_root_ok
      (fun y => Compose.requirements_from _ (hrun.vstart y)) hy hX)
    (L.tablesBelow hv hβ bound b)

/-- **The healthy regime of Goldilocks gives `HealthyFacts`**: the healthy service
from GST `gst` and the bound on the tables in use, on a valid run without a hash collision. -/
theorem compiled_healthyFacts (hS : S.quorum = M.quorum) (hM : M.HandsOver)
    (A : ContractAssumptions S)
    (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision) {gst : Time}
    (service : HealthyService (shapeLeaders S) (goldilocksAdvert A) rho gst)
    (bound : FaultsBelow (goldilocksAdvert A) M
      (compiledHost S (pubOf E) hn) rho) :
    Generic.HealthyFacts (goldilocksRunMap S rho hn hv)
      (Obligations.K S A) gst := by
  obtain ⟨sync, awake, slow, com⟩ := service
  have hβ : (goldilocksAdvert A).params.β ≤ 1 / 3 :=
    (Obligations.meetsObligations_optimalFaultTolerance S A).β_eq.le
  have q := compiled_quorumFacts hS hM hβ rho hn hv hc bound rho.horizon
  refine healthyFacts_iff.2 ⟨(Model.sysOf_delivers_iff rho _ _).2 sync, awake,
    (Model.sysOf_slowWithin_iff rho _ _).2 slow, ?_,
    q.faulty, q.pass, q.agree, q.entry⟩
  rw [← selected_eq (shapeLeaders_observes S) rho] at com
  exact com

end Run
end Consensus.Goldilocks.TableRule
end
