module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.HealthyFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Healthy
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Offline
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Concrete.Endpoint
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # Goldilocks: ready nodes agree on blocks

The rows `sleepySafe` and `healedSafe` of the headline speak about the transactions that nodes read.
Two chains that differ only in empty blocks give the same transactions. `compiled_blockAgreement`
is the stronger form: the *blocks* of the available and stable outputs agree. A chain read is its
list of block headers (`chainTrace`), so the statement is on the compiled chain shape, which is
`goldilocksFamily` (`goldilocksFamily_eq`). -/

namespace Consensus.Goldilocks.TableRule
open Model AsChainShape Shape Simulation Obligations

/-- **Ready nodes agree on blocks**, and a ready node never replaces a block, in the available and
the stable output: throughout a sleepy run, and from the heal point on in a healthy run. Both
regimes are those of the headline. -/
theorem compiled_blockAgreement {M : Mechanism} (S : Setup) (hS : S.quorum = M.quorum)
    (hM : M.HandsOver) (A : ContractAssumptions S) {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (cap : Capability) (g : schema.Id) (hc : cap ≠ .final)
    (hg : schema.output cap = some g) :
    let L := shapeLeaders S
    let K := goldilocksAdvert A
    let R := weighted L K M (compiledHost S)
    (R.sleepy rho →
      (chainTrace rho).ReadySafe (delays rho K.params.catchUp) g 0 ∨ rho.HashCollision) ∧
    ∀ i gst, R.healthy rho gst →
      LedOn L K rho cap i (readyFrom K rho gst) (healFrom K rho cap i gst) →
      (chainTrace rho).ReadySafe (delays rho K.params.catchUp) g (healFrom K rho cap i gst) ∨
        rho.HashCollision := by
  intro L K R
  by_cases hcol : rho.HashCollision
  · exact ⟨fun _ => Or.inr hcol, fun _ _ _ _ => Or.inr hcol⟩
  have hcap : cap = .available ∨ cap = .stable := by cases cap <;> simp_all
  refine ⟨fun hs => ?_, fun i gst hh led => ?_⟩
  · have hsys := (sleepy_iff (K := K) (shapeLeaders_observes _) rho).2 hs.1
    rw [shapeLeaders_progress] at hsys
    exact Obligations.Growing.sleepySafe_of_faultyFail _ (sleepyNumbers S A) rho hn hv cap g hcap hg
      hsys
      (compiled_faultyFail S hS rho hn hv hcol (hs.2 hn) rho.horizon)
  · exact Obligations.Growing.healedSafe_of_facts _ A rho hn hv cap g hcap hg i gst
      (compiled_healthyFacts hS hM A rho hn hv hcol hh.1 (hh.2 hn)) (prog_of_led led)

end Consensus.Goldilocks.TableRule
end
