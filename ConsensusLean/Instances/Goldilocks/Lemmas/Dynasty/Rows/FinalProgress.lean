module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HealthyQuery
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Growing
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.AncestorChain
import ConsensusLean.Lemmas.Tactic.Linarith

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

namespace FinalProgress

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
  (cfg : AsChainShape.AdapterConfig V)

/-- A final query is a healthy final-capability query over the whole horizon, read one
final latency after the query. -/
structure FinalQueryAt extends HealthyQueryAt S A V cfg .final where
  stop_eq : stop = run.2.horizon
  reserve : query +
    ((goldilocksContract A (contract_coefficients S A)).params.latency .final index : Nat) *
      run.1.ΔAC ≤ run.2.cutTime cut

namespace FinalQueryAt
variable {S A V cfg} (Q : FinalQueryAt S A V cfg)

end FinalQueryAt

end FinalProgress
end Consensus.Goldilocks.Dynasty
end
