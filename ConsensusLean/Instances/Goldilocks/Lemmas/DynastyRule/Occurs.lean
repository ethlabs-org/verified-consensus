module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.GoldilocksLink
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Quiet
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The weighted regimes occur

`weighted_occurs`: the regimes of a changing validator set occur, for Goldilocks with any quorum
rule and any mechanism. The runs are those of a fixed set (`Shape.occurs_of_quiet`): the only
transaction is `0`, which is no request, so every table that tests a block still has the weights of
genesis, and one validator at most is faulty.

These runs show that the regimes are not empty. That changes happen is a separate claim
(`ChangesOccur`). In the outage runs no message is late. -/

namespace Consensus.Goldilocks.DynastyRule
open Model TableRule AsChainShape Shape

private theorem quiet_onlyZero {S : Setup} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (hn : 1 ≤ (pubOf E).n) {rho : Model.Run (compiled (goldilocks S)) E} (hq : Quiet rho)
    (hv : rho.ExecutionValid) : OnlyZero (compiledHost S (pubOf E) hn) rho :=
  onlyZero_of_submitted hq fun _ _ _ hi ha =>
    compiled_submitted rho hn hv hq.causal hq.relay hi ha

/-- **The weighted regimes occur** wherever there is room, for every mechanism. -/
theorem weighted_occurs (S : Setup) (A : ContractAssumptions S) (M : Mechanism) (V : Type)
    [Fintype V] [DecidableEq V] (hr : (goldilocksAdvert A).params.Room (Fintype.card V)) :
    let L := goldilocksLeaders S
    let K := goldilocksAdvert A
    Occurs L K (weighted L K M (goldilocksHost S)) V := by
  intro L K
  refine of_compiled_led S (p := fun F L N => Occurs L K (weighted L K M N) V) ?_
  have ha : K.params.Admissible := Obligations.meetsObligations_admissible S A
  have h1 : 1 < K.params.β * Fintype.card V := by
    have := ha.β_range.1
    have := hr.2.1
    linarith
  have h2 : 2 ≤ Fintype.card V := by
    have := Shape.three_le K.contract V ha hr
    omega
  exact occurs_of_quiet (goldilocks S) (shapeLeaders_observes S) ha
    (Obligations.meetsObligations_progressFits S A)
    (Obligations.meetsObligations_progressTolerant S A) V (shapeLeaders_progress S V) hr
    (fun rho g q hv _ h => ⟨(TableRule.healthy_iff.1 h).2, fun hn =>
      quiet_faultsBelow (quiet_onlyZero hn q hv) q h1 (by omega)⟩)
    (fun rho q hv _ h => ⟨h, fun hn => quiet_noFaultyQuorum (quiet_onlyZero hn q hv) q h2⟩)
    (fun rho T b₀ b₁ q hv _ h =>
      ⟨h, fun hn => quiet_noFaultyQuorum (quiet_onlyZero hn q hv) q h2⟩)

end Consensus.Goldilocks.DynastyRule
end
