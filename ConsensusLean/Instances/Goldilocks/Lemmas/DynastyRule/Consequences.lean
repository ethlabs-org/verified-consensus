module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Consequences
public import ConsensusLean.Instances.Goldilocks.Milestones.DynastyRule.Headline

public section

/-! # Goldilocks with dynasties on runs with a forged signature -/

namespace Consensus.Goldilocks.DynastyRule
open Model TableRule AsChainShape

/-- **Goldilocks with dynasties on every structurally valid run**: every claim of
`GoldilocksDynastyCorrect` about a run holds, or a signature was forged. -/
theorem GoldilocksDynastyCorrect.with_excuses (H : GoldilocksDynastyCorrect) (S : Setup)
    (A : ContractAssumptions (withDynasties S)) {V : Type} [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) {E : Env V} {rho : Run (goldilocksFamily (withDynasties S)) E}
    (hs : rho.StructuralValid) {g : schema.Id} (hg : schema.output .final = some g) :
    let L := goldilocksLeaders (withDynasties S)
    let K := goldilocksAdvert A
    let N := goldilocksHost (withDynasties S)
    (RunTable L K rho ((weighted L K dynasty N).healthy rho) ((weighted L K dynasty N).sleepy rho)
        ((weighted L K dynasty N).outage rho) (WeightAccountable K dynasty (N (pubOf E) hn) rho) ∧
      SetCorrect L K dynasty (deadline K) (N (pubOf E) hn) rho ∧
      ((SharedAccountable K dynasty (N (pubOf E) hn) rho g ∧ ExactRead (N (pubOf E) hn) rho g) ∨
        rho.HashCollision)) ∨ rho.Forgery := by
  intro L K N
  by_cases hf : rho.Forgery
  · exact Or.inr hf
  · have hv : rho.ExecutionValid := ⟨hs, hf⟩
    obtain ⟨T, C⟩ := (H S A).1.2.2.2.2.2 V hn |>.1 E rho hv
    exact Or.inl ⟨T, C, (H S A).2 V hn E rho hv g hg⟩

end Consensus.Goldilocks.DynastyRule
end
