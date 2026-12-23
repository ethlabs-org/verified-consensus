module
public import ConsensusLean.Milestones.Continuation
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations

@[expose] public section

/-! # Goldilocks continues after healing (statement, untrusted)

`GoldilocksContinues`: once a run has healed, the available and the stable output of Goldilocks stay
safe and live while honest validators fall asleep and more validators are compromised (`Continues`,
`Milestones/Continuation`). The leaders, the numbers, the stock FG quorum rule and the assumption
set `ContractAssumptions S` are those of `GoldilocksCorrect`; the other premises are those of the
hand-over. `GoldilocksHandoverOccurs`: runs that hand over exist among at least five validators. No
certified statement reaches this module. -/

namespace Consensus.Goldilocks

open AsChainShape

/-- **Goldilocks continues after healing**, for every setup that counts FG quorums with the stock
rule and every assumption set. -/
def GoldilocksContinues : Prop :=
  ∀ S : Setup, (∀ gp, S.quorum gp = .stock gp.n gp.hn) → ∀ A : ContractAssumptions S,
    Continues (goldilocksLeaders S) (goldilocksAdvert A)

/-- **The hand-over regime of Goldilocks occurs** among any finite set of at least five validators,
for every setup with the stock rule and every assumption set. -/
def GoldilocksHandoverOccurs : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V],
    (∀ gp, S.quorum gp = .stock gp.n gp.hn) →
      5 ≤ Fintype.card V → HandoverOccurs (goldilocksLeaders S) (goldilocksAdvert A) V

end Consensus.Goldilocks

end
