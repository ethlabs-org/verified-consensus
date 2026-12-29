module
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # Correct while the validator set changes, in the groups of `Spec/Correct`

`Split.Correct` says what `TableRule.Correct` says, with the guarantees in the groups of a fixed
validator set (`AlwaysRun`, `SleepyRun`, `HealthyRun`) instead of the property table, and on every
run, also one with a forged signature. The proofs establish this form; `Split.Correct.table` gives
the stated one. -/

namespace Consensus.Goldilocks.TableRule.Split
noncomputable section
open Model FG

/-- The rules of a run, and cryptography did not fail. -/
abbrev Clean {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (rho : Run F E) : Prop :=
  rho.StructuralValid ∧ ¬ rho.Forgery ∧ ¬ rho.HashCollision

/-- Changes really happen, on clean runs: a fresh positive deposit and a fresh exit take effect, and
the sleepy and outage regimes occur on runs that use changed tables, in the outage before its
stable output is read. In `beyond`, a healthy run goes on while the faulty are `β` or more of all
validators by number: after some have exited, the bound is on those that remain. -/
structure ChangesOccur {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (K : Advert)
    (M : Mechanism) (D : K.Idx → Nat → Nat) (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub)
    (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) : Prop where
  deposit : ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    TakesEffect L K M D (N (pubOf E) hn) rho fun k => ∃ a, 0 < a ∧ k = .deposit a
  exit : ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    TakesEffect L K M D (N (pubOf E) hn) rho (· = .exit)
  sleepy : ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    (weighted K M N).sleepy rho ∧ TablesUsed M (N (pubOf E) hn) rho rho.horizon
  outage : ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time), Clean rho ∧
      (weighted K M N).outage rho T b₀ b₁ ∧ TablesUsed M (N (pubOf E) hn) rho T
  beyond : ∃ (E : Env V) (rho : Run F E) (i : K.Idx) (g : Time) (v : V) (j : Nat),
    Clean rho ∧ (weighted K M N).healthy rho g ∧
      LedOn L K rho .final i (readyFrom K rho g) rho.horizon ∧
      (∃ c b, FirstAccepts (N (pubOf E) hn) rho v j c b) ∧
      healFrom K rho .final i g ≤ rho.cutTime (j + 1) ∧
      K.params.β * Fintype.card V ≤ ((rho.faultyAt (rho.cutTime (j + 1))).card : ℚ)

end
end Consensus.Goldilocks.TableRule.Split
end
