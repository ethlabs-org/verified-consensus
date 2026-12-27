module
public import ConsensusLean.Milestones.System
public import ConsensusLean.Milestones.Progress
public import ConsensusLean.Instances.Goldilocks.Statements.Correct

@[expose] public section

/-! # The Goldilocks contract of the system-level definition

The numbers and leader patterns of `goldilocksAdvert A`, as the contract that the proofs over an
abstract system read. The coefficient record is a parameter, so that the witnesses also serve other
coefficients. -/

namespace Consensus.Goldilocks
open AsChainShape Blocks

/-- Only guarantees are chosen: positive finite catch-up and finite heal/latency
coefficients at every capability and outer gap. -/
structure ContractCoefficients where
  catchUp : ℕ+
  heal : Capability → ℕ+ → Nat
  latency : Capability → ℕ+ → Nat

/-- The guarantee coefficients: catch-up `contract_catchUp`, heal
`contract_heal` and latency `contract_latency`. -/
noncomputable def contract_coefficients (S : Setup) (A : ContractAssumptions S) :
    ContractCoefficients where
  catchUp := contract_catchUp S A
  heal := contract_heal S A
  latency := contract_latency S A

/-- The system-level contract at the coefficient record `C`: the numbers and leader patterns of
`goldilocksAdvert A`, with the catch-up, heal and latency numbers taken from `C`. An abbreviation
exposes the index type for the adapter signatures. -/
abbrev goldilocksContract {S : Setup} (A : ContractAssumptions S)
    (C : ContractCoefficients) : Contract ProgressReq where
  Idx := {X : ℕ+ // DeepAdmits S A X}
  idx_nonempty := ⟨⟨1, A.deepAdmits_one⟩⟩
  params := { Params.standard (catchUp := C.catchUp) (lag := 4 * S.k + 6)
      (budget := 4 * S.k - 5) (heal := fun cap X => C.heal cap X.1)
      (latency := fun cap X => C.latency cap X.1) with
    η := 12 * S.k + 7
    recovery := 9
    slowDelay := A.fgDelay
    ahead := 5
    committeeAhead := 5 }
  progress := fun cap X =>
    .recur
      { pattern := if cap = .final then finalWindow A else Pattern.single
        gap := X.1
        hold := 1 }

end Consensus.Goldilocks

end
