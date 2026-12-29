module
public import ConsensusLean.Milestones.SysOf
public import ConsensusLean.Spec.Occurs

@[expose] public section

/-! # The property table of one run

`RunTable` lists what lemmas about a changing validator set say about the reads of one run. The
statements for a fixed validator set (`Spec/Correct`) use `AlwaysRun`, `SleepyRun` and `HealthyRun`
instead. -/

namespace Consensus
open Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (L : Leaders F) (K : Advert) (rho : Run F E)

/-- **The property table of one run**, at given regimes and a given accountability row.

| outputs | always | healthy from a GST | sleepy | outage |
|---|---|---|---|---|
| all | `nested`, `nonFraming` | `healthyLive` | | |
| final | `finalMonotone`, `finalAccountable` | | | |
| available, stable | | `healedSafe` | `sleepySafe`, `sleepyLive` | |
| stable | | | | `persists` |

`finalAccountable` and the regime rows hold, or honest nodes saw a hash collision. -/
structure RunTable (healthy : Time → Prop) (sleepy : Prop) (outage : Time → Time → Time → Prop)
    (accountable : O.Id → Prop) : Prop where
  /-- A validator honest at `d` is not convicted by what nodes saw while honest by `d`. -/
  nonFraming : ∀ v d, rho.point.HonestAt v d → ¬ rho.Slashable (evidenceBy rho d) v
  /-- Final is a prefix of stable, and stable of available, in every honest read. -/
  nested : ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → O.output c₁ = some g₁ → O.output c₂ = some g₂ →
    (reads rho).Nested g₁ g₂
  /-- An honest node's final output never rolls back. -/
  finalMonotone : ∀ g, O.output .final = some g → (reads rho).Monotone g 0
  /-- Conflicting final reads are accountable, on any network. -/
  finalAccountable : ∀ g, O.output .final = some g → accountable g ∨ rho.HashCollision
  /-- Transactions reach every output from the heal point on. -/
  healthyLive : ∀ cap g, O.output cap = some g → ∀ i gst, healthy gst →
    LedOn L K rho cap i (readyFrom K rho gst) rho.horizon →
      (reads rho).TxLive (delays rho K.params.catchUp) g (healFrom K rho cap i gst)
        (delays rho (K.params.latency cap i)) ∨ rho.HashCollision
  /-- Ready readers agree and never roll back. -/
  sleepySafe : ∀ cap g, cap ≠ .final → O.output cap = some g → sleepy →
    (reads rho).ReadySafe (delays rho K.params.catchUp) g 0 ∨ rho.HashCollision
  /-- Transactions reach the available and stable outputs. -/
  sleepyLive : ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i, sleepy →
    LedOn L K rho cap i 0 rho.horizon →
      (reads rho).TxLive (delays rho K.params.catchUp) g 0
        (delays rho (K.params.latency cap i)) ∨ rho.HashCollision
  /-- After asynchrony, ready readers are safe again from the heal point on. -/
  healedSafe : ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i gst, healthy gst →
    LedOn L K rho cap i (readyFrom K rho gst) (healFrom K rho cap i gst) →
      (reads rho).ReadySafe (delays rho K.params.catchUp) g (healFrom K rho cap i gst) ∨
        rho.HashCollision
  /-- What a ready node read as stable at `T`, before the outage, is a prefix of every ready read
  of the available output (of the stable one if there is none) from the recovery point on. Nothing
  is claimed between the outage's start and that point. -/
  persists : ∀ g, O.output .stable = some g → ∀ T b₀ b₁, outage T b₀ b₁ →
    (reads rho).ProtectedReadyFrom (delays rho K.params.catchUp) g ((O.output .available).getD g)
      T (b₁ + delays rho K.params.recovery) ∨ rho.HashCollision

variable {L K rho}

end Consensus
end
