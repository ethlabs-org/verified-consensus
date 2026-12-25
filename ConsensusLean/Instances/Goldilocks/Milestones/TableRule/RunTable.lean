module
public import ConsensusLean.Milestones.SysOf
public import ConsensusLean.Spec.Occurs

@[expose] public section

/-! # The property table of one run

`RunTable` lists everything that the older statements with a changing validator set claim about the
reads of one run. The statements for a fixed validator set (`Spec/Correct`) use `AlwaysRun`,
`SleepyRun` and `HealthyRun` instead; `RunTable.of_groups` derives the table from them on every run
without a forged signature. -/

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

/-- The guarantees of `Spec/Correct` give the table on every run without a forged signature. -/
theorem RunTable.of_groups {healthy : Time → Prop} {sleepy : Prop}
    {outage : Time → Time → Time → Prop} {accountable : O.Id → Prop} (hv : rho.ExecutionValid)
    {txs : (protoOf F E).Object → List Tx} (always : AlwaysRun rho txs accountable)
    (regimes : SleepyRun L K rho sleepy outage ∧ HealthyRun L K rho healthy ∨
      rho.Forgery ∨ rho.HashCollision) :
    RunTable L K rho healthy sleepy outage accountable := by
  have r := regimes.imp_right fun h => h.resolve_left hv.unforged
  exact {
    nonFraming := fun v d hd => (always.nonFraming v d hd).resolve_right
      fun ⟨i, w, o, o', t, h, _, h'⟩ =>
        hv.unforged ⟨v, i, w, o, o', t, h, (hv.in_horizon _ (List.mem_of_getElem? h)).2, h'⟩
    nested := always.nested
    finalMonotone := always.finalMonotone
    finalAccountable := always.finalAccountable
    healthyLive := fun c g hg i s h l => r.imp_left fun q => q.2.healthyLive c g hg i s h l
    sleepySafe := fun c g hc hg h => r.imp_left fun q => q.1.sleepySafe c g hc hg h
    sleepyLive := fun c g hc hg i h l => r.imp_left fun q => q.1.sleepyLive c g hc hg i h l
    healedSafe := fun c g hc hg i s h l => r.imp_left fun q => q.2.healedSafe c g hc hg i s h l
    persists := fun g hg T b₀ b₁ h => r.imp_left fun q => q.1.persists g hg T b₀ b₁ h }

end Consensus
end
