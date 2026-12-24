module
public import ConsensusLean.Spec.Problem.Properties
public import ConsensusLean.Spec.Problem.Network

public section

/-! # Derived notions (L0; not on the trusted surface)

Not needed to read `CorrectProtocol`: no definition of `Behaviour`, `Adequate`,
`Realizable` or `CorrectProtocol`, and no L1/L2 definition that the endpoints read, uses
them. The Goldilocks baseline sheet read them, and this file was in `trusted_paths`
for it; the sheet is archived and no trusted statement reads them, so the file
left the list. It holds those definitions and their characterising lemmas (which
must sit with the unexposed bodies); other derived notions and their
lemmas are in `DerivedFacts.lean`. Names and bodies are those of the trusted files
they came from. -/

namespace Consensus

namespace EnvPoint

variable {V : Type} [Fintype V] (p : EnvPoint V)

/-- Fewer than fraction `β` of all validators are faulty. -/
def FaultsBelow (β : ℚ) : Prop := (p.faultCount p.horizon : ℚ) < β * Fintype.card V

variable {p} in
theorem faultsBelow_iff {β : ℚ} :
    p.FaultsBelow β ↔ (p.faultCount p.horizon : ℚ) < β * Fintype.card V :=
  Iff.rfl

end EnvPoint

namespace Trace

variable {V α Id : Type} (tr : Trace V α Id)

/-- No two honest reads of `g` at cuts from `t₀` on conflict. -/
abbrev Agree (g : Id) (t₀ : Time) : Prop := tr.AgreeAmong (fun v t => tr.point.HonestAt v t) g t₀

/-- Safety of `g` from `t₀`. -/
def Safe (g : Id) (t₀ : Time) : Prop := tr.Agree g t₀ ∧ tr.Monotone g t₀

variable {tr} in
theorem safe_iff {g : Id} {t₀ : Time} : tr.Safe g t₀ ↔ tr.Agree g t₀ ∧ tr.Monotone g t₀ := Iff.rfl

end Trace

end Consensus

end
