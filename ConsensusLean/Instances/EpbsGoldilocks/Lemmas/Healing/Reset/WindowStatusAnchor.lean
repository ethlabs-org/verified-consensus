module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowPendingAnchor
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WarmStatusStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain

/-! # The status anchor of the retained written locks in a warm window

`StatusAnchorInputIH` over the written locks of the warm floor `s₀ + k` whose effective target is
the raw target, slow only if held. An honest HEAD cast above such a lock `l` records a walk anchor
comparable with `l`'s target: this is `walkAnchor_comparable_of_writtenAnyHeld` at the target
itself, which the ballots before the cast extend by the status carry (`StatusPrior`). Demoted
labels of the cast state need no status of their own. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The retained written locks with held slow sources**: written locks of floor `σ` by `z`
whose effective target is the raw target, slow only if held. -/
abbrev WrittenRetainedHeld (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time) :
    Lock → Nat → Prop :=
  fun l n => WrittenRetained r σ z l n ∧ (l.fast = false → HeldLock r l n)

set_option linter.unusedVariables false in
/-- **I4 for the retained written locks with held slow sources**: the status anchor under the
joint induction (`StatusAnchorInputIH`) for the written locks of the warm floor `s₀ + k` by
`z = ts(N) + 2Δ` whose effective target is the raw target, slow only if held. -/
theorem statusAnchorInputIH_writtenRetainedHeld {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : RunHealthy r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) :
    StatusAnchorInputIH r (WrittenRetainedHeld r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) := by
  rw [statusAnchorInputIH_iff]
  intro l n hl hst a j ha hjz hla hab P hP hPr _ hprior _ hSP q hq hqa hTroot aq dq hd
  have hv := hh.clean.1
  -- the status carry before the cast puts the target below the earlier ballots above it
  have hcarry : ∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot →
      RunExtends r l.target b.target := fun b j' hj' hb hbs =>
    statusPrior_iff.mp hSP l n hl hst b j' hj' hb
      ((cutTime_le hv (by omega) (emittedAt_lt_length hv ha)).trans hjz) hbs
      (hprior b j' hj' hb hbs)
  obtain ⟨-, -, -, -, -, -, -, hAnch⟩ := castFrame_facts hv hq hqa
  rcases walkAnchor_comparable_of_writtenAnyHeld hh hnet hb hg
    ⟨(writtenRetained_iff.mp hl.1).1, hl.2⟩ rfl (runExtends_iff.mpr ⟨P, hP, .refl⟩) ha hjz hla
    hcarry hq hqa hd (hAnch _ hTroot) with h | h
  · exact ⟨l.target, h, Or.inl .refl⟩
  · exact ⟨aq, .refl, Or.inr h⟩

end Consensus.EpbsGoldilocks

end
