module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.TryVote

public section

/-! # Goldilocks AC: slots of forwarded votes, and what an admission leaves unchanged

`Growing/AC/Writer` uses the slot window to show that the pool of an honest writer holds the
slot-`s` votes of a voter of slot `s + 1` (A1.2, A1.8 (d)). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {proposer : Nat → Fin sp.n}

/-! ## The AC functions -/

theorem admitVote_restartTime (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    (admitVote sp A t v).restartTime = A.restartTime := by
  rw [admitVote_state]

theorem optimistic_pool (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (optimisticConfirmation sp A Φ t).pool = A.pool := by
  exact optimistic_pool_eq A Φ t

/-! ## Over an AC trace -/

/-- A slot-`s` vote forwarded at a time `τ ∈ [t_s, t_s + 5Δ]` is of the slot of every time of
`[τ, τ + Δ)` or the previous one. -/
theorem slot_window_of_forward {s : Nat} {τ τ' : Time} (hτ : 0 ≤ τ) (hsτ : sp.ts s ≤ τ)
    (hττ' : τ ≤ τ') (hτ' : τ' ≤ sp.ts s + 5 * sp.Δ) :
    ∀ t, τ ≤ t → t < τ + sp.Δ → (sp.slot t : Int) - 1 ≤ s ∧ s ≤ sp.slot t := by
  intro t h₁ h₂
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have ht : 0 ≤ t := hτ.trans h₁
  have ha := (ts_le_iff_le_slot sp ht s).1 (hsτ.trans h₁)
  have hb : ¬ ((s + 2 : Nat) : Int) ≤ sp.slot t := fun h => by
    have h' := (ts_le_iff_le_slot sp ht _).2 h
    have h2 : sp.ts ((s + 2 : Nat) : Int) = sp.ts s + 8 * sp.Δ := by
      simp only [ACParams.ts]; push_cast; ring
    rw [h2] at h'; linarith only [h', h₂, hττ', hτ', hΔ]
  omega

end Consensus.Goldilocks.AC

end
