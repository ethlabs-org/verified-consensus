module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks: the relay window of a proposal call

`proposal_relay_deadline`: with the caller's restarts up to an `ac_proposal` call at `t_s` at or
before `t_{s−1}`, the relay deadline of an acceptance by `t_{s−1} + 2Δ` is at most `t_{s−1} + 3Δ`
at every cut up to the call, and the call is after it. The restart premise is supplied by the user
(`proposal_call_restarts`). -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload)

variable {sp : ACParams} {FGP : Type}

/-- **The relay window before a proposal call**: let `p`'s call at cut `i` be at `t_s`, with
every restart of `p` up to `i` at or before `t_{slot(i)−1}`. Then the deadline of an acceptance
at `kx`, by `t_{s−1} + 2Δ`, is at most `t_{s−1} + 3Δ` at every cut up to `i`, and at most the
time of `i`. -/
theorem proposal_relay_deadline {A : ACInterface sp.toParams FGP} {T : ACTrace A}
    {p : Fin sp.n} {i kx s : Nat} (hti : T.time i = sp.ts s)
    (hrs : ∀ c ≤ i, T.RestartAt p c → T.time c ≤ sp.ts ((sp.slot (T.time i) : Int) - 1))
    (hkx : T.time kx ≤ sp.ts ((s : Int) - 1) + 2 * sp.Δ) :
    (∀ c ≤ i, T.deadline p c (T.time kx) ≤ sp.ts ((s : Int) - 1) + 3 * sp.Δ) ∧
      T.deadline p i (T.time kx) ≤ T.time i := by
  have hΔ := sp.toParams.hΔ
  have hsi : sp.slot (T.time i) = s := by
    rw [hti]; simpa using (AC.slot_arithmetic sp s).1 0 (by omega)
  have hts : sp.ts (s : Int) = sp.ts ((s : Int) - 1) + 4 * sp.Δ := by
    simp only [ACParams.ts]; ring
  rw [hsi] at hrs
  have hdl : ∀ c ≤ i, T.deadline p c (T.time kx) ≤ sp.ts ((s : Int) - 1) + 3 * sp.Δ :=
    fun c hc' => by
      have h1 := ac_deadline_le_of_restarts (T := T)
        (fun k hk hrk => hrs k (hk.trans hc') hrk) (T.time kx)
      have h2 := max_le hkx (show sp.ts ((s : Int) - 1) ≤ sp.ts ((s : Int) - 1) + 2 * sp.Δ from
        le_add_of_nonneg_right (mul_nonneg zero_le_two hΔ.le))
      linarith only [h1, h2]
  refine ⟨hdl, ?_⟩
  have := hdl i le_rfl
  linarith only [this, hti, hts, hΔ]

end Consensus.Goldilocks.Compose

end
