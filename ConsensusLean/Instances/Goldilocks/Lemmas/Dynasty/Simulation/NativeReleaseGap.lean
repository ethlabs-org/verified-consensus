module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SignedRowService
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.HeldTick
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

/-- A release gap publishes an actual signature from any later healthy start.
No wakefulness before that start is required, even when signing preceded GST. -/
theorem projectedTrace_sign_released_by_gap (hv : rho.ExecutionValid) {R : Nat}
    (hgap : ReleaseGapAt (S.params (pubOf E) hn).toParams (S.release (pubOf E)) R 0)
    {y : Fin (Fintype.card V)} {i : Nat} {a : FG.Att (Fintype.card V)}
    (hsign : (projectedTrace S epochOf rho hn).SignAt y i a)
    {b : Time} (hb0 : 0 ≤ b) (hsb : (projectedTrace S epochOf rho hn).time i ≤ b)
    (hhor : b + (R : Time) * E.ΔAC ≤ rho.horizon)
    (hh : rho.point.HonestAt (rho.key y) (b + (R : Time) * E.ΔAC))
    (hawake : rho.point.AwakeOnClosed (rho.key y) b (b + (R : Time) * E.ΔAC)) :
    ∃ u ≤ b + (R : Time) * E.ΔAC,
      rho.releases (rho.key y) (attObj (binding := S.vote) a) u := by
  obtain ⟨t, hbt, htb, hrelease⟩ := hgap y b hb0
  have htb' : t ≤ b + (R : Time) * E.ΔAC := htb
  have hst := hsb.trans hbt
  rcases hst.eq_or_lt with heq | hlt
  · exact ⟨_, hst.trans htb',
      projectedTrace_sign_released S epochOf rho hn hv hsign (heq ▸ hrelease)⟩
  · obtain ⟨u, hut, hu⟩ := projectedTrace_sign_released_by_awake S epochOf rho hn hv hsign hlt
      (hb0.trans hbt) (htb'.trans hhor)
      (fun hf => hh (rho.faultyAt_mono htb' hf)) (hawake t hbt htb') hrelease
    exact ⟨u, hut.trans htb', hu⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
