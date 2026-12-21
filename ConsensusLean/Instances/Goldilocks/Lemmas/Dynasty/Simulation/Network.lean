module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ScheduledPublication
public import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)

/-- Normal network service at a ready reader, strictly before its observation.
This is only the holding part: native admission is a separate obligation. -/
theorem publication_held_ready {g : Time} (hnet : rho.log.PSync rho.point g)
    {v w : V} {o : Wire (Fintype.card V) S.vote} {τ T c : Time}
    (hrel : rho.releases v o τ) (hv : rho.point.HonestAt v τ)
    (hrow : ¬ rho.log.fgAtt o) (hT : T ≤ rho.horizon)
    (hdelay : E.ΔAC ≤ c + 1)
    (hτ : τ ≤ T - E.ΔAC) (htime : max 0 g + E.ΔAC ≤ T)
    (hr : rho.point.Ready c w T) :
    rho.log.Held rho.point w o (T - 1) := by
  let a := T - E.ΔAC
  have ha : 0 ≤ a := by
    have := le_max_left (0 : Time) g
    dsimp only [a]; linarith
  have hga : g ≤ a := by
    have := le_max_right (0 : Time) g
    dsimp only [a]; linarith
  have hmax : max a g = a := max_eq_left hga
  have he : max a g + E.ΔAC - 1 = T - 1 := by rw [hmax]; dsimp only [a]; ring
  have hr' : rho.point.HonestAt w T ∧
      rho.point.AwakeOnClosed w (max 0 (T - c - 1)) T := hr
  have hh : rho.point.HonestAt w (T - 1) := by
    intro hf
    exact hr'.1 (rho.faultyAt_mono (show T - 1 ≤ T by linarith) hf)
  have hw : rho.point.AwakeOnClosed w a (T - 1) := by
    intro u hau hut
    apply hr'.2 u (max_le (ha.trans hau) ?_) (show u ≤ T by linarith)
    dsimp only [a] at hau
    linarith
  have h := hnet.msgs v o τ hrel hv hrow w a hτ
    (he.symm ▸ (show T - 1 ≤ rho.point.horizon by change T - 1 ≤ rho.horizon; linarith))
    (he.symm ▸ (show T - 1 ≤ rho.point.horizon by change T - 1 ≤ rho.horizon; linarith))
    (he.symm ▸ hh) (he.symm ▸ hw)
  change rho.log.Held rho.point w o (max a g + E.ΔAC - 1) at h
  rwa [he] at h

variable (hn : 1 ≤ Fintype.card V)

end Consensus.Goldilocks.Dynasty.Simulation

end
