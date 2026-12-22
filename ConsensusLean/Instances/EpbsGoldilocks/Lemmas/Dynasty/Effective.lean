module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.AnchorWindow
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Spec
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Effective
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.FinalWindows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.HonestFinal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.Link
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Requests to ePBS with dynasties are finalized and take effect

Two facts about a healthy run are all that these rows need of the available chain and the messages:
its final window (`AnchorWindow`) and the healing of its proposals (`HealedFrom`). -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule Goldilocks.DynastyRule

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid)
  {X : ℕ+} {g : Time}
  (service : HealthyService (epbsLeaders ep) (epbsAdvert ep) rho g)
  (led : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X (readyFrom (epbsAdvert ep) rho g)
    rho.horizon)
  (fin : AnchorWindow (ep := ep) ⟨E, rho⟩ g X)

include service led fin in
/-- **Every request is finalized by the final deadline** (`SetCorrect.requested`), for any quorum
rule. -/
theorem epbs_requested : Requested (epbsAdvert ep) (epbsHost ep (pubOf E) hn) rho X g :=
  requested_of_honestFinal rfl (by change 1 ≤ (19 : Nat); decide) service.1
    (epbs_honestFinal rho hn led fin)

section Dynasties
variable (hc : ¬ rho.HashCollision)
  (hQ : (epbsHost ep (pubOf E) hn).P.fg.quorum = dynasty.quorum (epbsHost ep (pubOf E) hn).P.fg)
  (ht : 3 * ep.fgSlots ≤ ep.timeout)
  (healed : ∀ s : Nat, healFrom (epbsAdvert ep) rho .final X g ≤
    slotStart (ep := ep) (V := V) ⟨E, rho⟩ s → HealedFrom (ep := ep) ⟨E, rho⟩ s rho.horizon)
include hv service led fin hc hQ ht healed

/-- **Fresh finality of ePBS with dynasties.** -/
theorem epbs_freshFinal :
    FreshFinal (delays rho (epbsAdvert ep).params.catchUp) (epbsHost ep (pubOf E) hn) rho
      (healFrom (epbsAdvert ep) rho .final X g) ((epbsAdvert ep).params.latency .final X - 1)
      ((epbsAdvert ep).params.latency .final X + 1) := by
  refine (epbs_link rho hn hv hc).freshFinal_of_windows hv hQ (Nat.le_add_left 1 _) ?_ service
    (fun _ => epbs_chained rho hn hv hc healed) (epbs_finalWindows rho hn hv hc ht led fin)
  have hΔ := E.ΔAC_pos
  change max g 0 + (19 : Time) * E.ΔAC + 1 ≤ max g 0 +
    (↑(40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75) : Time) * E.ΔAC
  have hΔ1 : (1 : Time) ≤ E.ΔAC := hΔ
  have hcoef : (20 : Time) ≤ (↑(40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75) : Time) :=
    Int.ofNat_le.mpr (show (20 : Nat) ≤ 40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75 by omega)
  linarith [mul_le_mul_of_nonneg_right hcoef hΔ.le]

/-- **Requests take effect by the public deadline of dynasties** (`SetCorrect.effective`). -/
theorem epbs_effective
    (bound : FaultsBelow (epbsAdvert ep) dynasty (epbsHost ep (pubOf E) hn) rho) {u : V} {k : Nat}
    {v : V} {j : Nat} (hu : Goldilocks.TableRule.HonestCut rho u k) (hj : j ≤ rho.events.length)
    (hr : rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) v (rho.cutTime j))
    (hd : takesEffect (epbsAdvert ep) dynasty (Goldilocks.DynastyRule.deadline (epbsAdvert ep))
      (epbsHost ep (pubOf E) hn) rho X g u k ≤ rho.cutTime j) :
    let N := epbsHost ep (pubOf E) hn
    tablesOf dynasty N (headAt N rho v j) ≠ [] ∧ ∀ H ∈ tablesOf dynasty N (headAt N rho v j),
      requests (finalChain (nodeAt N rho u k)) <+: H :=
  effective_of_freshFinal (by change 1 ≤ (19 : Nat); decide) (by omega) (by omega)
    (epbs_freshFinal rho hn hv service led fin hc hQ ht healed)
    (epbs_finalFacts rho hn hv hc hQ (K := epbsAdvert ep) le_rfl) bound
    (epbs_headFacts rho hn hv hc hQ) hu hj hr hd

end Dynasties
end Consensus.EpbsGoldilocks
end
