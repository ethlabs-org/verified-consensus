module
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.AnchorWindow
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Effective
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.FinalWindows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.HonestFinal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Requests to ePBS are finalized and take effect

Two facts about a healthy run are all that these rows need of the available chain and the messages:
its final window (`AnchorWindow`) and the healing of its proposals (`HealedFrom`). -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  {X : ℕ+} {g : Time}

/-- **Every request is finalized by the final deadline** (`SetCorrect.requested`), for any quorum
rule. -/
theorem epbs_requested (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
    (service : HealthyService (epbsLeaders ep) (epbsAdvert ep) rho g)
    (led : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X (readyFrom (epbsAdvert ep) rho g)
      rho.horizon)
    (fin : AnchorWindow (ep := ep) ⟨E, rho⟩ g X) :
    Requested (epbsAdvert ep) (epbsHost ep (pubOf E) hn) rho X g :=
  requested_of_honestFinal rfl (by change 1 ≤ (19 : Nat); decide) service.1
    (epbs_honestFinal rho hn led fin)

section Policy
variable {M : Mechanism} (hS : ep.quorum = M.quorum)
  (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
  (hv : rho.ExecutionValid)
  (service : HealthyService (epbsLeaders ep) (epbsAdvert ep) rho g)
  (led : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X
    (readyFrom (epbsAdvert ep) rho g) rho.horizon)
  (fin : AnchorWindow (ep := ep) ⟨E, rho⟩ g X)
  (hc : ¬ rho.HashCollision)
  (ht : 3 * ep.fgSlots ≤ ep.timeout)
  (healed : healFrom (epbsAdvert ep) rho .final X g +
      delays rho ((epbsAdvert ep).params.latency .final X) ≤ rho.horizon →
    ∀ s : Nat, healFrom (epbsAdvert ep) rho .final X g ≤
    slotStart (ep := ep) (V := V) ⟨E, rho⟩ s →
      HealedFrom (ep := ep) ⟨E, rho⟩ s rho.horizon)
include hS hv service led fin hc ht healed

/-- **Fresh finality of ePBS.** -/
theorem epbs_freshFinal :
    FreshFinal M (delays rho (epbsAdvert ep).params.catchUp)
      (epbsHost ep (pubOf E) hn) rho
      (healFrom (epbsAdvert ep) rho .final X g)
      ((epbsAdvert ep).params.latency .final X - 1)
      ((epbsAdvert ep).params.latency .final X + 1) := by
  refine (epbs_link rho hn hv hc).freshFinal_of_windows hv (epbsHost_counts hS)
    (Nat.le_add_left 1 _) ?_ service (fun h => epbs_chained rho hn hv hc (healed h))
    (epbs_finalWindows rho hn hv hc ht led fin)
  have hΔ := E.ΔAC_pos
  change max g 0 + (19 : Time) * E.ΔAC + 1 ≤ max g 0 +
    (↑(40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75) : Time) * E.ΔAC
  have hΔ1 : (1 : Time) ≤ E.ΔAC := hΔ
  have hcoef : (20 : Time) ≤ (↑(40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75) : Time) :=
    Int.ofNat_le.mpr (show (20 : Nat) ≤ 40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75 by omega)
  linarith [mul_le_mul_of_nonneg_right hcoef hΔ.le]

/-- **Requests take effect by the public deadline** (`SetCorrect.effective`). -/
theorem epbs_effective (hM : M.HandsOver) {r : Nat} (one : 1 ≤ r) (settles : M.Settles r)
    (bound : FaultsBelow (epbsAdvert ep) M
      (epbsHost ep (pubOf E) hn) rho) {u : V} {k : Nat}
    {v : V} {j : Nat} (hu : Goldilocks.TableRule.HonestCut rho u k) (hj : j ≤ rho.events.length)
    (hr : rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) v
      (rho.cutTime j))
    (hd : takesEffect (epbsAdvert ep) M
      (settleBy r (epbsAdvert ep))
      (epbsHost ep (pubOf E) hn) rho X g u k ≤ rho.cutTime j) :
    let N := epbsHost ep (pubOf E) hn
    tablesOf M N (headAt N rho v j) ≠ [] ∧ ∀ H ∈ tablesOf M N (headAt N rho v j),
      requests (finalChain (nodeAt N rho u k)) <+: H :=
  effective_of_freshFinal one hM settles (by change 1 ≤ (19 : Nat); decide) (by omega) (by omega)
    (epbs_freshFinal hS rho hn hv service led fin hc ht healed)
    (epbs_finalFacts hS hM rho hn hv hc (K := epbsAdvert ep) le_rfl) bound
    (epbs_headFacts hS rho hn hv hc) hu hj hr hd

end Policy
end Consensus.EpbsGoldilocks
end
