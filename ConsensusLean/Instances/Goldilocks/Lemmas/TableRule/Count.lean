module
public import ConsensusLean.Milestones.SysOf
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The fault count is an extra premise

The healthy case of `TableRule.Correct` does not bound the number of faulty validators, and
`FaultsBelow` does not imply such a bound. With the bound stated, the claims follow. -/

namespace Consensus.Goldilocks.TableRule
open Model

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {L : Leaders F} {K : Advert} {rho : Run F E}

/-- `Healthy` is the healthy service and the fault count. -/
theorem healthy_iff {g : Time} : Healthy K rho g ↔
    (rho.point.faultCount rho.horizon : ℚ) < K.params.β * Fintype.card V ∧
      HealthyService K rho g :=
  ⟨fun ⟨a, ⟨b, c⟩, d, e⟩ => ⟨b, a, c, d, e⟩, fun ⟨b, a, c, d, e⟩ => ⟨a, ⟨b, c⟩, d, e⟩⟩

/-- Where a committee is not empty, some validator in it stays honest. -/
theorem HealthyService.somebody_honest {g t : Time} (h : HealthyService K rho g)
    (hK : K.params.βK ≤ 1) (ht : max g 0 ≤ t) (htb : t ≤ rho.horizon)
    (hne : (committee rho t).Nonempty) :
    ∃ v ∈ committee rho t, v ∉ rho.point.faultyAt rho.horizon := by
  by_contra hn
  push Not at hn
  have hb := h.2.2.2 t ht htb hne
  rw [Finset.inter_eq_right.mpr hn] at hb
  have h0 : (0 : ℚ) < (committee rho t).card := by exact_mod_cast Finset.card_pos.mpr hne
  have := mul_le_mul_of_nonneg_right hK h0.le
  linarith

/-- In a healthy run every honest node is ready, from the time at which readers can be. -/
theorem HealthyService.ready {g t : Time} (h : HealthyService K rho g)
    (ht : readyFrom K rho g ≤ t) (hh : t ≤ rho.horizon) {v : V} (hv : rho.point.HonestAt v t) :
    rho.point.Ready (delays rho K.params.catchUp) v t := by
  refine ⟨hv, fun s hs hst => h.2.1 v s ?_ (hst.trans hh) fun hf => hv (rho.faultyAt_mono hst hf)⟩
  have : max g 0 + delays rho K.params.catchUp + 1 ≤ t := ht
  exact le_trans (by linarith) ((le_max_right _ _).trans hs)

/-- A smaller healthy case has the same table. -/
theorem healthy_mono {h h' : Time → Prop} {s o a} (H : RunTable L K rho h s o a)
    (hh : ∀ g, h' g → h g) : RunTable L K rho h' s o a where
  nonFraming := H.nonFraming
  nested := H.nested
  finalMonotone := H.finalMonotone
  finalAccountable := H.finalAccountable
  healthyLive cap g hg i gst h := H.healthyLive cap g hg i gst (hh gst h)
  sleepySafe := H.sleepySafe
  sleepyLive := H.sleepyLive
  healedSafe cap g hc hg i gst h := H.healedSafe cap g hc hg i gst (hh gst h)
  persists := H.persists

end Run

/-- **The claims with the fault count**: every valid run of a correct protocol has the table at
`Healthy` and the weight bound. -/
theorem Correct.with_count {O : OutputSchema} {F : ProtocolFamily O} {L : Leaders F} {K : Advert}
    {M : Mechanism} {D : K.Idx → Nat → Nat} {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub}
    (H : Correct L K M D N) {V : Type} [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V)
    {E : Env V} {rho : Run F E} (hv : rho.ExecutionValid) :
    RunTable L K rho (fun g => Healthy K rho g ∧ FaultsBelow K M (N (pubOf E) hn) rho)
      ((weighted L K M N).sleepy rho) ((weighted L K M N).outage rho)
      (WeightAccountable K M (N (pubOf E) hn) rho) :=
  healthy_mono ((H.2.2.2.2.2 V hn).1 E rho hv).1 fun _ h => ⟨(healthy_iff.mp h.1).2, fun _ => h.2⟩

end Consensus.Goldilocks.TableRule
end
