module
public import ConsensusLean.Instances.Goldilocks.TableRule.Statement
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
theorem healthy_iff {g : Time} : Healthy L K rho g ↔
    (rho.point.faultCount rho.horizon : ℚ) < K.params.β * Fintype.card V ∧
      HealthyService L K rho g :=
  ⟨fun ⟨a, ⟨b, c⟩, d, e⟩ => ⟨b, a, c, d, e⟩, fun ⟨b, a, c, d, e⟩ => ⟨a, ⟨b, c⟩, d, e⟩⟩

/-- Where a committee is not empty, some validator in it stays honest. -/
theorem HealthyService.somebody_honest {g t : Time} (h : HealthyService L K rho g)
    (hK : K.params.βK ≤ 1) (ht : max g 0 ≤ t) (htb : t ≤ rho.horizon)
    (hne : (committee L rho t).Nonempty) :
    ∃ v ∈ committee L rho t, v ∉ rho.point.faultyAt rho.horizon := by
  by_contra hn
  push Not at hn
  have hb := h.2.2.2 t ht htb hne
  rw [Finset.inter_eq_right.mpr hn] at hb
  have h0 : (0 : ℚ) < (committee L rho t).card := by exact_mod_cast Finset.card_pos.mpr hne
  have := mul_le_mul_of_nonneg_right hK h0.le
  linarith

/-- In a healthy run every honest node is ready, from the time at which readers can be. -/
theorem HealthyService.ready {g t : Time} (h : HealthyService L K rho g)
    (ht : readyFrom K rho g ≤ t) (hh : t ≤ rho.horizon) {v : V} (hv : rho.point.HonestAt v t) :
    rho.point.Ready (delays rho K.params.catchUp) v t := by
  refine ⟨hv, fun s hs hst => h.2.1 v s ?_ (hst.trans hh) fun hf => hv (rho.faultyAt_mono hst hf)⟩
  have : max g 0 + delays rho K.params.catchUp + 1 ≤ t := ht
  exact le_trans (by linarith) ((le_max_right _ _).trans hs)

/-- A smaller healthy case has the same guarantees. -/
theorem healthy_mono {h h' : Time → Prop} (H : HealthyRun L K rho h) (hh : ∀ g, h' g → h g) :
    HealthyRun L K rho h' where
  healthyLive cap g hg i gst h := H.healthyLive cap g hg i gst (hh gst h)
  healedSafe cap g hc hg i gst h := H.healedSafe cap g hc hg i gst (hh gst h)

end Run

/-- The guarantees under the regimes, on a run in which cryptography did not fail. -/
theorem Correct.regimes {O : OutputSchema} {F : ProtocolFamily O} {L : Leaders F} {K : Advert}
    {M : Mechanism} {D : K.Idx → Nat → Nat} {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub}
    (H : Correct L K M D N) {V : Type} [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V)
    {E : Env V} {rho : Run F E} (hr : Clean rho) :
    SleepyRun L K rho ((weighted L K M N).sleepy rho) ((weighted L K M N).outage rho) ∧
      HealthyRun L K rho ((weighted L K M N).healthy rho) ∧
      SetCorrect L K M D (N (pubOf E) hn) rho :=
  (((H.2.2.2.2.2 V hn).1 E rho hr.1).2.2).resolve_right (not_or.2 hr.2)

/-- **The healthy guarantees with the fault count**: every clean run of a correct protocol has them
at `Healthy` and the weight bound. -/
theorem Correct.with_count {O : OutputSchema} {F : ProtocolFamily O} {L : Leaders F} {K : Advert}
    {M : Mechanism} {D : K.Idx → Nat → Nat} {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub}
    (H : Correct L K M D N) {V : Type} [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V)
    {E : Env V} {rho : Run F E} (hr : Clean rho) :
    HealthyRun L K rho fun g => Healthy L K rho g ∧ FaultsBelow K M (N (pubOf E) hn) rho :=
  healthy_mono (H.regimes hn hr).2.1 fun _ h => ⟨(healthy_iff.mp h.1).2, fun _ => h.2⟩

end Consensus.Goldilocks.TableRule
end
