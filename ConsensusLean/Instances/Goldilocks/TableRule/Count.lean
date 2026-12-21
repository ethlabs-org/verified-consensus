module
public import ConsensusLean.Instances.Goldilocks.TableRule.Statement
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The fault count is not stated separately

The healthy case of `TableRule.Correct` does not state a bound on the number of faulty validators.
`FaultsBelow` implies one on every run with a node honest at time zero, because it charges the
genesis table (`count_of_faultsBelow`). So this healthy case and the one with `Healthy` agree there. -/

namespace Consensus.Goldilocks.TableRule
open Model FG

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

/-- **The weight bound implies the count**: at time zero every head is genesis, whose table gives
every key weight one and is charged with all faults up to the horizon. -/
theorem count_of_faultsBelow {M : Mechanism} {N : Host F (pubOf E)} (hF : M.applied M.start ≠ [])
    {v : V} (h0 : headAt N rho v 0 = []) (hv : rho.point.HonestAt v 0)
    (h : FaultsBelow K M N rho) :
    (rho.point.faultCount rho.horizon : ℚ) < K.params.β * Fintype.card V := by
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hF
  have mem : [] ∈ tablesOf M N ([] : List (FGBlock N.P.n)) := by
    change [] ∈ (M.applied M.start).map fun k => (requests ([] : List (FGBlock N.P.n))).take k
    exact List.mem_map.mpr ⟨k, hk, by simp [requests, txs]⟩
  have unit : ∀ X : Finset V, weightIn rho [] X = X.card := fun X => by
    change ∑ v ∈ X, 1 = X.card
    simp
  have := (h v 0 ⟨Nat.zero_le _, hv⟩ [] (Or.inl h0.symm) [] mem).2
  rw [unit, unit, Finset.card_univ] at this
  exact this

end Run

/-- **The claims with the fault count**: every valid run of a correct protocol has the table at
`Healthy` and the weight bound. -/
theorem Correct.with_count {O : OutputSchema} {F : ProtocolFamily O} {L : Leaders F} {K : Advert}
    {M : Mechanism} {D : K.Idx → Nat → Nat} {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub}
    (H : Correct L K M D N) {V : Type} [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V)
    {E : Env V} {rho : Run F E} (hv : rho.ExecutionValid) :
    RunTable L K rho (fun g => Healthy L K rho g ∧ FaultsBelow K M (N (pubOf E) hn) rho)
      ((weighted L K M N).sleepy rho) ((weighted L K M N).outage rho)
      (WeightAccountable K M (N (pubOf E) hn) rho) :=
  healthy_mono ((H.2.2.2.2.2 V hn).1 E rho hv).1 fun _ h => ⟨(healthy_iff.mp h.1).2, fun _ => h.2⟩

end Consensus.Goldilocks.TableRule
end
