module
public import ConsensusLean.Milestones.System
import ConsensusLean.Lemmas.Problem.SleepyIn
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A shorter look-back is a weaker assumption

Outage participation counts everyone who was awake in the look-back `η` and is not ready against the
threshold, and it asks for ready members that were awake for the catch-up `c`. With a shorter
look-back and a shorter catch-up more members are ready, and nobody new counts against them. So
participation at `η` and `c` gives participation at every positive `η' ≤ η` and every `c' ≤ c`. -/

namespace Consensus.EnvPoint

variable {V : Type} [Fintype V] [DecidableEq V] {p : EnvPoint V} {K : Time → Finset V} {θ : ℚ}
  {η η' c c' W a b : Time}

theorem SleepyIn.lookBack_mono (h : p.SleepyIn K θ η c W a b) (h0 : 0 ≤ θ) (ha : 0 ≤ a)
    (hη' : 0 < η') (hη : η' ≤ η) (hc' : 0 ≤ c') (hc : c' ≤ c) : p.SleepyIn K θ η' c' W a b := by
  classical
  intro t hat htb hK
  replace h := h t hat htb hK
  have ht := ha.trans hat
  dsimp only at h ⊢
  set q := p.retain (p.lookAhead W t)
  rw [ite_eq_right (hη'.trans_le hη).not_ge] at h
  rw [ite_eq_right hη'.not_ge]
  have hR : q.readyAt c t ⊆ q.readyAt c' t := fun v hv => by
    obtain ⟨hon, hw⟩ := (Finset.mem_filter.1 hv).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hon, fun u hu hut =>
      hw u ((max_le_max_left 0 (by linarith)).trans hu) hut⟩
  have hR' : q.readyAt c' t ⊆ q.awakeIn (max 0 (t - η)) t := fun v hv => by
    obtain ⟨hon, hw⟩ := (Finset.mem_filter.1 hv).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, t, max_le ht (by linarith), le_rfl, hon,
      hw t (max_le ht (by linarith)) le_rfl⟩
  have hA : q.awakeIn (max 0 (t - η')) t ⊆ q.awakeIn (max 0 (t - η)) t := fun v hv => by
    obtain ⟨-, u, hu, hv⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u,
      (max_le_max_left 0 (by linarith)).trans hu, hv⟩
  have hU : (q.readyAt c' t ∪ q.awakeIn (max 0 (t - η')) t ∪ q.faultyAt t) ∩ K t ⊆
      (q.readyAt c t ∪ q.awakeIn (max 0 (t - η)) t ∪ q.faultyAt t) ∩ K t :=
    Finset.inter_subset_inter (Finset.union_subset_union
      ((Finset.union_subset hR' hA).trans Finset.subset_union_right) le_rfl) le_rfl
  calc _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hU) h0
    _ < _ := h
    _ ≤ _ := by exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter hR le_rfl)

theorem CommitteeSleepyOn.lookBack_mono (h : p.CommitteeSleepyOn K θ η c W a b) (h0 : 0 ≤ θ)
    (ha : 0 ≤ a) (hη' : 0 < η') (hη : η' ≤ η) (hc' : 0 ≤ c') (hc : c' ≤ c) :
    p.CommitteeSleepyOn K θ η' c' W a b :=
  sleepyIn_iff_committee.1 ((sleepyIn_iff_committee.2 h).lookBack_mono h0 ha hη' hη hc' hc)

theorem EtaSleepyOn.lookBack_mono (h : p.EtaSleepyOn θ η c W a b) (h0 : 0 ≤ θ)
    (ha : 0 ≤ a) (hη' : 0 < η') (hη : η' ≤ η) (hc' : 0 ≤ c') (hc : c' ≤ c) :
    p.EtaSleepyOn θ η' c' W a b := by
  rcases isEmpty_or_nonempty V with _ | _
  · intro t hat htb
    have h := h t hat htb
    unfold EtaReadyAbove at h
    rw [ite_eq_right (hη'.trans_le hη).not_ge] at h
    simp [Finset.eq_empty_of_isEmpty] at h
  · exact sleepyIn_univ_iff_eta.1 (h.sleepyIn.lookBack_mono h0 ha hη' hη hc' hc)

end Consensus.EnvPoint

end
