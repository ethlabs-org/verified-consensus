module
public import ConsensusLean.Milestones.System
import ConsensusLean.Lemmas.Problem.Facts.Atoms
import ConsensusLean.Lemmas.Problem.Facts.Regimes

public section

/-! # The certified participation condition, as the proofs read it

The certified regimes state participation once, for a set `K t` of validators (`EnvPoint.SleepyIn`).
The proofs use a form for committees (`CommitteeSleepyOn`) and one for all validators, with a
look-back (`EtaSleepyOn`) and without (`SleepyOn`). They are the same conditions, except that
`SleepyIn` asks nothing when there is no validator at all. -/

namespace Consensus.EnvPoint

variable {V : Type} [Fintype V] [DecidableEq V] {p : EnvPoint V} {K : Time → Finset V} {θ : ℚ}
  {η c W a b : Time}

theorem sleepyIn_iff_committee :
    p.SleepyIn K θ η c W a b ↔ p.CommitteeSleepyOn K θ η c W a b := by
  classical
  unfold SleepyIn CommitteeSleepyOn
  refine forall_congr' fun t => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  dsimp only
  split_ifs
  · have hdis : Disjoint ((p.retain (p.lookAhead W t)).readyAt c t ∩ K t)
        ((p.retain (p.lookAhead W t)).faultyAt t ∩ K t) := by
      refine Finset.disjoint_left.mpr fun v hv hf => ?_
      have hr := (Finset.mem_inter.1 hv).1
      unfold readyAt at hr
      exact (Finset.mem_filter.1 hr).2.1 (Finset.mem_inter.1 hf).1
    rw [Finset.union_empty, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdis]
  · rfl

private theorem etaReadyAbove_iff {q : EnvPoint V} {t : Time} : q.EtaReadyAbove θ η c t ↔
    θ * (((q.readyAt c t ∪ (if η ≤ 0 then ∅ else q.awakeIn (max 0 (t - η)) t) ∪ q.faultyAt t) ∩
      Finset.univ).card : ℚ) < (q.readyAt c t ∩ Finset.univ).card := by
  unfold EtaReadyAbove
  simp only [Finset.inter_univ]
  split_ifs
  · rw [readyAbove_iff_union, Finset.union_empty]
  · rfl

theorem EtaSleepyOn.sleepyIn (h : p.EtaSleepyOn θ η c W a b) :
    p.SleepyIn (fun _ => Finset.univ) θ η c W a b :=
  fun t ha hb _ => etaReadyAbove_iff.1 (h t ha hb)

theorem sleepyIn_univ_iff_eta [Nonempty V] :
    p.SleepyIn (fun _ => Finset.univ) θ η c W a b ↔ p.EtaSleepyOn θ η c W a b :=
  ⟨fun h t ha hb => etaReadyAbove_iff.2 (h t ha hb Finset.univ_nonempty), EtaSleepyOn.sleepyIn⟩

theorem sleepyOn_iff_eta : p.SleepyOn θ c W a b ↔ p.EtaSleepyOn θ 0 c W a b :=
  forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    etaReadyAbove_zero_iff.symm

theorem SleepyOn.sleepyIn (h : p.SleepyOn θ c W a b) :
    p.SleepyIn (fun _ => Finset.univ) θ 0 c W a b :=
  (sleepyOn_iff_eta.1 h).sleepyIn

theorem sleepyIn_univ_iff [Nonempty V] :
    p.SleepyIn (fun _ => Finset.univ) θ 0 c W a b ↔ p.SleepyOn θ c W a b :=
  sleepyIn_univ_iff_eta.trans sleepyOn_iff_eta.symm

end Consensus.EnvPoint

end
