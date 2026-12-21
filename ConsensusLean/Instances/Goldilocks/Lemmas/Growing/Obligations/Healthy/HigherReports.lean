module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ViableSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HeldRoots
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Ancestry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHigherReport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.OldSources
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Strictly higher reports above a held target, under growing faults

A signed entry strictly above a target extending a high seed yields a higher report. The report
itself places the signer after the snapshot, even if it is no longer honest at the read. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}

namespace ResetPremisesUpTo
variable {hold : Time}

/-- A signer honest at signing reported a descendant of the seed, hence after `c_z`. -/
private theorem higher_report_of_signed_entry_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {z v : Fin sp.n} {i d q m : Nat} (hib : tr.time i ≤ b)
    {P E S : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g v q m S) (hSP : Anc (tr.HonestBlocksAt H) S P)
    (hE : E ∈ tr.HonestBlocksAt H) {att : FG.Att sp.n} (hz : z ∈ H (tr.time d))
    (hs : tr.SignAt z d att) (hdi : d < i) (hT : att.T = E.root)
    (hPE : Anc (tr.HonestBlocksAt H) P E) (hne : P ≠ E) :
    ∃ r ell C, z ∈ H (max (cutZ sp.toParams g) (tr.time r)) ∧ r < i ∧
      AC.ToFGAt tr.projAC z r ell C ∧ Anc (tr.HonestBlocksAt H) P C ∧
      ((tr.state z r).fg.σ P.root).h < ((tr.state z r).fg.σ C.root).h := by
  have facts := Compose.Growing.SleepyKernel.historical_facts hp.run hp.noColl hp.faulty
  obtain ⟨r, hrd, hrt, C, hrep, hC, hPC, hh⟩ := Generic.selected_report_above_signed_target
    facts.store (Generic.selected_source_calls_of_signing hp.run.toLocalRun facts.sources)
    hp.run.toLocalRun facts.coherent hz ((hp.run.time_mono hdi.le).trans hib) hs hE hT hPE hne
  have hzr : z ∈ H (tr.time r) := hrt ▸ hz
  have hcz := ProposalImpl.cutZ_lt_of_anc_at hp ho hzr hC (hSP.trans hPC)
  obtain ⟨ell, hto⟩ := (Generic.reportAt_iff_toFGAtWith hp.run hzr).mp hrep
  exact ⟨r, ell, C, by rwa [max_eq_right hcz.le], hrd.trans hdi, hto, hPC, hh⟩

/-- Either cache strictly above a high target gives an earlier, higher report. -/
theorem cache_descendant_report_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y v : Fin sp.n} {k q m : Nat} (hy : y ∈ H (tr.time k)) (hkb : tr.time k ≤ b)
    {X P S : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g v q m S) (hSP : Anc (tr.HonestBlocksAt H) S P)
    (hX : X ∈ ({(tr.state y k).fg.J, (tr.state y k).fg.F} : Set (goldilocksNode sp).Blk))
    (hPX : Anc (tr.HonestBlocksAt H) P X) (hne : P ≠ X) :
    ∃ z r ell C, z ∈ H (max (cutZ sp.toParams g) (tr.time r)) ∧ r < k ∧
      AC.ToFGAt tr.projAC z r ell C ∧ Anc (tr.HonestBlocksAt H) P C ∧
      ((tr.state z r).fg.σ P.root).h < ((tr.state z r).fg.σ C.root).h := by
  have facts := Compose.Growing.SleepyKernel.historical_facts hp.run hp.noColl hp.faulty
  have hk := hp.run.time_nonneg k
  have hle : ∀ i < k, tr.time i ≤ tr.time k := fun _ hi => hp.run.time_mono hi.le
  obtain ⟨hF, hJ, -⟩ := Store.cache_invariants _ _ _ _ (fg_reachable_at hp.run hk hle hy)
  have hm : X ∈ (tr.state y k).fg.tree := by
    rcases hX with rfl | rfl
    · exact hJ
    · exact hF
  have hXU : X ∈ tr.HonestBlocksAt H := ⟨y, k, _, hk, hle, hy, hm⟩
  rcases facts.cacheSigned y k _ hk hkb hle hy X hX with hg | ⟨_, _, att, _, hT, d, hdk, hs, hz⟩
  · have hP := mem_of_honest_anc_at hp.run hp.noColl hk hle hy hPX hm
    exact absurd (hPX.antisymm facts.coherent (ProposalImpl.genesis_root_anc_at hp.run hp.noColl
      hXU hg ⟨y, k, _, hk, hle, hy, hP⟩)) hne
  · exact ⟨att.val, hp.higher_report_of_signed_entry_at hkb ho hSP hXU hz hs hdk hT hPX hne⟩

/-- **Finality compatible with a high target is below it, or an earlier strictly higher report
extends the target**, at a cut `k ≤ b` of a node honest at it; the reporter is honest at its
report and at `c_z`. -/
theorem finality_below_or_higher_report_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k)) (hkb : tr.time k ≤ b)
    {v : Fin sp.n} {q m : Nat} {P S : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g v q m S) (hSP : Anc (tr.HonestBlocksAt H) S P)
    (hcompat : Compatible (tr.HonestBlocksAt H) (tr.state y k).fg.F P) :
    Anc (tr.HonestBlocksAt H) (tr.state y k).fg.F P ∨
      ∃ z r ell C, z ∈ H (max (cutZ sp.toParams g) (tr.time r)) ∧ r < k ∧
        AC.ToFGAt tr.projAC z r ell C ∧
        Anc (tr.HonestBlocksAt H) P C ∧
        ((tr.state z r).fg.σ P.root).h < ((tr.state z r).fg.σ C.root).h := by
  rcases hcompat with h | h
  · exact Or.inl h
  by_cases he : P = (tr.state y k).fg.F
  · exact Or.inl (he ▸ Relation.ReflTransGen.refl)
  exact Or.inr (hp.cache_descendant_report_at hy hkb ho hSP (Or.inr rfl) h he)

/-- **A held target strictly below `hmax − 1` yields an earlier strictly higher report**, at a
cut `i ≤ b` of a node honest at it, when the target is above a high seed and compatible with every
earlier high origin, and the seed is compatible with the earlier high origins; under the
high-source cover, the target is also compatible with healed members of labels at most
the cut's slot (`CompatibleWithOrigins`). -/
theorem held_target_high_pred_report_before_covered_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y v : Fin sp.n} {i q m : Nat} (hy : y ∈ H (tr.time i)) (hib : tr.time i ≤ b)
    {P S : AC.Blk sp.n (List (FG.Att sp.n))} (hPy : P ∈ (tr.state y i).fg.tree)
    (hseed : HighOrigin tr H g v q m S) (hSP : Anc (tr.HonestBlocksAt H) S P)
    (hseedcomp : ∀ x r l B, r < i → HighOrigin tr H g x r l B →
      Compatible (tr.HonestBlocksAt H) S B)
    (hcompare : CompatibleWithOrigins tr H g a b i (sp.slot (tr.time i)) P)
    (hfloor : ((tr.state y i).fg.σ P.root).h < (tr.state y i).fg.hmax - 1) :
    ∃ x r ell C, x ∈ H (max (cutZ sp.toParams g) (tr.time r)) ∧ r < i ∧
      AC.ToFGAt tr.projAC x r ell C ∧ Anc (tr.HonestBlocksAt H) P C ∧
      ((tr.state x r).fg.σ P.root).h < ((tr.state x r).fg.σ C.root).h := by
  have hrun := hp.run
  have hU := Compose.Growing.honest_blocks_coherent hrun hp.noColl
  have hd := hrun.time_nonneg i
  have hle : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => hrun.time_mono hk.le
  have hr := fg_reachable_at hrun hd hle hy
  have hSy := mem_of_honest_anc_at hrun hp.noColl hd hle hy hSP hPy
  have hSs := highOrigin_mem_at hrun hp.noColl hseed
  have hSh := Healing.h_le_of_store_anc hr
    (store_anc_of_honest_anc_at hrun hp.noColl hd hle hy hSP hPy)
  have hSf : ((tr.state v q).fg.σ S.root).h < (tr.state y i).fg.hmax - 1 := by
    rw [σ_eq_honest_at hrun hp.noColl (hrun.time_nonneg q) (fun _ hk => hrun.time_mono hk.le)
      (hrun.antitone (le_max_right _ _) hseed.1) hd hle hy hSs hSy]
    omega
  have finish {E B : AC.Blk sp.n (List (FG.Att sp.n))} {x : Fin sp.n} {d : Nat}
      {att : FG.Att sp.n} (hE : E ∈ (tr.state y i).fg.tree)
      (hEf : (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ E.root).h)
      (hEB : Anc (tr.HonestBlocksAt H) E B) (hPB : Compatible (tr.HonestBlocksAt H) P B)
      (hdi : d < i) (hx : x ∈ H (tr.time d))
      (hs : tr.SignAt x d att) (hT : att.T = E.root) := by
    have hPE : Anc (tr.HonestBlocksAt H) P E := by
      rcases Compose.Growing.compatible_of_anc_left hU hEB hPB.symm with h | h
      · have := Healing.h_le_of_store_anc hr
          (store_anc_of_honest_anc_at hrun hp.noColl hd hle hy h hPy)
        omega
      · exact h
    exact hp.higher_report_of_signed_entry_at hib hseed hSP ⟨y, i, _, hd, hle, hy, hE⟩ hx hs
      hdi hT hPE (by rintro rfl; omega)
  rcases hp.high_pred_signed_source_or_covered_before_at hseed hd hle hy hib
      (u := sp.slot (tr.time i) + 1)
      (fun W hW att ha z d hz hd' hdi r' l O hrd ho => by
        obtain ⟨-, -, ⟨CV, ell, D, -, hfl, -⟩, -⟩ := ho
        have hlabel := (AC.ts_le_iff_le_slot sp hd l).1
          ((ProposalImpl.ts_le_of_fastLock_at hrun hfl).trans
            (hrun.time_mono (hrd.trans hdi).le))
        omega) hseedcomp hSf with
    ⟨x, r, l, B, E, hri, ho, -, hE, hEB, -, hEf, d, att, -, hdi, hxd, hs, hT⟩ |
      ⟨E, hE, hcov, hEf, x, d, att, hdi, hxz, hs, hT⟩
  · exact ⟨x, finish hE hEf hEB ((compatibleWithOrigins_iff.1 hcompare).1 x r l B hri ho)
      hdi hxd hs hT⟩
  · -- The member above `E` is compatible with `P` under the cover.
    obtain ⟨hc, C, s, hC, hsl, hEC⟩ := coveredBefore_iff.1 hcov
    exact ⟨x, finish hE hEf hEC ((compatibleWithOrigins_iff.1 hcompare).2 hc C s hC hsl) hdi
      hxz hs hT⟩

end ResetPremisesUpTo

end Consensus.Goldilocks.Healing.Growing

end
