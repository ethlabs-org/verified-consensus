module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements

public section

/-! # Honest reports behind signed attestations -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp}

/-- An honest signed attestation comes from an actual earlier report, with its full
entry/source witnesses. The report and signing have the same time and FG store. -/
theorem signAt_report_entry {ini} (hrun : GoldilocksRun proposer dg H tr ini) {v : Fin sp.n}
    (hv : v ∈ H) {k : Nat} {a : FG.Att sp.n} (hs : tr.SignAt v k a) :
    ∃ j, k = j + 1 ∧ tr.time j = tr.time k ∧
      ∃ ℓ C E, AC.ToFGAt tr.projAC v j ℓ C ∧
        C ∈ (tr.state v j).fg.tree ∧ E ∈ (tr.state v j).fg.tree ∧
        E.root = a.T ∧ (tr.state v j).fg.Anc E C ∧
        ((tr.state v j).fg.σ C.root).Th = E.root ∧
        ((tr.state v j).fg.σ E.root).Th = E.root ∧
        ((tr.state v j).fg.σ E.root).h = ((tr.state v j).fg.σ C.root).h ∧
        ((tr.state v j).fg.σ C.root).h = a.h := by
  obtain ⟨C, hc⟩ := hs
  obtain ⟨j, rfl, ℓ, hj, hcall, ht, hret, hfg⟩ := Compose.attest_source hrun.toLocalRun hv hc
  have hpc : tr.projAC.CallAt v j ℓ := Compose.projAC_callAt.2 hj
  have hC : C ∈ ℓ.frame.tree := AC.toFG_mem_frame hret
  have hCt : C ∈ (tr.state v j).fg.tree := by
    rw [(hrun.cutLaw v hv j _ hj).1] at hC
    exact hC.1
  have hsigned := (hrun.cutLaw v hv (j + 1) _ hc).1
  rw [hfg] at hsigned
  obtain ⟨E, hE, hEr, hEC, hTh, hET, hEh, hCa⟩ :=
    ProtocolBlocks.entry_of_createAtt (Compose.fg_reachable hrun.toLocalRun hv j) hCt hsigned
  refine ⟨j, rfl, ht, ℓ, C, E, ⟨hpc, hcall, ?_⟩, hCt, hE, hEr, hEC, hTh, hET, hEh, hCa⟩
  rw [Compose.projAC_state hrun.toLocalRun hv j]
  exact hret

end Consensus.Goldilocks.Healing

end
