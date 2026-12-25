module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A carried resolved status at a different root from the held protected tip has a binding
child in the same store, on the line to that tip. This does not cover a terminal status. -/
theorem outage_status_binding_child_of_runExtends (clean : CleanRun r) {v : V} {i : Nat}
    (hi : HonestCut r v i) {P B : Beacon (Fintype.card V)} {status : Status} {p : Node}
    (hst : status ≠ .pending) :
    let st := (Reads.atCut r v i).node.fg
    P ∈ st.tree → P.root = p.root → B ∈ st.tree → p.root ≠ B.root →
    RunExtends r ⟨B.root, status⟩ p → ∃ C ∈ st.tree, ChildBinds B C status ∧ st.Anc C P := by
  intro st hP hp hB hne hpath
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have sub : st.tree ⊆ HonestBlocks r := fun _ => honestBlocks_of_cut clean.1 hi
  have hcoh := honestBlocks_coherent clean
  obtain ⟨G, hG, hpath⟩ := runExtends_iff.mp hpath
  obtain ⟨s, C, hC, hb, hs, hCp⟩ := extends_child (Φ := ⟨HonestBlocks r, G, ∅⟩)
    hcoh.1 (sub hB) hpath hne
  have hAnc : st.Anc C P := ProtocolBlocks.anc_of_anc_universe hr hcoh sub
    (honest_anc_of_runExtends clean.1 clean.2 (runExtends_iff.mpr ⟨G, hG, hCp⟩) hC rfl (sub hP) hp)
    hP
  exact ⟨C, anc_mem_left hAnc hP, hs.resolve_left hst ▸ hb, hAnc⟩

end Consensus.EpbsGoldilocks

end
