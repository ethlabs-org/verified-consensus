module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry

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
  have hHon {X : Beacon (Fintype.card V)} (hX : X ∈ st.tree) : X ∈ HonestBlocks r :=
    honestBlocks_of_cut clean.1 hi hX
  have hcoh := heldBlocks_coherent clean.1 clean.2
  have hRoot := hcoh.1.mono honestBlocks_subset_held
  obtain ⟨G, -, hpath⟩ := runExtends_iff.mp hpath
  obtain ⟨s, C, hC, hb, hs, hCp⟩ := extends_child (Φ := ⟨HonestBlocks r, G, ∅⟩)
    hRoot (hHon hB) hpath hne
  obtain ⟨P', hP', hP'r, hCP⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩)
    hRoot hC hCp
  have hEq : P' = P := hRoot hP' (hHon hP) (hP'r.trans hp.symm)
  have hAnc : st.Anc C P := storeAnc_of_held_anc hcoh hr
    (fun _ hX => honestBlocks_subset_held (hHon hX)) (hEq ▸ hCP.mono honestBlocks_subset_held) hP
  have hCst : C ∈ st.tree := by
    by_cases h : C = P
    · exact h ▸ hP
    · exact (hAnc.mem h).1
  exact ⟨C, hCst, hs.resolve_left hst ▸ hb, hAnc⟩

end Consensus.EpbsGoldilocks

end
