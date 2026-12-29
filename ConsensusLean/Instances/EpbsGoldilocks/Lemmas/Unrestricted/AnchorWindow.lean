module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CoefficientAdapters

public section

/-! # The final window of ePBS

`AnchorWindow` is what the healthy proofs show about a window of anchors, for any quorum rule.
`anchor_slot` finds the slot of the first anchor after a query. -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- A block of a refined path is an ancestor of its tip. -/
private theorem path_anc (r : (epbsSystem ep V).Run) (v : V) (i : Nat) {x} :
    let L := Reads.atCut r v i
    ∀ k, ∀ X ∈ L.node.fg.tree, ∀ s,
      x ∈ refinedPath.collect (L.node.ac.blocks.map Prod.fst) k ⟨X.root, s⟩ →
        ∃ C ∈ L.node.fg.tree, eraseBlock C = x.1 ∧ L.node.fg.Anc C X := by
  intro L k
  obtain ⟨-, back, -, -⟩ := blockCorrespondence_iff.mp (blockCorrespondence_atCut r v i)
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut (ep := ep) r v i)
  have inj := (Store.accepted_tree _ _ _ _ hr).2.1.1
  have named : ∀ {test : Beacon (Fintype.card V) → Bool} {D},
      (L.node.ac.blocks.map Prod.fst).find? test = some D →
      test D = true ∧ ∃ Y ∈ L.node.fg.tree, eraseBlock Y = D := by
    intro test D hD
    obtain ⟨⟨D', t⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hD)
    exact ⟨List.find?_some hD, back _ t hm⟩
  induction k with
  | zero => intro X _ s h; simp [refinedPath.collect] at h
  | succ k ih =>
    intro X hX s h
    simp only [refinedPath.collect] at h
    cases hD : (L.node.ac.blocks.map Prod.fst).find? (fun B => B.root == X.root) with
    | none => rw [hD] at h; simp at h
    | some D =>
      obtain ⟨ht, Y, hY, rfl⟩ := named hD
      obtain rfl : Y = X := inj hY hX (beq_iff_eq.mp ht)
      rw [hD] at h
      rcases List.mem_append.mp h with h | h
      · cases hp : (eraseBlock Y).parent.bind (fun p => (L.node.ac.blocks.map Prod.fst).find?
            (fun C => C.root == p && C.slot < (eraseBlock Y).slot)) with
        | none => simp only [hp] at h; simp at h
        | some E =>
          simp only [hp] at h
          obtain ⟨p, hpar, hE⟩ := Option.bind_eq_some_iff.mp hp
          obtain ⟨ht', Z, hZ, rfl⟩ := named hE
          have hz : Z.root = p := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ht').1
          obtain ⟨C, hC, he, ha⟩ := ih Z hZ _ h
          exact ⟨C, hC, he, ha.tail ⟨hZ, hY, hz ▸ hpar⟩⟩
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨Y, hY, rfl, .refl⟩

/-- A block on a reader's finalized chain is held by the reader, below its finalized block. -/
theorem onChain_held {r : (epbsSystem ep V).Run} {y : V} {T : Time}
    {B : Beacon (Fintype.card V)} {status : Status}
    (h : OnChain ep r .finalized y T (eraseBlock B) status) :
    let st := (Reads.atCut r y (((epbsSystem ep V).trace r).endCut T)).node.fg
    ∃ C ∈ st.tree, eraseBlock C = eraseBlock B ∧ st.Anc C st.F := by
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut (ep := ep) r y
    (((epbsSystem ep V).trace r).endCut T))
  exact path_anc r y _ _ _ (Store.cache_invariants _ _ _ _ hr).1 _ h

end Consensus.EpbsGoldilocks
end
