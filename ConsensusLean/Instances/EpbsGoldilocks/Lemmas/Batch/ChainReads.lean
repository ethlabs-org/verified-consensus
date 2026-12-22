module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Beacon
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # The regular reads on the lock chain and the viable line

The six- and ten-delay assemblies of `Batch.Beacon` restated on the per-node lock chain
(`AC.LockChain`): the live-lock premise becomes the comparability of the anchor alone. The read's
domain premise becomes the FG viability of the candidate's beacon line in the read frame and the
local samples behind its FULL ancestors (`AC.domain_of_line`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Conjunct 1 read on the lock chain.** -/
theorem onChain_of_regular_chain {r : (epbsSystem ep V).Run} {v : V} {T : Time}
    {B : Beacon (Fintype.card V)} {s : Nat}
    (A : State (Fintype.card V)) (Φ : Frame (Fintype.card V))
    (seats H : Finset (Fin (Fintype.card V)))
    (h : let L := localAt ep r v T
      let Ψ := Goldilocks.Node.frame L.node
      let sp := Family.params L
      let b : Node := ⟨B.root, .pending⟩
      -- the tick's frame, well formed
      Φ.tree.Finite ∧ Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) Φ.tree ∧
      (∀ y : Node, (∃ C ∈ Φ.tree, C.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y) ∧
      Confirmation.Candidate Φ s b ∧ b.root ≠ sp.genesisRoot ∧
      -- B1: the early view of the batch
      H ⊆ seats ∧ seats.card = sp.committeeSize ∧ 3 * (seats \ H).card < seats.card ∧
      (A.headView Φ s ⊤).participants ⊆ seats ∧
      (∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
        a ∈ (A.headView Φ s (AC.ETime.of (sp.ts s + 2 * sp.Δ))).support ∧ a.target = b ∧
        ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a) ∧
      -- B2: the lock chain, and the anchor before the tick on the candidate's line
      AC.LockChain (sp := sp) Φ A ∧
      (Extends Φ b (AC.anchor sp A Φ T) ∨ Extends Φ (AC.anchor sp A Φ T) b) ∧
      -- the read frame: the candidate's line is viable, its FULL ancestors sampled
      Ψ.F ∈ Ψ.tree ∧ B ∈ Ψ.tree ∧ Extends Ψ ⟨Ψ.F.root, .pending⟩ b ∧
      (∀ C ∈ Ψ.tree, Ψ.Anc Ψ.F C → Ψ.Anc C B → C ∈ Ψ.viableTree Ψ.tree) ∧
      (∀ C ∈ Ψ.tree, Extends Ψ ⟨C.root, .full⟩ b →
        ReadyPayload C L.node.ac.holds L.node.ac.sampled id) ∧
      (∀ C ∈ Φ.tree, ∀ D ∈ Ψ.tree, C.root = D.root → C = D) ∧
      (∀ C ∈ Ψ.tree, ∀ D ∈ Φ.tree, D.parent = some C.root → D ∈ Ψ.tree) ∧
      -- the read state is the tick's result, one slot later
      L.time = T ∧ sp.slot T = s + 1 ∧
      L.node.ac.locks = (AC.regular sp A Φ T s).locks ∧
      L.node.ac.latestConfirmed = (AC.regular sp A Φ T s).latestConfirmed) :
    ∃ status, OnChain ep r .confirmed v T B status := by
  obtain ⟨hTree, hRoot, hAnchΦ, hCand, hgen, hHs, hseats, hFault, hPart, hVotes, hChain, hAnc,
    hF, hB, hFbΨ, hLine, hFull, hSame, hClosed, hTime, hSlot, hLocks, hRec⟩ := h
  obtain ⟨hTreeΨ, hRootΨ⟩ := readFrame_wf r v T
  have hFb := hAnchΦ _ (by obtain ⟨C, hC, -, hr, -⟩ := hCand; exact ⟨C, hC, hr⟩)
  have hLive := fun (l : Lock) (hl : l ∈ AC.live (Family.params (localAt ep r v T)) A Φ T) =>
    AC.comparable_live_of_anchor hTree hRoot
    (AC.live_comparable_of_chain hRoot hChain) hAnc hl
  have hDom := AC.domain_of_line hTreeΨ hRootΨ hF hB hLine hFull hFbΨ .refl
  exact onChain_of_regular A Φ seats H ⟨hTree, hRoot, hCand, hFb, hgen, hHs, hseats, hFault,
    hPart, hVotes, hLive, hF, hB, hFbΨ, hDom, hSame, hClosed, hTime, hSlot, hLocks, hRec⟩

end Consensus.EpbsGoldilocks

end
