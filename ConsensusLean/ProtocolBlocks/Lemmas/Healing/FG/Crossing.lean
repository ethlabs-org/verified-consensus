module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldSafety

/-! G1.2 over an FG trace (`finalized_anc_of_lt_fg`), from held-attestation safety. The
Goldilocks proofs use this declaration directly. -/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
  {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- Stock: the certificates of two honest stores of a run agree when fewer than `2q − n` validators
are faulty. -/
theorem certsAgreeWith_of_run [P.fg.StockRule] (hr : FGLocalRun acp₀ H U tr)
    (hH : Hᶜ.ncard < 2 * P.fg.q - P.n) {y z : Fin P.n} (hy : y ∈ H) (hz : z ∈ H) (k m : Nat) :
    (tr.store y k).CertsAgreeWith (tr.store z m) :=
  certsAgreeWith_of_safe (Goldilocks.Store.store_reachable hr hy k)
    (Goldilocks.Store.store_reachable hr hz m) hH (held_atts_safe hr hy hz k m)

/-- **G1.2 over an FG trace** (claims G1.2, G1.4). When the certificates of two honest stores
agree, a block `F` finalized by the state of a held `X` of one is an ancestor of every held `W` of
the other whose state height exceeds the finalized height. -/
theorem finalized_anc_of_lt_fg (hr : FGLocalRun acp₀ H U tr)
    {y z : Fin P.n} (hy : y ∈ H) (hz : z ∈ H) {k m : Nat}
    (hA : (tr.store y k).CertsAgreeWith (tr.store z m)) {X F W : NodeBlock P ACP}
    (hX : X ∈ (tr.store y k).tree) (hF : F ∈ (tr.store y k).tree)
    (hFr : F.root = ((tr.store y k).σ X.root).F) (hW : W ∈ (tr.store z m).tree)
    (hlt : ((tr.store y k).σ X.root).hF < ((tr.store z m).σ W.root).h) :
    Goldilocks.Anc U F W :=
  (finalized_anc_of_safe (Goldilocks.Store.store_reachable hr hy k)
    (Goldilocks.Store.store_reachable hr hz m) hr.coherent (hr.tree_subset y hy k)
    (hr.tree_subset z hz m) hA hX hF hFr hW hlt).mono
    (hr.tree_subset z hz m)

end

end Consensus.ProtocolBlocks

/-- **G1.4.** -/
theorem Consensus.Goldilocks.Store.finalized_safety (P : Consensus.Goldilocks.Params) (ACP : Type)
    [P.fg.StockRule] : Consensus.Goldilocks.Store.FinalizedSafety P ACP := by
  intro acp₀ H U tr hr hH y hy z hz i j
  have hR := Consensus.Goldilocks.Store.store_reachable hr hy i
  obtain ⟨hF, -, -, -, -, -, B, hB, hBF⟩ :=
    Consensus.Goldilocks.Store.cache_invariants _ _ _ _ hR
  exact Consensus.ProtocolBlocks.finalized_compatible hR
    (Consensus.Goldilocks.Store.store_reachable hr hz j) hr.coherent (hr.tree_subset y hy i)
    (hr.tree_subset z hz j) (Consensus.ProtocolBlocks.certsAgreeWith_of_run hr hH hy hz i j)
    (Consensus.ProtocolBlocks.certsAgreeWith_of_run hr hH hz hy j i) hB hF hBF.symm

end
