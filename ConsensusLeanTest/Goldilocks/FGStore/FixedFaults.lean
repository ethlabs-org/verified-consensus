module
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Growing

public section

/-! # A fixed set of faulty validators as a growing one

The good-window statements (G1.6–G1.8) and finalized safety (G1.4) are proved for a set of faulty
validators that grows. A run whose faulty set is fixed is such a run with a constant set, with no
further premise. The witness traces of this folder fix the set, and apply the statements through
these conversions. -/

namespace Consensus.Goldilocks

variable {P : Params} {ACP : Type} {H : Set (Fin P.n)} {tr : FGTrace P ACP}

/-- The trace contract of a fixed honest set is the growing one at the constant set. -/
theorem FGLocalRun.growing {acp₀ : ACP} {U : Set (NodeBlock P ACP)}
    (h : FGLocalRun acp₀ H U tr) : Growing.FGLocalRun acp₀ (fun _ => H) U tr where
  antitone _ _ _ := le_rfl
  coherent := h.coherent
  init := h.init
  exec := h.exec
  tree_subset y i _ _ _ hy := h.tree_subset y hy i
  time_nonneg := h.time_nonneg
  time_mono := h.time_mono
  attest_public y i src signed hy := h.attest_public y hy i src signed
  own_first y i B hy := h.own_first y hy i B
  attest_order y j src signed hy := h.attest_order y hy j src signed
  own_payload y i B hy := h.own_payload y hy i B
  unforgeable y i a hy := h.unforgeable y hy i a

/-- A good window of a fixed honest set is one of the constant set. -/
theorem Store.GoodWindow.growing {cF a kF i : Nat} {T Bs Pr : NodeBlock P ACP} {p : Fin P.n}
    {R : Finset (FG.Att P.n)} (h : Store.GoodWindow P ACP H tr cF T a kF p i Bs Pr R) :
    Store.Growing.GoodWindow P ACP (fun _ => H) tr cF T a kF p i Bs Pr R :=
  ⟨h.proposal, h.entry, h.extends_entry, h.window, h.quorum, h.fgAtts, h.emitted, h.pooled,
    h.params⟩

end Consensus.Goldilocks

end
