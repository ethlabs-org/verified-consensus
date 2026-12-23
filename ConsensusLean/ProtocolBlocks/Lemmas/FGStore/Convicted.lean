module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldChains
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition

public section

/-! # Few slashable validators give agreeing certificates

Two certificates of one height that name different blocks share at least a third of the validators,
and each of these has a slashable pair of finality votes on the two chains. So while fewer than a
third have such a pair in two stores, the certificates of the stores agree. Nothing is said about
how many validators are faulty. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- **Stock: the certificates of two stores agree while fewer than a third of the validators have a
slashable pair of finality votes in them.** -/
theorem certsAgreeWith_of_convicted [P.fg.StockRule] {st₁ st₂ : Store P ACP}
    (h₁ : st₁.Reachable acp₀) (h₂ : st₂.Reachable acp₀)
    (hcv : ∀ W : Finset (Fin P.n), (∀ v ∈ W,
      ∃ a, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) ∧ ∃ e, (∃ Y ∈ st₂.tree, e ∈ Y.fgPayload) ∧
        a.val = v ∧ FG.slashable a e) → 3 * W.card < P.n) : st₁.CertsAgreeWith st₂ := by
  have key : ∀ {X W c B d D} {S T : Finset (Fin P.n)}, X ∈ st₁.tree → W ∈ st₂.tree →
      c ++ [B] <+: (st₁.σ X.root).chain → d ++ [D] <+: (st₂.σ W.root).chain →
      P.fg.quorum.On c S → P.fg.quorum.On d T →
      ¬ ∀ v ∈ S ∩ T, ∃ a ∈ P.fg.chainAtts (c ++ [B]), ∃ e ∈ P.fg.chainAtts (d ++ [D]),
        a.val = v ∧ FG.slashable a e := by
    intro X W c B d D S T hX hW hc hd hS hT hs
    have h3 : 3 * (S ∩ T).card < P.n := by
      refine hcv _ fun v hv => ?_
      obtain ⟨a, ha, e, he, hav, hsl⟩ := hs v hv
      obtain ⟨Y, hY, -, haY⟩ := held_chainAtts h₁ hX ((hc.sublist.flatMap _).subset ha)
      obtain ⟨Z, hZ, -, heZ⟩ := held_chainAtts h₂ hW ((hd.sublist.flatMap _).subset he)
      exact ⟨a, ⟨Y, hY, haY⟩, e, ⟨Z, hZ, heZ⟩, hav, hsl⟩
    have h2 : 2 * P.fg.q - P.n ≤ (S ∩ T).card :=
      (FG.quorum_intersection P.fg S T (P.fg.on_iff.1 hS) (P.fg.on_iff.1 hT)).1
    have hq : P.fg.q = (2 * P.n + 2) / 3 := rfl
    have hn := P.hn
    omega
  constructor
  · intro X W c B d D j x x' S T hX hW hc hd hS hT
    by_contra hne
    have hT' : P.fg.quorum.On d T := by
      rcases hT with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> exact h
    exact key hX hW hc hd hS.choose_spec.choose_spec.2.2.1 hT' (hS.slashable_of_leavesBy hT hne)
  · intro X W c B d D j x x' S T hX hW hc hd hS hT
    by_contra hne
    exact key hX hW hc hd hS.choose_spec.choose_spec.2.2.1 hT.choose_spec.choose_spec.2.2.1
      (hS.slashable_of_justifiesBy hT hne)

end Consensus.ProtocolBlocks

end
