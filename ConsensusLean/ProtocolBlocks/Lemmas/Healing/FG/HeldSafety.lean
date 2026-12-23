module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client

/-! Crossing sets with a fault bound: G1.1 and G1.2 at two reachable stores from a premise
that held attestations with a signer in `V` are not slashable, and that premise over an FG trace
(`held_atts_safe`). The Goldilocks proofs use these declarations directly. -/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

section

open Consensus.Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

end

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
  {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- An attestation on a block held by an honest store, with an honest signer, was signed before
the cut. -/
private theorem held_att_signed {law : OnBlockLaw P ACP}
    (hr : FGLocalRunWith law acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H)
    {i : Nat} {a : FG.Att P.n} (ha : ∃ Y ∈ (tr.store y i).tree, a ∈ Y.fgPayload)
    (hav : a.val ∈ H) : ∃ k < i, tr.SignAt a.val k a := by
  obtain ⟨X, hX, haX⟩ := ha
  rcases Store.tree_accepted hr hy hX with rfl | ⟨k, hk, hacc⟩
  · cases haX
  · obtain ⟨k', hk', hs⟩ := hr.unforgeable y hy k a ⟨_, hacc, haX⟩ hav
    exact ⟨k', by omega, hs⟩

/-- Held-attestation safety uses the actual signing history, independently of the block law.
The serialized inputs must be certified by the concrete execution, not stock reachability. -/
theorem held_atts_safeWith {law : OnBlockLaw P ACP}
    (hr : FGLocalRunWith law acp₀ H U tr)
    (signed : ∀ v ∈ H, ∀ cut, ∃ inputs, FG.EntryInputs P.fg inputs ∧
      ∀ k < cut, ∀ a, tr.SignAt v k a → a ∈ (FG.Record.run v FG.Record.empty inputs).2)
    {y z : Fin P.n} (hy : y ∈ H) (hz : z ∈ H)
    (i j : Nat) (a b : FG.Att P.n) (ha : ∃ Y ∈ (tr.store y i).tree, a ∈ Y.fgPayload)
    (hb : ∃ Y ∈ (tr.store z j).tree, b ∈ Y.fgPayload) (hav : a.val ∈ H) :
    ¬ FG.slashable a b := fun hab => by
  obtain ⟨inputs, hin, hrun⟩ := signed a.val hav (i + j)
  obtain ⟨k, hk, hka⟩ := held_att_signed hr hy ha hav
  obtain ⟨l, hl, hlb⟩ := held_att_signed hr hz hb (hab.1 ▸ hav)
  rw [← hab.1] at hlb
  exact FG.client_safety P.fg a.val inputs hin a (hrun k (by omega) a hka) b
    (hrun l (by omega) b hlb) hab

/-- **Honest held attestations are not slashable.** The stock execution supplies its serialized
client history; the structural provenance argument is shared with other block laws. -/
theorem held_atts_safe (hr : FGLocalRun acp₀ H U tr) {y z : Fin P.n} (hy : y ∈ H) (hz : z ∈ H)
    (i j : Nat) (a b : FG.Att P.n) (ha : ∃ Y ∈ (tr.store y i).tree, a ∈ Y.fgPayload)
    (hb : ∃ Y ∈ (tr.store z j).tree, b ∈ Y.fgPayload) (hav : a.val ∈ H) :
    ¬ FG.slashable a b :=
  held_atts_safeWith hr (fun _ hv cut => Store.signed_run hr hv cut) hy hz i j a b ha hb hav

end

end

end Consensus.ProtocolBlocks

end
