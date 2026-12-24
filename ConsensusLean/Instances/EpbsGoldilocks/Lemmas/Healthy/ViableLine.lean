module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViableHead
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.FinalizedComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FinalizedCases

/-! # A held block on the honest line is a viable head

After a line reset, a block `b` held at a read cut above the reset height, with every honest
attestation since the reset naming a block on `b`'s line and nothing held beyond the next slot,
is a viable head of every sub-store of the read store that holds it above its finalized block:
the store-level core of the optimistic read's domain premise, for PENDING and FULL candidates. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`b` is a viable head of every sub-store of an honest read store holding it above its
finalized block**, in the store's frame and in its erased frame. At a cut `k` of `v`, with every
honest attestation released before `k` above the reset height naming a block on `b`'s line, `b`
held at `k` at state height above the reset height, and no block held at `k` more than one slot
above `b`; `st` is any reachable store of blocks held at `k` (such as the store at `k` itself)
holding a block of `b`'s root above its finalized block
(`ProtocolBlocks.mem_viableHeads_of_line_top`). -/
theorem viableHead_of_line (hv : (epbsSystem ep V).Valid r) {g a : Time} {u : Nat}
    {z : Time}
    (hD : DrainedFrom r g rh a u z) {b : Beacon (Fintype.card V)} {v : V} {k : Nat}
    (hvk : HonestCut r v k) (hTL : HonestTargetsOnLineBefore r (resetCut r g) rh b k)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hh : rh + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hslot : ∀ Y ∈ (Reads.atCut r v k).node.fg.tree, Y.slot ≤ b.slot + 1)
    (L : Family.Local ep (Model.pubOf r.1))
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hx : ∃ X ∈ st.tree, X.root = b.root ∧ st.Anc st.F X) :
    b ∈ st.tree ∧ st.Anc st.F b ∧ b ∈ st.toFrame.viableHeads ∧
      eraseBlock b ∈ (eraseFrame st.toFrame).viableHeads := by
  classical
  set K := (Reads.atCut r v k).node.fg with hK
  have hrK := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)).1
  have hcohK := (Goldilocks.Store.accepted_tree _ _ _ _ hrK).2.1
  obtain ⟨X, hX, hXr, hFX⟩ := hx
  obtain rfl : X = b := hcohK.1 (hT hX) hbk hXr
  -- `b` is a viable head of `st`
  have hσ : st.σ X.root = K.σ X.root :=
    ProtocolBlocks.σ_eq_of_mem hst hrK hcohK.1 hT (fun _ h => h) hX hbk
  have hVH : X ∈ st.toFrame.viableHeads := by
    refine ProtocolBlocks.mem_viableHeads_of_line_top hst
      ((hD.bound.certRows_atCut hv hvk).of_subset hst hrK hT) rh (B := X)
      (fun Y hY a ha hGa hH E hE hEr => ?_) hX hFX (by rw [hσ]; exact hh)
      (fun Y hY => hslot Y (hT hY))
    obtain ⟨j, hj, t, o, hs, ho, hom, hw⟩ := hGa hH
    rcases honestTargetsOnLineBefore_iff.mp hTL j hj _ t o hs ho hw a hom hH v k hvk.1 E (hT hE) hEr
        X hbk rfl with h | h
    · exact Or.inl (ProtocolBlocks.anc_of_anc_universe hst hcohK hT h hX)
    · exact Or.inr (ProtocolBlocks.anc_of_anc_universe hst hcohK hT h hE)
  exact ⟨hX, hFX, hVH, ⟨X, hVH, rfl⟩⟩

/-- **⟨b, st₀⟩ is in the domain of every sub-store of an honest read store**, in the store's frame
and in its erased frame, under the premises of `viableHead_of_line`: for any AC state `A'`, with
`b`'s payload ready in it when `st₀` is FULL. -/
theorem status_domain_of_line (hv : (epbsSystem ep V).Valid r) {g a : Time} {u : Nat}
    {z : Time}
    (hD : DrainedFrom r g rh a u z) {b : Beacon (Fintype.card V)} {v : V} {k : Nat}
    (hvk : HonestCut r v k) (hTL : HonestTargetsOnLineBefore r (resetCut r g) rh b k)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hh : rh + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hslot : ∀ Y ∈ (Reads.atCut r v k).node.fg.tree, Y.slot ≤ b.slot + 1)
    (L : Family.Local ep (Model.pubOf r.1))
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hx : ∃ X ∈ st.tree, X.root = b.root ∧ st.Anc st.F X) (A' : State (Fintype.card V))
    {st₀ : Status} (hR : st₀ = .full → ReadyPayload b A'.holds A'.sampled id) :
    AC.domain (Family.params L) A' st.toFrame st.toFrame.tree ⟨b.root, st₀⟩ ∧
      AC.domain (Family.params L) A' (eraseFrame st.toFrame) (eraseFrame st.toFrame).tree
        ⟨b.root, st₀⟩ := by
  obtain ⟨hX, hFX, hXh, hXv⟩ := viableHead_of_line hv hD hvk hTL hbk hh hslot L st hst hT hx
  have hF : st.toFrame.Anc st.toFrame.F b := Goldilocks.Anc.restrict .refl hFX
  have hbt : b ∈ st.toFrame.tree := ⟨hX, hFX⟩
  have hXt : eraseBlock b ∈ (eraseFrame st.toFrame).tree := ⟨b, hbt, rfl⟩
  exact ⟨⟨b, ⟨hbt, hF, b, hbt, hXh, .refl⟩, rfl, Or.inr ⟨hR, Or.inl hXh⟩⟩,
    ⟨eraseBlock b, ⟨hXt, anc_erase hF, eraseBlock b, hXt, hXv, .refl⟩, rfl,
      Or.inr ⟨hR, Or.inl hXv⟩⟩⟩

end Consensus.EpbsGoldilocks

end
