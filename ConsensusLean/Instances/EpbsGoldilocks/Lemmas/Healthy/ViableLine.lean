module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViableHead
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudget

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
theorem viableHead_of_line [ep.Stock] (hv : (epbsSystem ep V).Valid r) {g a : Time} {u : Nat}
    {z : Time}
    (hD : DrainedFrom r g rh a u z) {b : Beacon (Fintype.card V)} {v : V} {k : Nat}
    (hk : k ≤ r.2.events.length) (hTL : HonestTargetsOnLineBefore r (resetCut r g) rh b k)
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
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  set K := (Reads.atCut r v k).node.fg with hK
  have hrK := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)).1
  have hrootK : ∀ {X Y : Beacon (Fintype.card V)}, X ∈ K.tree → Y ∈ K.tree → X.root = Y.root →
      X = Y := by
    intro X Y hX hY he
    have hX' : K.blocks X.root = some X := hX
    have hY' : K.blocks Y.root = some Y := hY
    rw [he, hY'] at hX'
    exact (Option.some.inj hX').symm
  obtain ⟨X, hX, hXr, hFX⟩ := hx
  obtain rfl : X = b := hrootK (hT hX) hbk hXr
  -- ancestry in `K` down to a block of `st` is ancestry in `st`
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hst
  have restrict : ∀ {E Y : Beacon (Fintype.card V)}, Goldilocks.Anc K.tree E Y → Y ∈ st.tree →
      st.Anc E Y := by
    intro E Y h
    induction h with
    | refl => exact fun _ => .refl
    | @tail Q Y' _ hQY ih =>
      intro hY
      rcases (hacc.2.2.2 Y' hY).cases_tail with hg | ⟨Z, -, hZ⟩
      · exact absurd hQY.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
      · obtain rfl : Z = Q := hrootK (hT hZ.1) hQY.1
          (Option.some.inj (hZ.2.2.symm.trans hQY.2.2))
        exact (ih hZ.1).tail hZ
  -- fewer than `q` validators are faulty at the horizon
  have hq : ({x | r.2.point.HonestAt (r.2.key x) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
      (Family.params L).toParams.fg.q :=
    (fgShareBudget_of_faultCount hD.few).meet.honestKeys
  -- `b` is a viable head of `st`
  have hσ : st.σ X.root = K.σ X.root :=
    ProtocolBlocks.σ_eq_of_mem hst hrK (U := K.tree) (fun _ hA _ hB he => hrootK hA hB he) hT
      (fun _ h => h) hX hbk
  have hVH : X ∈ st.toFrame.viableHeads := by
    refine ProtocolBlocks.mem_viableHeads_of_line_top hst
      (ProtocolBlocks.certRows_of_card hst hq) rh (B := X)
      (fun Y hY a ha haH hH E hE hEr => ?_) hX hFX (by rw [hσ]; exact hh)
      (fun Y hY => hslot Y (hT hY))
    obtain ⟨j, hj, t, o, hs, ho, hom⟩ := held_att_released hv hn (hT hY) ha haH
    rcases honestTargetsOnLineBefore_iff.mp hTL j hj _ t o hs ho
        (honestAt_max_of_horizon hv (resetCut_le_horizon hD) hs haH) a hom hH v k hk E (hT hE) hEr X
        hbk rfl with h | h
    · exact Or.inl (restrict h hX)
    · exact Or.inr (restrict h hE)
  exact ⟨hX, hFX, hVH, ⟨X, hVH, rfl⟩⟩

end Consensus.EpbsGoldilocks

end
