module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReadFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFullRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.FinalitySlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The unlocking views of the batch after a FULL candidate

`unlock_of_view` (Batch/ReaderOld) for `⟨b, FULL⟩` (`unlock_of_view_full`), the input `hUnl` of
`readerLocks_at_tick_node` with `P = ⟨b, FULL⟩`: an honest voter tally of slot `σ = b.slot + 1`
holds in its views a half-committee of supported votes whose targets extend `⟨b, FULL⟩` in its
frame (`voterView_majority_above`, `promptBallot_runExtends`, `runExtends_to_frame`), and
the frame's store holds `b` above its finalized block: some vote's target block is above `b`, and
the finalized block is two slots below a block of a store of slot at most `b.slot + 2`
(`store_F_slot`), so not above `b`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The unlocking views of the slot after a FULL candidate.** -/
theorem unlock_of_view_full (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedFrom r g rh aR u z)
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r)
    {requireArrival : Bool}
    (hPH : PromptHeads ep r (b.slot + 1) ⟨b.root, .full⟩ requireArrival)
    (hH : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : g ≤ 4 * r.1.ΔAC * b.slot)
    (hbz : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 3 * r.1.ΔAC ≤ z)
    {v : V} {j' : Nat} (hj' : j' < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j' + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j') (hk : q.kind = .voter)
    (hqs : q.slot = b.slot + 1)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j' + 1)).node.fg.F b)
    {k : Nat} (hkl : k ≤ r.2.events.length) (hvk : r.2.point.HonestAt v (r.2.cutTime k))
    {st : Goldilocks.Store (Family.params (Reads.atCut r v k)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v k))).genesisPayload)
    (hB : BoundTree st.tree) (hf : q.frame = eraseFrame st.toFrame)
    (hsub : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hslot : ∀ B ∈ (Reads.atCut r v k).node.fg.tree, B.slot ≤ b.slot + 2) :
    b ∈ st.tree ∧ st.Anc st.F b ∧ ∃ H : Finset (Fin (Fintype.card V)),
      (Family.params (Reads.atCut r v k)).committeeSize ≤ 2 * H.card ∧
      ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
        Extends q.frame ⟨b.root, .full⟩ c.target := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsubH : st.tree ⊆ HonestBlocks r := hsub.trans (store_subset_honestBlocks hv hkl hvk)
  have hBase : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.slot = b.slot + 1 → RunExtends r ⟨b.root, .full⟩ c.target := fun c jc hc hch hcs =>
    promptBallot_runExtends hv hPH hH hc hcs hch
  obtain ⟨H, -, -, hcC, hHv⟩ := voterView_majority_above hv hnc hD hbH (Nat.le_add_left 1 _)
    (by simpa using hg) hbz hBase hj' hvh hq hk hqs hFb
  -- `b` is held in `st` below a vote's target block, above the finalized block
  obtain ⟨k₀, hk₀⟩ : H.Nonempty := Finset.card_pos.mp (by
    have := lt_min (Fintype.card_pos_iff.mpr ⟨v⟩) ep.headSeats_pos
    omega)
  obtain ⟨c, -, -, -, -, ⟨X, hX, hXr⟩, jc, hcE, hch, hcs⟩ := hHv k₀ hk₀
  rw [hf] at hX
  obtain ⟨X, ⟨hX, hFX⟩, rfl⟩ := hX
  have hbX : st.Anc b X := Store.anc_of_honest hcoh hr (hsubH.trans honestBlocks_subset_held)
    ((honest_anc_of_runExtends hv hnc (hBase c jc hcE hch hcs) hbH rfl (hsubH hX) hXr).mono
      honestBlocks_subset_held) hX
  have hbst : b ∈ st.tree := anc_mem_left hbX hX
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hFbst : st.Anc st.F b := by
    rcases Goldilocks.Anc.total hacc.2.1 hFX hbX with h | h
    · exact h
    rcases store_F_slot hr with hgF | ⟨W, hW, hFW⟩
    · rw [hacc.2.1.1 (Goldilocks.Store.cache_invariants _ _ _ _ hr).1 hacc.2.2.1 hgF]
      exact hacc.2.2.2 b hbst
    · have := hslot W (hsub hW)
      rcases AC.slot_lt_of_store_anc hB h with heq | hlt
      · rw [heq]; exact .refl
      · omega
  refine ⟨hbst, hFbst, H, hcC, fun k hk => ?_⟩
  obtain ⟨c, hc, hck, hcsup, -, ⟨Y, hY, hYr⟩, jc, hcE, hch, hcs⟩ := hHv k hk
  refine ⟨c, hcsup, hc, hck, ?_⟩
  rw [hf] at hY ⊢
  obtain ⟨Y, hY, rfl⟩ := hY
  exact runExtends_to_frame hv hnc hr hsubH ⟨b, ⟨hbst, hFbst⟩, rfl⟩ ⟨Y, hY, hYr⟩
    (hBase c jc hcE hch hcs)

end Consensus.EpbsGoldilocks

end
