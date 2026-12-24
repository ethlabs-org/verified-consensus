module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFullRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.FinalitySlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The unlocking views of the batch after a FULL candidate

`unlock_of_view` (Batch/ReaderOld) for `⟨b, FULL⟩` (`unlock_of_view_full`), the input `hUnl` of
`readerLocks_at_tick_node` with `P = ⟨b, FULL⟩`: an honest voter tally of slot `σ = b.slot + 1`
holds in its views a half-committee of supported votes whose targets extend `⟨b, FULL⟩` in its
frame (`honestViewMajorityH_of_drained`, `promptBallot_runExtends`, `runExtends_to_frame`), and
the frame's store holds `b` above its finalized block: some vote's target block is above `b`, and
the finalized block is two slots below a block of a store of slot at most `b.slot + 2`
(`store_F_slot`), so not above `b`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open FGProjection.RunCuts in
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
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hsubH : st.tree ⊆ HonestBlocks r := hsub.trans (store_subset_honestBlocks hv hkl hvk)
  have hheld : st.tree ⊆ HeldBlocks r := fun B hB =>
    FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, k, hsub hB⟩
  have toSt : ∀ {X Y : Beacon (Fintype.card V)}, Goldilocks.Anc (HeldBlocks r) X Y →
      Y ∈ st.tree → st.Anc X Y := by
    intro X Y h hY
    induction h with
    | refl => exact .refl
    | tail _ hYC ih =>
      rcases ((Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 _ hY).cases_tail with
        hg | ⟨Z, -, hZ⟩
      · exact absurd hYC.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
      · obtain rfl : Z = _ := hcoh.1 (hheld hZ.1) hYC.1
          (Option.some.inj (hZ.2.2.symm.trans hYC.2.2))
        exact (ih hZ.1).tail hZ
  -- honest slot-`σ` ballots are above `⟨b, FULL⟩`
  have hext : ∀ c jc, EmittedAt r c jc → c.slot = b.slot + 1 →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      ∃ T ∈ HonestBlocks r, T.root = c.target.root ∧ Goldilocks.Anc (HonestBlocks r) b T := by
    intro c jc hc hcs hch
    obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp
      (ballotAbove_of_runExtends_honest hv hnc hbH (promptBallot_runExtends hv hPH hH hc hcs hch))
    rw [hinj hR hbH hRr] at hRT
    exact ⟨T, hT, hTr, hRT⟩
  obtain ⟨H, -, -, hcC, hHv⟩ := honestViewMajorityH_iff.mp
    (honestViewMajorityH_of_drained hv hnc hD) v j' q (b.slot + 1) hj' hvh hq hk hqs (by omega)
    (by simpa using hg) hbz
    (fun c jc hc hcs hch B hB hBr => by
      obtain ⟨T, hT, hTr, hbT⟩ := hext c jc hc hcs hch
      obtain rfl : B = T := hinj hB hT (hBr.trans hTr.symm)
      exact hFb.trans hbT)
    (fun c jc hc hcs hch B hB hBr => by
      obtain ⟨T, hT, hTr, hTs⟩ := emitted_target_slot_le hv hc
      have hcH : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (jc + 1)) := fun hf =>
        hch (r.2.point.faultyAt_mono (by
          have hΔ := r.1.ΔAC_pos
          have := (emittedAt_time hv hc).2
          rw [hcs] at this
          exact le_trans this (le_trans (by linarith) hH)) hf)
      have hTH := store_subset_honestBlocks hv (emittedAt_lt_length hv hc) hcH hT
      obtain rfl : B = T := hinj hB hTH (hBr.trans hTr.symm)
      exact ⟨hTs, fun h => emitted_target_pending hv hc hT hTr h⟩)
  have hcs : (Family.params (Reads.atCut r v k)).committeeSize ≤ 2 * H.card := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 (b.slot + 1))
    change (r.2.sel (.c1 (b.slot + 1))).card = min ep.headSeats (Fintype.card V) at h
    change min (Fintype.card V) ep.headSeats ≤ 2 * H.card
    rw [min_comm, ← h]
    exact hcC.le
  -- `b` is held in `st` below a vote's target block, above the finalized block
  obtain ⟨kk, hkk⟩ : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨-, hkh, c, -, hck, hcsl, -, -, ⟨X, hX, hXr⟩, jc, -, hcE⟩ := hHv kk hkk
  rw [hf] at hX
  obtain ⟨X₀, ⟨hX₀, hFX₀⟩, rfl⟩ := hX
  obtain ⟨T, hT, hTr, hbT⟩ := hext c jc hcE hcsl (hck ▸ hkh)
  obtain rfl : T = X₀ := hinj hT (hsubH hX₀) (hTr.trans hXr.symm)
  have hbX := toSt (hbT.mono honestBlocks_subset_held) hX₀
  have hbst : b ∈ st.tree := by
    rcases Relation.ReflTransGen.cases_head hbX with h | ⟨_, hp, _⟩
    · exact h ▸ hX₀
    · exact hp.1
  have hstcoh := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1
  have hFbst : st.Anc st.F b := by
    rcases Goldilocks.Anc.total hstcoh hFX₀ hbX with h | h
    · exact h
    · have hFm := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
      rcases store_F_slot hr with hgF | ⟨W, hW, hFW⟩
      · have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
        rw [hacc.2.1.1 hFm hacc.2.2.1 hgF]
        exact hacc.2.2.2 b hbst
      · have := hslot W (hsub hW)
        rcases AC.slot_lt_of_store_anc hB h with heq | hlt
        · rw [heq]; exact .refl
        · omega
  refine ⟨hbst, hFbst, H, hcs, fun kk hkk => ?_⟩
  obtain ⟨-, hkh, c, hc, hck, hcsl, hcsup, -, ⟨Y, hY, hYr⟩, jc, -, hcE⟩ := hHv kk hkk
  refine ⟨c, hcsup, hc, hck, ?_⟩
  rw [hf] at hY ⊢
  obtain ⟨Y₀, hY₀, rfl⟩ := hY
  exact runExtends_to_frame hv hnc hr hsubH ⟨b, ⟨hbst, hFbst⟩, rfl⟩ ⟨Y₀, hY₀, hYr⟩
    (promptBallot_runExtends hv hPH hH hcE hcsl (hck ▸ hkh))

end Consensus.EpbsGoldilocks

end
