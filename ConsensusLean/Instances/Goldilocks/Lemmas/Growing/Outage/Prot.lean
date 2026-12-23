module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee

public section

/-! # Outage lock safety under growing faults: retention of the protection, one cut

Every fact here is local to one node at one cut `k` at which it is honest, so each static fact
is lifted to the prefix through `d = t_k` (`Growing.GoldilocksRun.upTo`), where the node's states
at `k` and `k + 1` are the run's.

* `unlockKeeps_of_voteCompat_at`: `unlock` at an AC call of a node honest at its cut `j` keeps a
  frame block `B` when the slot votes cast before `j` by a set `G` of validators honest at `j` have
  heads compatible with `B`, and `2·|K σ ∩ Gᶜ| < committeeSize` at `σ = slot(t_j) − 1`, with P and
  the frame votes in the committees `K` (`CommitteeFacts`). -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- **`unlock` keeps `B` against the honest votes outside `W`**: at an AC cut `j` of an honest
`y`, with `B` in the frame's tree, P for the committees `K`, and
`2·|K σ ∩ (Hᶜ ∪ W)| < committeeSize` at `σ = slot(t_j) − 1`, if every honest vote of slot `σ`
cast before `j` by a validator outside `W` has a head compatible with `B`, the unlock target of
`B` at the call's view is `B`. The opposing set is `(H ∖ W) ∪ {i ∉ K σ}`: a non-member holds no
slot-`σ` vote. -/
theorem unlockKeeps_of_voteCompat {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hP : AC.CommitteeP K tr.projAC H)
    {W : Set (Fin sp.n)} {y : Fin sp.n} (hy : y ∈ H) {j : Nat}
    (hf : 2 * (K.committee (sp.slot (tr.time j) - 1) ∩ (Hᶜ ∪ W)).ncard < sp.committeeSize)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ (tr.state y j).fg.toFrame.tree)
    (hcompat : ∀ x ∈ H, x ∉ W → ∀ k < j, ∀ e, AC.VoteAt tr.projAC x k e →
      (e.msg.slot : Int) = (sp.slot (tr.time j) : Int) - 1 →
      VoteCompat (tr.HonestBlocks H) e.msg B) :
    UnlockKeeps tr y j B := by
  intro ℓ hcall
  have hrun' := goldilocks_ac_projection_from hrun hnc
  have hr := hrun'.localRun
  have hU := hr.coherent
  obtain ⟨hfr, hst, -, -⟩ := hrun.cutLaw y hy j _ hcall
  rw [hfr] at hst
  have hΦ := frameOK_state hrun.toLocalRun hy j
  have hΦU : (Node.frame (tr.state y j)).tree ⊆ tr.HonestBlocks H := fun X hX => ⟨y, hy, j, hX.1⟩
  -- pool votes are committee votes, cast by their validators if honest
  have pool : ∀ m s, ∀ v ∈ (tr.state y m).ac.pool s, v.slot = s ∧ v.val ∈ K.committee s ∧
      (v.val ∈ H → ∃ k e, AC.VoteAt tr.projAC v.val k e ∧ e.msg = v) := by
    intro m s v hv
    rw [← projAC_state hrun.toLocalRun hy] at hv
    refine ⟨AC.state_pool_slot sp hr hrun.vstart hy m s v hv, hP.1 y hy m s v hv, fun hvH => ?_⟩
    obtain ⟨k, -, h⟩ := hrun'.honest.pool_vote y hy m s v hv hvH
    exact ⟨k, h⟩
  have held : ∀ v ∈ AC.heldVotes (tr.state y j).ac (tr.state y (j + 1)).ac
      (Node.frame (tr.state y j)), v.val ∈ K.committee v.slot ∧
      (v.val ∈ H → ∃ k e, AC.VoteAt tr.projAC v.val k e ∧ e.msg = v) := by
    intro v hv
    rcases AC.mem_heldVotes.1 hv with ⟨s, hv⟩ | ⟨s, hv⟩ | ⟨-, w, hw, w', hw', hne, h, h'⟩
    · obtain ⟨rfl, h⟩ := pool j s v hv
      exact h
    · obtain ⟨rfl, h⟩ := pool (j + 1) s v hv
      exact h
    · -- a counted declaration: two distinct pool votes of the validator, so it is not honest
      obtain ⟨hs, hK, hcast⟩ := pool _ _ w hw
      obtain ⟨hs', -, hcast'⟩ := pool _ _ w' hw'
      refine ⟨h ▸ hK, fun hvH => ?_⟩
      obtain ⟨k, e, he, rfl⟩ := hcast (h ▸ hvH)
      obtain ⟨k', e', he', rfl⟩ := hcast' (h' ▸ hvH)
      rw [h', ← h] at he'
      exact absurd (congrArg (·.msg) (AC.one_vote_per_slot sp _ H _ _ hr _ (h ▸ hvH) k k' e e'
        he he' (hs.trans hs'.symm)).2) hne
  have good : ∀ v ∈ AC.heldVotes (tr.state y j).ac (tr.state y (j + 1)).ac
      (Node.frame (tr.state y j)),
      v.val ∈ H \ W ∪ (K.committee (sp.slot (tr.time j) - 1))ᶜ →
      (v.slot : Int) = (sp.slot (tr.time j) : Int) - 1 → v.val ∈ H \ W :=
    fun v hv hg hs => hg.resolve_right fun hn =>
      hn (by rw [← show v.slot = sp.slot (tr.time j) - 1 by omega]; exact (held v hv).1)
  refine AC.unlockTarget_unlockView_held_of_honest_slot
    (Hn := H \ W ∪ (K.committee (sp.slot (tr.time j) - 1))ᶜ) y ℓ.call
    (by rw [tr.state_succ_of_call hcall, hst]) hΦ _ hB
    (fun s v hv => (pool j s v hv).1) (fun s v hv => (pool (j + 1) s v hv).1)
    (hfr ▸ AC.frame_validPayload sp hr hy (projAC_callAt.2 hcall))
    (fun x hx x' hx' hxH hval hs hσ =>
      heldVotes_honest_unique hrun hnc hy hx hx' (good x hx hxH hσ).1 hval hs)
    (fun x hx hxH hs Hd hHd hHdr => ?_)
    (by rwa [Set.compl_union, compl_compl, Set.sdiff_eq, Set.compl_inter, compl_compl,
      Set.inter_comm])
  have hxH := good x hx hxH hs
  obtain ⟨k, e, hve, rfl⟩ := (held x hx).2 hxH.1
  obtain ⟨ℓ', hc'⟩ := id hve
  obtain ⟨Hd', hHd', hHd'r, hcomp⟩ := voteCompat_iff.1
    (hcompat _ hxH.1 hxH.2 k (cast_lt_of_slot hrun hnc hxH.1 hc' hs) e hve hs)
  obtain rfl : Hd = Hd' := hU.1 (hΦU hHd) hHd' (hHdr.trans hHd'r.symm)
  exact hcomp.imp (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hHd · hB)
    (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hB · hHd)

end Consensus.Goldilocks.Compose

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {d : Time}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- A vote compatibility of a vote cast in the prefix by a node honest at `d`, with a block of the
prefix's honest blocks, comes down into the prefix. -/
private theorem voteCompat_upTo
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (hd : 0 ≤ d) {x : Fin sp.n} (hx : x ∈ H d) {k : Nat}
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : AC.VoteAt (tr.upTo d).projAC x k e)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ (tr.upTo d).HonestBlocks (H d))
    (h : VoteCompat (tr.HonestBlocksAt H) e.msg B) :
    VoteCompat ((tr.upTo d).HonestBlocks (H d)) e.msg B := by
  obtain ⟨Hd, hHd, hHdr, hcomp⟩ := voteCompat_iff.1 h
  obtain ⟨Hd₂, hHd₂, hHd₂r, -⟩ := AC.honest_head
    (Compose.goldilocks_ac_projection_from (hrun.upTo hd) (hnc.upTo d))
    hx hv
  obtain rfl : Hd = Hd₂ := (honestBlocksAt_coherent hrun hnc).1 hHd (upTo_subset hrun hd hHd₂)
    (hHdr.trans hHd₂r.symm)
  exact voteCompat_iff.2 ⟨Hd, hHd₂, hHdr, compatible_upTo hrun hnc hd hHd₂ hB hcomp⟩

/-- **`unlock` keeps `B` against the votes of a set `G` honest at the cut**: at an AC cut `j` of a
node honest then, with `B` in the frame's tree, `G ⊆ H (t_j)`, the committee facts of `K` and
`2·|K σ ∩ Gᶜ| < committeeSize` at `σ = slot(t_j) − 1`, if every vote of slot `σ` cast before
`j` by a member of `G` has a head compatible with `B`, the unlock target of `B` at the call's view
is `B`. -/
theorem unlockKeeps_of_voteCompat_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {G : Set (Fin sp.n)} {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    (hG : G ⊆ H (tr.time j))
    (hf : 2 * (K.committee (sp.slot (tr.time j) - 1) ∩ Gᶜ).ncard < sp.committeeSize)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ (tr.state y j).fg.toFrame.tree)
    (hcompat : ∀ x ∈ G, ∀ k < j, ∀ e, HVoteAt tr H x k e →
      (e.msg.slot : Int) = (sp.slot (tr.time j) : Int) - 1 →
      VoteCompat (tr.HonestBlocksAt H) e.msg B) :
    UnlockKeeps tr y j B := by
  have hd := hrun.time_nonneg j
  have hst : (tr.upTo (tr.time j)).state y j = tr.state y j :=
    RunTrace.upTo_state_of_le hrun.time_mono le_rfl
  have hf' : 2 * (K.committee (sp.slot (tr.time j) - 1) ∩ ((H (tr.time j))ᶜ ∪ Gᶜ)).ncard <
      sp.committeeSize := by
    rwa [Set.union_eq_right.mpr (Set.compl_subset_compl.mpr hG)]
  have hP : AC.CommitteeP K (tr.upTo (tr.time j)).projAC (H (tr.time j)) := by
    rw [RunTrace.upTo_projAC]
    exact AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hKB.hP _
  have h := Compose.unlockKeeps_of_voteCompat (hrun.upTo hd) (hnc.upTo _) hP hy hf'
    (by rw [hst]; exact hB) fun x hx hxG k hk e hv hs => by
      have hv' := hv
      rw [RunTrace.upTo_projAC] at hv'
      obtain ⟨hkd, hv'⟩ := AC.upTo_voteAt.mp hv'
      exact voteCompat_upTo hrun hnc hd hx hv ⟨y, hy, j, by rw [hst]; exact hB.1⟩
        (hcompat x (not_not.1 hxG) k hk e (hVoteAt_iff.2 ⟨hrun.antitone hkd hx, hv'⟩) hs)
  intro ℓ hc
  have := h ℓ ((Trace.upTo_callAt_of_le _ le_rfl).mpr hc)
  rwa [hst] at this

end Consensus.Goldilocks.Compose.Growing

end
