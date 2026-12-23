module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Highest

public section

/-! # Goldilocks AC: honest votes in a voter's merged view

Under the honest-object facts (unforgeable signatures) and one vote per slot (A0.8): every
vote of an honest validator in an honest voter's merged view was emitted by that validator's
node no later than the vote, so an honest validator is never an equivocator there; and an
honest vote's head is a block of the voter's frame, of a slot no later than the vote's. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → ACState sp.n}

/-- The walk of a subtree of a well-formed frame ends in the frame's tree. -/
theorem getHead_mem {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {T : Set (Blk sp.n FGP)}
    (hT : T ⊆ Φ.tree) (A : ACState sp.n) (t : Time) (V : View sp.n) (σ : Int) :
    getHead sp A Φ t T V σ ∈ Φ.tree :=
  getHead_mem_of_finalized_mem hΦ.rooted.1 hT A t V σ

/-- `honest_merged_vote` at a vote branch: a vote of an honest validator
in the read point's merged view was emitted by its node at a cut no later than the branch's
call. -/
theorem honest_merged_vote_branch
    (hrun : ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {R : ACState sp.n} (hb : VoteBranchAt tr y i ℓ R)
    {σ : Nat} {v : Vote sp.n} (hv : v ∈ (mergedVoteView sp R ℓ.frame σ).votes)
    (hvH : v.val ∈ H) : ∃ j ≤ i, ∃ e', VoteAt tr v.val j e' ∧ e'.msg = v := by
  have hr := hrun.localRun
  have hpost {w : Vote sp.n} {τ : Nat} (hw : w ∈ R.pool τ) : w ∈ (tr.state y (i + 1)).pool τ :=
    state_succ_of_call hb.callAt ▸ pool_post_of_voteBranchAt hr hy hb hw
  have hpool {w : Vote sp.n} {τ : Nat} (hw : w ∈ R.pool τ) (hwH : w.val ∈ H) :
      ∃ j ≤ i, ∃ e', VoteAt tr w.val j e' ∧ e'.msg = w :=
    let ⟨j, hj, h⟩ := hrun.honest.pool_vote y hy _ _ w (hpost hw) hwH
    ⟨j, Nat.lt_succ_iff.1 hj, h⟩
  rcases hv with hv | ⟨B, hB, -, hv | ⟨x, hx, x', hx', hne, hxv, hx'v⟩⟩
  · have hv : v ∈ R.poolAt ((σ : Int) - 1) := (List.mem_filter.1 hv).1
    simp only [ACState.poolAt] at hv
    split_ifs at hv
    · simp at hv
    · exact hpool hv hvH
  · -- a declared vote held exactly: a pool vote of the read point
    exact hpool (by simpa only [ACState.poolAt_natCast] using hv) hvH
  · -- a declared vote counted for a pool pair of its honest validator: impossible
    simp only [Set.mem_ofPred_eq, ACState.poolAt_natCast] at hx hx'
    obtain ⟨j, -, e₁, hv₁, rfl⟩ := hpool hx (hxv ▸ hvH)
    obtain ⟨j', -, e₂, hv₂, rfl⟩ := hpool hx' (hx'v ▸ hvH)
    rw [hxv] at hv₁
    rw [hx'v] at hv₂
    exact absurd (congrArg Emission.msg (one_vote_per_slot sp _ _ _ _ hr _ hvH _ _ _ _
      hv₁ hv₂ ((state_pool_slot sp hr hrun.vstart hy _ _ _ (hpost hx)).trans
        (state_pool_slot sp hr hrun.vstart hy _ _ _ (hpost hx')).symm)).2) hne

/-- A vote of an honest validator in an honest voter's merged view was emitted by its node at a cut
no later than the voter's call. Via `honest_merged_vote_branch` at the
cast's vote branch. -/
theorem honest_merged_vote
    (hrun : ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hc : CastAt tr y i ℓ e) {σ : Nat}
    {v : Vote sp.n} (hv : v ∈ (mergedVoteView sp e.readPoint ℓ.frame σ).votes)
    (hvH : v.val ∈ H) : ∃ j ≤ i, ∃ e', VoteAt tr v.val j e' ∧ e'.msg = v :=
  honest_merged_vote_branch hrun hy (voteBranchAt_of_castAt hrun.localRun hy hc) hv hvH

/-- **An honest validator is not an equivocator in the merged view of a vote branch's read point**,
whether or not the node may vote in the slot. From starts up to the vote permission. -/
theorem honest_not_equivocator_branch
    (hrun : ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {R : ACState sp.n} (hb : VoteBranchAt tr y i ℓ R)
    {σ : Nat} {w : Fin sp.n} (hw : w ∈ H) :
    w ∉ equivocators (mergedVoteView sp R ℓ.frame σ).votes := by
  have hr := hrun.localRun
  rintro ⟨x, hx, x', hx', hne, rfl, hxx⟩
  obtain _ | s := σ
  · rcases hx with hx | ⟨B, ⟨hB, hBs, -⟩, hv, -⟩
    · simpa [ACState.poolAt] using (List.mem_filter.1 hx).1
    · have := (frame_validPayload sp hr hy hb.callAt B hB).1 x hv
      omega
  obtain ⟨j, -, e₁, hv₁, rfl⟩ := honest_merged_vote_branch hrun hy hb hx hw
  obtain ⟨j', -, e₂, hv₂, rfl⟩ := honest_merged_vote_branch hrun hy hb hx' (hxx ▸ hw)
  rw [hxx] at hv₂
  exact hne (congrArg Emission.msg (one_vote_per_slot sp _ _ _ _ hr _ (hxx ▸ hw) _ _ _ _ hv₁
    hv₂ ((merged_vote_slot_branch hr hrun.vstart hy hb _ hx).trans
      (merged_vote_slot_branch hr hrun.vstart hy hb _ hx').symm)).2)

/-- An honest validator is not an equivocator in an honest voter's merged view. From starts up to
the vote permission. Via `honest_not_equivocator_branch` at the cast's vote
branch. -/
theorem honest_not_equivocator
    (hrun : ACRun proposer tr H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP} (hc : CastAt tr y i ℓ e) {σ : Nat}
    {w : Fin sp.n} (hw : w ∈ H) :
    w ∉ equivocators (mergedVoteView sp e.readPoint ℓ.frame σ).votes :=
  honest_not_equivocator_branch hrun hy (voteBranchAt_of_castAt hrun.localRun hy hc) hw

/-- An honest vote's head is a block of the call's frame, of a slot no later than the vote's. -/
theorem honest_head_frame
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini) {x : Fin sp.n}
    (hx : x ∈ H) {j : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr x j ℓ e) :
    ∃ Hd ∈ ℓ.frame.tree, Hd.root = e.msg.head ∧ Hd.slot ≤ e.msg.slot := by
  obtain ⟨-, hs, -, hh⟩ := castAt_spec hr hx hc
  have hm := getHead_mem (frameIn_of_callAt hr hx hc.1).1 (T := ℓ.frame.viableTree
    (voteDomain sp e.readPoint ℓ.frame e.msg.slot)) (fun _ hB => voteDomain_subset_tree hB.1)
    e.readPoint (tr.time j) (mergedVoteView sp e.readPoint ℓ.frame e.msg.slot)
    ((e.msg.slot : Int) - 1)
  exact ⟨_, hm, hh.symm, (frame_slot_le sp hr hx hc.1 _ hm).trans hs.ge⟩

/-- An honest vote's head is an honest block of a slot no later than the vote's. -/
theorem honest_head
    (hrun : ACRun proposer tr H U ini)
    {x : Fin sp.n} (hx : x ∈ H) {j : Nat}
    {e : Em sp FGP} (hv : VoteAt tr x j e) :
    ∃ Hd ∈ U, Hd.root = e.msg.head ∧ Hd.slot ≤ e.msg.slot := by
  obtain ⟨ℓ, hc⟩ := hv
  obtain ⟨Hd, hHd, h⟩ := honest_head_frame hrun.localRun hx hc
  exact ⟨Hd, (frameIn_of_callAt hrun.localRun hx hc.1).2 hHd, h⟩

end Consensus.Goldilocks.AC

end
