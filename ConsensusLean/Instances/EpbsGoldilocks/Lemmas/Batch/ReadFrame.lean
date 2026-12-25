module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority

/-! # The honest votes an honest walk reads for a candidate

When the honest ballots of a slot are at or above a node of the candidate `b`, and the reader's
finalized block is below `b`, the reader's walk after the slot reads each of them, and their signers
are a majority of its participants and of the committee. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The honest ballots above a candidate are a majority of an honest walk's views.** Let the
horizon-honest ballots of slot `σ` be at or above a node of `b`, and `v`'s finalized block after
event `j` be below `b`. The voter tally `q` of slot `σ` that `v` appends at `j` holds and supports,
for a majority of its participants and at least half of the committee, one ballot each: the
horizon-honest one that the signer emitted. -/
theorem voterView_majority_above (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z) {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r)
    {i : Status} {σ : Nat} (hσ1 : 1 ≤ σ) (hg : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat))
    (hz : 4 * r.1.ΔAC * σ + 3 * r.1.ΔAC ≤ z)
    (hBase : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.slot = σ → RunExtends r ⟨b.root, i⟩ c.target)
    {v : V} {j : Nat} (hjl : j < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1))) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) (hk : q.kind = .voter) (hqs : q.slot = σ)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F b) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      min (Fintype.card V) ep.headSeats ≤ 2 * H.card ∧
      ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
        (∀ c' ∈ q.heads.held, c'.signer = k → c' = c) ∧
        (∃ X ∈ q.frame.tree, X.root = c.target.root) ∧ ∃ jc, EmittedAt r c jc ∧
          r.2.point.HonestAt (r.2.key c.signer) r.2.horizon ∧ c.slot = σ := by
  obtain ⟨H, hHP, hcP, hcC, hH⟩ := honestViewMajorityH_iff.mp
    (honestViewMajorityH_of_drained hv hnc hD) v j q σ hjl hvh hq hk hqs hσ1 hg hz
    (fun c jc hc hcs hch B hB hBr =>
      hFb.trans (honest_anc_of_runExtends hv hnc (hBase c jc hc hch hcs) hbH rfl hB hBr))
    (fun c jc hc _ _ B hB hBr => emitted_target_shape hv hnc hc hB hBr)
  refine ⟨H, hHP, hcP, (Compat.headCommittee_card hv σ).ge.trans hcC.le, fun k hk => ?_⟩
  obtain ⟨-, hkh, c, hc, hck, hcs, hcsup, huniq, hX, jc, -, hcE⟩ := hH k hk
  exact ⟨c, hc, hck, hcsup, huniq, hX, jc, hcE, hck ▸ hkh, hcs⟩

end Consensus.EpbsGoldilocks

end
