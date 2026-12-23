module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible

/-! # Optimistic origins of the node

What `Growing/AC/WriterCompatible` proves about confirmations of one slot, for the optimistic locks
of a run of the node: each has an honest supporter, and two of one slot are compatible. -/

public section
namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {proposer : Nat → Fin sp.n} {acIni : Fin sp.n → AC.ACState sp.n}

/-- **An optimistic write has an honest supporting vote at or before its cut**: the supporter
is honest at its vote and votes at a cut `q ≤ r`. -/
theorem optimistic_supporter_le_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hP : AC.CommitteePAt K tr.projAC H)
    (_hpos : 0 < sp.committeeSize)
    {x : Fin sp.n} {r s : Nat} (hx : x ∈ H (tr.time r))
    (hf : 2 * (K.committee s ∩ (H (tr.time r))ᶜ).ncard < sp.committeeSize)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hop : AC.OptimisticLockAt tr.projAC x r s B CV) :
    ∃ z q e, q ≤ r ∧ z ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC z q e ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  obtain ⟨q, hq, e, he, hH, -, h⟩ := (AC.Growing.OptimisticLockAt.confirmation hac hx hop).supporter
    hac hP (fun _ => hf) nofun
  exact ⟨_, q, e, hq, hac.localRun.antitone (hac.localRun.time_mono hq) hH, he, h⟩

theorem optimistic_sources_compatible_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hP : AC.CommitteePAt K tr.projAC H)
    (hsize : ∀ s, (K.committee s).ncard = sp.committeeSize)
    {x y : Fin sp.n} {r q s : Nat} (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time q))
    (hf : 2 * (K.committee s ∩ (H (max (tr.time r) (tr.time q)))ᶜ).ncard < sp.committeeSize)
    {C D : AC.Blk sp.n (List (FG.Att sp.n))} {CV DV : Set (AC.Vote sp.n)}
    (hC : AC.OptimisticLockAt tr.projAC x r s C CV)
    (hD : AC.OptimisticLockAt tr.projAC y q s D DV) :
    Compatible (tr.HonestBlocksAt H) C D := by
  exact (AC.Growing.OptimisticLockAt.confirmation hac hx hC).compatible hac
    (AC.Growing.OptimisticLockAt.confirmation hac hy hD) fun _ _ =>
      ⟨hP, hsize s, _, le_max_left _ _, le_max_right _ _, hf⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
