module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalService
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut

public section

/-! # Sources of one label and their supporters, under growing faults

A source is a result or an optimistic lock, by a writer honest at its write. The two theorems are
those about any two confirmations of one slot (`Growing/AC/WriterCompatible`), with the committee
bound and the service of the reset.

* `ResetPremisesUpTo.sources_same_label_compatible_at`: two sources of one label are compatible;
* `ResetPremisesUpTo.optimistic_supporter_at`: an optimistic lock has an honest supporting vote no
  later than its write. -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- **Two result or optimistic sources of one label are compatible**, for writers honest at their
writes by `b`, past `c_z`. -/
theorem sources_same_label_compatible_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {r q s : Nat} (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time q))
    {C D : AC.Blk sp.n (List (FG.Att sp.n))} {CV DV : Set (Vote sp.n)}
    (hC : AC.ResultAt tr.projAC x r s C CV ∨ AC.OptimisticLockAt tr.projAC x r s C CV)
    (hD : AC.ResultAt tr.projAC y q s D DV ∨ AC.OptimisticLockAt tr.projAC y q s D DV)
    (hrb : tr.time r ≤ b) (hqb : tr.time q ≤ b) (hts : cutZ sp.toParams g ≤ sp.ts s) :
    Compatible (tr.HonestBlocksAt H) C D := by
  have hgs := ProtocolBlocks.gbar_le_of_cutZ_le sp hts
  exact AC.Growing.origins_compatible
    (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl)
    (hp.sync.ac_service_at hp.run le_rfl) ((AC.le_gbar g).trans hgs) hp.committeeFacts.hP
    (hp.committeeFacts.hsize s) (fun d h0 hdb _ => hp.committee_cs2_at hgs (h0.trans hdb)
      ((AC.gbar_nonneg g).trans (hgs.trans h0)) hdb) hx hy hC hD hrb hqb

/-- **An optimistic source has an honest supporting vote no later than its write**, for a
writer honest at its write by `b`. The supporter is honest at the write. -/
theorem optimistic_supporter_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x : Fin sp.n} {r s : Nat} (hx : x ∈ H (tr.time r)) (hrb : tr.time r ≤ b)
    (hgs : AC.gbar g ≤ sp.ts s)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hop : AC.OptimisticLockAt tr.projAC x r s B CV) :
    B ∈ (tr.state x r).fg.tree ∧ ∃ z q, z ∈ H (tr.time r) ∧ q ≤ r ∧ ∃ e,
      AC.VoteAt tr.projAC z q e ∧ e.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hac := Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl
  have h := AC.Growing.OptimisticLockAt.confirmation hac hx hop
  obtain ⟨ell, A, hpt, -, hsel, -⟩ := hop
  obtain ⟨q, hq, e, he, hH, -, he'⟩ := h.supporter hac hp.committeeFacts.hP (fun _ =>
    hp.committee_cs2_at hgs ((h.optimistic rfl).1.trans hrb) (hp.run.time_nonneg r) hrb) nofun
  exact ⟨(frame_tree_subset_at hp.run hp.noColl hx hpt.1).2 (AC.optimisticSelect_mem_tree hsel),
    _, q, hH, hq, e, he, he'⟩

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end
