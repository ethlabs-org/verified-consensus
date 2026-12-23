module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.OutageReader
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family

public section

/-! # Outage under growing faults: the extending majority

* `ExtendingMajorityAt.anti` (in the block), `ExtendingMajorityAt.anti_time` (a majority charged
  at `d` is one at every `d' ≤ d`), and `extendingMajority_of_all_at` (L4: when every vote of
  label `q` by a node honest at its cast extends `B`, the committee slot count `f_d < h_{t_q + Δ}`
  of the slot-`q` committee charged at `d ≥ t_q + Δ` gives the majority at `d`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-! ### The extending majority -/

/-- A majority persists when the opponents shrink and the extending casters grow. -/
private theorem ExtendingMajorityAt.of_subset {K : AC.CommitteeDict sp.n}
    {B B' : AC.Blk sp.n (List (FG.Att sp.n))} {q : Nat} {d d' : Time}
    (h : ExtendingMajorityAt tr H K B q d) (hO : OpponentsAt tr H B' q d' ⊆ OpponentsAt tr H B q d)
    (hE : ExtendingCastersAt tr H B q d ⊆ ExtendingCastersAt tr H B' q d') :
    ExtendingMajorityAt tr H K B' q d' := by
  rw [extendingMajorityAt_iff] at h ⊢
  exact (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hO)).trans_lt
    (h.trans_le (Set.ncard_le_ncard hE))

/-- **Downward monotonicity in the block**: from the protected origin to any block below it. -/
theorem ExtendingMajorityAt.anti {K : AC.CommitteeDict sp.n}
    {B B' : AC.Blk sp.n (List (FG.Att sp.n))} {q : Nat} {d : Time}
    (hBB' : Anc (tr.HonestBlocksAt H) B' B) (h : ExtendingMajorityAt tr H K B q d) :
    ExtendingMajorityAt tr H K B' q d := by
  refine h.of_subset (fun x hx => opponentsAt_iff.2 ((opponentsAt_iff.1 hx).imp_right ?_))
    fun x hx => ?_
  · rintro ⟨hx, k, e, hv, hs, hne⟩
    exact ⟨hx, k, e, hv, hs, fun h => hne (voteExtends_of_anc h hBB')⟩
  · obtain ⟨hx, k, e, hv, hs, hext⟩ := extendingCastersAt_iff.1 hx
    exact extendingCastersAt_iff.2 ⟨hx, k, e, hv, hs, voteExtends_of_anc hext hBB'⟩

/-- **Downward monotonicity in the charging time**: a majority charged at `d` is a majority
charged at every `d' ≤ d` (a caster honest at `d` is honest at `d'`; an opponent honest at `d'`
is an opponent at `d` or compromised by `d`). -/
theorem ExtendingMajorityAt.anti_time (hanti : Antitone H) {K : AC.CommitteeDict sp.n}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {q : Nat} {d d' : Time} (hd : d' ≤ d)
    (h : ExtendingMajorityAt tr H K B q d) : ExtendingMajorityAt tr H K B q d' := by
  refine h.of_subset (fun x hx => opponentsAt_iff.2 (or_iff_not_imp_left.2 fun hxd => ?_))
    fun x hx => extendingCastersAt_iff.2 ((extendingCastersAt_iff.1 hx).imp_left (hanti hd ·))
  have hxd := not_not.1 hxd
  exact ⟨hxd, ((opponentsAt_iff.1 hx).resolve_left fun h => h (hanti hd hxd)).2⟩

/-- **L4, charged at `d`**: when every vote of label `q` by a node honest at its cast extends `B`,
the opponents at `d` in the slot-`q` committee are its members compromised by `d`, and the
extending casters at `d` hold every member honest at `d` that is awake and joined at `t_q + Δ`
(permitted to vote by the gate); the committee slot count charged at `d ≥ t_q + Δ` gives the
majority. -/
theorem extendingMajority_of_all_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n}
    (hGate : ∀ t, 0 ≤ t → ∀ x, x ∈ H t → ∀ i, (∀ k < i, tr.time k ≤ t) → ∀ s,
      ((tr.state x i).ac.mayVote s = true ↔ x ∈ K.committee s))
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {q : Nat} {d : Time}
    (hall : ∀ x k e, HVoteAt tr H x k e → e.msg.slot = q →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B)
    (hd : sp.ts q + sp.Δ ≤ d) (hfb : AC.FaultBoundK K q tr.projAC (H d) (sp.ts q + sp.Δ)) :
    ExtendingMajorityAt tr H K B q d := by
  rw [extendingMajorityAt_iff]
  have hO : K.committee q ∩ OpponentsAt tr H B q d ⊆ K.committee q ∩ (H d)ᶜ := by
    rintro x ⟨hxK, hx⟩
    refine ⟨hxK, (opponentsAt_iff.1 hx).resolve_right ?_⟩
    rintro ⟨-, k, e, hv, hs, hne⟩
    exact hne (hall x k e hv hs)
  refine (Set.ncard_le_ncard hO).trans_lt (hfb.trans_le (Set.ncard_le_ncard ?_))
  rintro x ⟨hxK, hx, hwj⟩
  obtain ⟨hw, hj⟩ := (mem_awakeJoined_projAC hrun).1 hwj
  obtain ⟨k, e, hv, hs, -⟩ := vote_of_awake_joined_at hrun hnc (hrun.antitone hd hx)
    (mayVote_of_committee hGate (ts_add_delta_nonneg _) (hrun.antitone hd hx) hxK) hw hj
  exact extendingCastersAt_iff.2 ⟨hx, k, e, hv, hs, hall x k e hv hs⟩

end Consensus.Goldilocks.Compose.Growing

end
