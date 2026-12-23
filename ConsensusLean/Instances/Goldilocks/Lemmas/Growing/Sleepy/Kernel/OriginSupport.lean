module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee

/-! # Optimistic origin support from the native AC projection -/

public section
namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {proposer : Nat → Fin sp.n} {acIni : Fin sp.n → AC.ACState sp.n}

/-- **An optimistic write has an honest supporting vote at or before its cut**: the supporter
is honest at its vote and votes at a cut `q ≤ r`. -/
theorem optimistic_supporter_le_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hP : AC.CommitteePAt K tr.projAC H)
    (hpos : 0 < sp.committeeSize)
    {x : Fin sp.n} {r s : Nat} (hx : x ∈ H (tr.time r))
    (hf : 2 * (K.committee s ∩ (H (tr.time r))ᶜ).ncard < sp.committeeSize)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hop : AC.OptimisticLockAt tr.projAC x r s B CV) :
    ∃ z q e, q ≤ r ∧ z ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC z q e ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hr := hac.upTo (hac.localRun.time_nonneg r)
  obtain ⟨-, h34, ell, A, hpt, -, hCV, hcast, hK⟩ := AC.optimisticLockAt_spec hr hx
    ((AC.upTo_optimisticLockAt hac.localRun.time_mono).mpr ⟨le_rfl, hop⟩) K
    ((AC.CommitteePAt.upTo hac.localRun.time_mono hac.localRun.antitone hP _).1 x hx _)
  obtain ⟨_, ⟨v, hv, rfl⟩, hz⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := K.committee s ∩ (H (tr.time r))ᶜ) (t := AC.voters CV) (by omega)
  have hvH : v.val ∈ H (tr.time r) := by_contra fun h => hz ⟨hK ⟨v, hv, rfl⟩, h⟩
  obtain ⟨-, hvs, R, hR, hRr, hBR⟩ := hCV v hv
  obtain ⟨q, hqr, e, he, rfl⟩ := hcast v hv hvH
  have hframe := (AC.frameIn_of_callAt hr.localRun hx hpt.1).2
  exact ⟨_, q, e, hqr, hac.localRun.antitone (hac.localRun.time_mono hqr) hvH,
    (AC.upTo_voteAt.mp he).2, hvs, R, hframe hR, hRr, hBR.mono hframe⟩

theorem optimistic_supporter_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hP : AC.CommitteePAt K tr.projAC H)
    (hpos : 0 < sp.committeeSize)
    {b : Time} {x : Fin sp.n} {r s : Nat} (hx : x ∈ H (tr.time r)) (hrb : tr.time r ≤ b)
    (hf : 2 * (K.committee s ∩ (H (tr.time r))ᶜ).ncard < sp.committeeSize)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hop : AC.OptimisticLockAt tr.projAC x r s B CV) :
    ∃ z q e, z ∈ H (tr.time q) ∧ tr.time q ≤ b ∧ AC.VoteAt tr.projAC z q e ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg B :=
  let ⟨z, q, e, hqr, hz, hv, hs, hB⟩ := optimistic_supporter_le_at hac hP hpos hx hf hop
  ⟨z, q, e, hz, (hac.localRun.time_mono hqr).trans hrb, hv, hs, hB⟩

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
  have hm := hac.localRun.time_mono
  have hanti := hac.localRun.antitone
  have hr := hac.upTo (hac.localRun.time_nonneg r)
  have hq := hac.upTo (hac.localRun.time_nonneg q)
  have hPK := fun t => (AC.CommitteePAt.upTo hm hanti hP t).1
  obtain ⟨-, h34, ell, A, hpt, -, hCV, hcast, hK⟩ := AC.optimisticLockAt_spec hr hx
    ((AC.upTo_optimisticLockAt hm).mpr ⟨le_rfl, hC⟩) K (hPK _ x hx _)
  obtain ⟨-, h34', ell', A', hpt', -, hDV, hcast', hK'⟩ := AC.optimisticLockAt_spec hq hy
    ((AC.upTo_optimisticLockAt hm).mpr ⟨le_rfl, hD⟩) K (hPK _ y hy _)
  rw [← hsize s] at hf
  -- a counted voter of both, honest at the later write, cast one vote in slot `s`
  obtain ⟨_, ⟨⟨v, hv, rfl⟩, v', hv', hvz⟩, hz⟩ := AC.quorums_meet _ (hsize s) hK hK' h34 h34' hf
  have hz := not_not.mp hz
  obtain ⟨-, hvs, R, hR, hRr, hCR⟩ := hCV v hv
  obtain ⟨-, hvs', R', hR', hRr', hDR⟩ := hDV v' hv'
  obtain ⟨i, _, e, he, rfl⟩ := hcast v hv (hanti (le_max_left _ _) hz)
  obtain ⟨i', _, e', he', rfl⟩ := hcast' v' hv' (hanti (le_max_right _ _) (hvz ▸ hz))
  obtain ⟨hit, he⟩ := AC.upTo_voteAt.mp he
  obtain ⟨hit', he'⟩ := AC.upTo_voteAt.mp he'
  obtain ⟨_, rfl⟩ := AC.one_vote_per_slot sp _ _ _ _
    (hac.upTo ((hac.localRun.time_nonneg r).trans (le_max_left _ (tr.time q)))).localRun
    _ hz i i' e e' (AC.upTo_voteAt.mpr ⟨hit.trans (le_max_left _ _), he⟩)
    (AC.upTo_voteAt.mpr ⟨hit'.trans (le_max_right _ _), hvz ▸ he'⟩) (hvs.trans hvs'.symm)
  have hU := (AC.frameIn_of_callAt hr.localRun hx hpt.1).2
  have hU' := (AC.frameIn_of_callAt hq.localRun hy hpt'.1).2
  obtain rfl : R = R' := hac.localRun.coherent.1 (hU hR) (hU' hR') (hRr.trans hRr'.symm)
  exact AC.anc_total hac.localRun.coherent (hCR.mono hU) (hDR.mono hU')

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
