module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.PivotWalk
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.SuffixWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewAgree
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkEnd
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OldAnchor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoterFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.RowSources

public section

/-! # Goldilocks under `Sleepy` with growing faults: the suffix of the proposal walk

The growing-fault forms of `Compose/Service/Suffix`: at a slot-`s` vote of a node honest then,
with the proposer honest at `t_s + Δ` (the hold, so at the vote, which is cast by `t_s + Δ`), the
proposer's best child on the suffix from the pivot is the voter's (`suffix_agree_at`), no old
child of `Q` is eligible at the voter (`old_child_ineligible_at`), and `P` is in the voter's
viable voter block tree (`proposal_at_voter_at`).

The forms of `Compose/Service/Suffix` under the suffix service (`suffix_agree_of`,
`old_child_ineligible_of`, `proposal_at_voter_of`) name only the proposer and the voter, at cuts up
to the vote. They are applied to the prefix through the vote's time `d`, with the service through
`min b d`; the genesis forms (`*_at`) and the seeded forms (`*_from`) share them. The genesis forms
assume `FaultyFail`, for any quorum rule. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- The premises of the suffix lemmas, read in the prefix through the time `d` of a slot-`s` vote
(the proposer honest at `t_s + Δ`, the voter at its vote), under the service from `a` with its
catch-up before `a + κ ≤ t_{s−1}`: the proposer and the voter are honest at `d`, the proposal and
the vote are calls of the prefix, the service runs through `min b d`, and the voter's `F`
and head height floor are bounded by `Q` inside the prefix's honest blocks. -/
private theorem suffix_lift_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)
    (hs : a + κ ≤ sp.ts ((s : Int) - 1))
    (hfcQ : Anc (tr.HonestBlocksAt H) ℓy.frame.F d.head)
    (hflQ : ∀ B ∈ (tr.state y j).fg.tree, Anc (tr.HonestBlocksAt H) d.head B →
      (tr.state y j).fg.IsViable B) :
    0 ≤ tr.time j ∧ tr.time i ≤ tr.time j ∧ p ∈ H (tr.time j) ∧
      (tr.upTo (tr.time j)).ProposesAt p k P ∧
      (tr.upTo (tr.time j)).projAC.CallAt p i ℓp ∧
      (AC.acProposal sp ((tr.upTo (tr.time j)).projAC.state p i) ℓp.frame (tr.time i)).2 =
        some (d, pay) ∧
      AC.CastAt (tr.upTo (tr.time j)).projAC y j ℓy e ∧
      Compose.SuffixService (H (tr.time j)) (tr.upTo (tr.time j)) a κ (min b (tr.time j)) s ∧
      Anc ((tr.upTo (tr.time j)).HonestBlocks (H (tr.time j))) ℓy.frame.F d.head ∧
      ∀ B ∈ ((tr.upTo (tr.time j)).state y j).fg.tree,
        Anc ((tr.upTo (tr.time j)).HonestBlocks (H (tr.time j))) d.head B →
        ((tr.upTo (tr.time j)).state y j).fg.IsViable B := by
  have hΔ := sp.toParams.hΔ
  have hm := hrun.time_mono
  have h0 := hrun.time_nonneg j
  have hsub := upTo_subset hrun h0
  have hjt : tr.time j ≤ sp.ts s + sp.Δ := hes ▸ (cast_head_fcRoot_at hrun hnc hy hcy).2
  have hj1 : sp.ts s ≤ tr.time j := by
    have h := (castAt_spec_at hrun hnc hy hcy).2.1
    rw [hes] at h
    exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg j) _).2 (by rw [← h])
  have hij : tr.time i ≤ tr.time j := hti ▸ hj1
  have hpj : p ∈ H (tr.time j) := hrun.antitone hjt hp
  have hpi : p ∈ H (tr.time i) := hrun.antitone (by rw [hti]; linarith) hp
  have hkt : tr.time k = sp.ts s := by
    rw [hP.2.2, sp.slotTime_eq, hPs]; rfl
  obtain ⟨hΦp, -⟩ := frameIn_at hrun hnc hpi hc
  have hQt : d.head ∈ ℓp.frame.tree := (acProposal_start_anc_head hΦp hd).2 |> fun h =>
    mem_of_anc_left h (acProposal_start_anc_head hΦp hd).1
  have hQP := mem_upTo_of_frame hrun hpj hij hc hQt
  have hst : (tr.upTo (tr.time j)).state y j = tr.state y j :=
    Trace.upTo_state tr y fun k hk => hm hk.le
  refine ⟨h0, hij, hpj,
    ⟨(RunTrace.upTo_ownBlockAt tr).mpr ⟨hkt.trans_le hj1, hP.1⟩, hP.2.1, hP.2.2⟩,
    ?_, ?_, ?_, ⟨hsync.acWindow_upTo hrun h0,
      ⟨fun x hx i' B hB hia z hz j' ℓ hc' hj' hjd' hF => ?_⟩, hsync.kappa, hs⟩,
    RunTrace.anc_upTo_of_right hrun.toLocalRun hnc h0 hQP hfcQ, fun B hB hQB => ?_⟩
  · rw [RunTrace.upTo_projAC]; exact (Trace.upTo_callAt_of_le tr.projAC hij).mpr hc
  · rw [RunTrace.upTo_projAC, projAC_upTo_state hrun hij]; exact hd
  · rw [RunTrace.upTo_projAC]; exact AC.upTo_castAt.mpr ⟨le_rfl, hcy⟩
  · rw [RunTrace.upTo_projAC] at hB hc' ⊢
    obtain ⟨hid, hB⟩ := (ACTrace.upTo_acceptAt (tr := _)).mp hB
    obtain ⟨hjd, hc'⟩ := (Trace.upTo_callAt _).mp hc'
    obtain ⟨k', hkj, hk, hkt'⟩ := hsync.acOld x i' B (hrun.antitone hid hx) hB hia z j' ℓ
      (hrun.antitone hjd hz) hc' hj' (hF.mono hsub)
    exact ⟨k', hkj.le, (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨(hm hkj.le).trans hjd, hk⟩, hkt'⟩
  · rw [hst] at hB ⊢
    exact hflQ B hB (hQB.mono hsub)

/-- The voter's `F` is below `Q`, every held descendant of `Q` is viable, and `0 < s`,
from the old origins (the genesis case): every row that the voter holds and that was signed while
honest names a block below an old origin (`vote_row_sources_at`), below `Q`
(`proposal_walk_passes_old_at`). -/
private theorem genesis_voter_facts {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b)
    (hF : FaultyFail tr H b) (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)
    (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    0 < s ∧ Anc (tr.HonestBlocksAt H) ℓy.frame.F d.head ∧
      ∀ B ∈ (tr.state y j).fg.tree, Anc (tr.HonestBlocksAt H) d.head B →
        (tr.state y j).fg.IsViable B := by
  have hΔ := sp.toParams.hΔ
  have h0 := hrun.time_nonneg j
  have hj : ∀ q < j, tr.time q ≤ tr.time j := fun _ h => hrun.time_mono h.le
  have hpi : p ∈ H (tr.time i) := hrun.antitone (by rw [hti]; linarith) hp
  have hkt : tr.time k = sp.ts s := by rw [hP.2.2, sp.slotTime_eq, hPs]; rfl
  have hs0 : 0 < s := hPs ▸ proposesAt_slot_pos hrun (by rwa [hkt, ← hti]) hP
  obtain ⟨hΦp, hΦpU⟩ := frameIn_at hrun hnc hpi hc
  obtain ⟨hstart, hsQ⟩ := acProposal_start_anc_head hΦp hd
  have hQU := hΦpU (mem_of_anc_left hsQ hstart)
  have hold := proposal_walk_passes_old_at hrun hnc hsync hinv hpi hc hcall hd hti hib hKB hBK
  have facts := SleepyKernel.historical_facts hrun hnc hF
  have cache := facts.cache_rows h0 hjb hj hy
  -- every row signed while honest names a block below `Q`
  have key : ∀ Z ∈ (tr.state y j).fg.tree, ∀ a ∈ Z.fgPayload,
      (∃ q < j, tr.SignAt a.val q a ∧ a.val ∈ H (tr.time q)) →
      ∀ E ∈ (tr.state y j).fg.tree, E.root = a.T → Anc (tr.HonestBlocksAt H) E d.head := by
    intro Z hZ a ha hs E hE hEr
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨D, hD, hED, hg | ⟨C, m, hC, hm, hDC⟩⟩ :=
      vote_row_sources_at hrun hnc hF hKB hBK hy hcy hes hjb Z hZ a ha hs E hE hEr
    · exact hED.trans (honestAt_genesis_root_anc hrun facts.coherent hD hg hQU)
    · have ht := (cast_head_fcRoot_at hrun hnc hy hcy).2
      rw [hes] at ht
      have hsj : sp.slot (tr.time j) = s' + 1 :=
        (castAt_spec_at hrun hnc hy hcy).2.1.symm.trans hes
      rcases SleepyKernel.origin_before_cases hrun ht hsj.le hC with hO | ⟨h, -⟩
      · exact hED.trans (hDC.trans (hold C hO))
      · omega
  refine ⟨hs0, ?_, fun B hB hQB => SleepyKernel.held_viable_of_rows facts h0 hjb hj hy _ cache
    (SleepyKernel.left_rows hrun hnc hF h0 hjb hj hy) hB
    fun Z hZ a ha hs E hE hEr => (key Z hZ a ha hs E hE hEr).trans hQB⟩
  have hFt := (facts.store.cache y j _ h0 hjb hj hy).1
  rw [frame_of_projAC_at hrun hy hcy.1]
  rcases cache (tr.state y j).fg.F (Or.inr rfl) with hg | ⟨Z, hZ, a, ha, hs, haT⟩
  · exact honestAt_genesis_root_anc hrun facts.coherent (mem_honestBlocksAt hrun hy hFt) hg hQU
  · exact key Z hZ a ha hs _ hFt haT.symm

/-- The genesis start of the catch-up: `0 + 0 ≤ t_{s−1}` for `s > 0`. -/
private theorem genesis_start {s : Nat} (hs0 : 0 < s) : (0 : Time) + 0 ≤ sp.ts ((s : Int) - 1) := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [add_zero, show ((s' + 1 : Nat) : Int) - 1 = (s' : Int) by push_cast; ring]
  exact ts_natCast_nonneg _

/-- **The suffix** under growing faults, under the service from `a` with its catch-up before
`a + κ ≤ t_{s−1}`, given that the voter's head height floor is at most the height of every block
of its tree above `Q`: at every block `X` from the pivot `D` to `Q` at or above the voter's anchor,
the proposer's best child is the voter's best child. The proposer is honest at `t_s + Δ` (the
hold), the voter at its vote. -/
theorem suffix_agree_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s)
    (hPQ : P.parent = some d.head.root)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} (hsD : ℓp.frame.Anc d.start D)
    (hDQ : ℓp.frame.Anc D d.head)
    (hviab : ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)
    (hdeadline : tr.time j = sp.ts s + sp.Δ)
    (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b) (hs : a + κ ≤ sp.ts ((s : Int) - 1))
    (hfcQ : Anc (tr.HonestBlocksAt H) ℓy.frame.F d.head)
    (hflQ : ∀ B ∈ (tr.state y j).fg.tree, Anc (tr.HonestBlocksAt H) d.head B →
      (tr.state y j).fg.IsViable B) :
    ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head →
      Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) X →
      X ≠ d.head →
      ∀ C, AC.IsBest sp (AC.headScore sp ℓp.frame (AC.View.ofLists pay) ((s : Int) - 1))
          {B | B ∈ ℓp.frame.viableTree ℓp.frame.tree ∧ B.parent = some X.root ∧
            AC.headEligible sp ℓp.frame (tr.time i) (AC.View.ofLists pay)
              ((s : Int) - 1) B} C →
        AC.IsBest sp (AC.headScore sp ℓy.frame (AC.mergedVoteView sp e.readPoint ℓy.frame s)
            ((s : Int) - 1))
          {B | B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s) ∧
            B.parent = some X.root ∧ AC.headEligible sp ℓy.frame (tr.time j)
              (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B} C := by
  obtain ⟨h0, hij, hpj, hP', hc', hd', hcy', hsv, -, hflQ'⟩ :=
    suffix_lift_from hrun hnc hsync hp hP hPs hc hd hti hy hcy hes hs hfcQ hflQ
  intro X hDX hXQ hanc
  have hpi : p ∈ H (tr.time i) := hrun.antitone hij hpj
  have hXU := mem_upTo_of_frame hrun hpj hij hc (Compose.mem_of_anc_left hDX
    (Compose.mem_of_anc_left hsD (acProposal_start_anc_head (frameIn_at hrun hnc hpi hc).1 hd).1))
  exact Compose.suffix_agree_of (hrun.upTo h0) (hnc.upTo _) hsv hpj hP' hPs hc' hcall hd' hti hPQ
    hsD hDQ hviab hy hcy' hes hdeadline (le_min hib hij) (le_min hjb le_rfl) hflQ' X hDX hXQ
    (RunTrace.anc_upTo_of_right hrun.toLocalRun hnc h0 hXU hanc)

/-- **The suffix** under growing faults (the form from `a = κ = 0`, with the old origins): at
every block `X` from the pivot `D` to `Q` at or above the voter's anchor, the proposer's best child
is the voter's best child. The proposer is honest at `t_s + Δ` (the hold), the voter at its
vote. -/
theorem suffix_agree_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {b : Time} (hsync : SleepyServiceBefore tr H ΔF b) (hF : FaultyFail tr H b)
    (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hPQ : P.parent = some d.head.root)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} (hsD : ℓp.frame.Anc d.start D)
    (hDQ : ℓp.frame.Anc D d.head)
    (hviab : ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)
    (hdeadline : tr.time j = sp.ts s + sp.Δ)
    (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head →
      Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) X →
      X ≠ d.head →
      ∀ C, AC.IsBest sp (AC.headScore sp ℓp.frame (AC.View.ofLists pay) ((s : Int) - 1))
          {B | B ∈ ℓp.frame.viableTree ℓp.frame.tree ∧ B.parent = some X.root ∧
            AC.headEligible sp ℓp.frame (tr.time i) (AC.View.ofLists pay)
              ((s : Int) - 1) B} C →
        AC.IsBest sp (AC.headScore sp ℓy.frame (AC.mergedVoteView sp e.readPoint ℓy.frame s)
            ((s : Int) - 1))
          {B | B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s) ∧
            B.parent = some X.root ∧ AC.headEligible sp ℓy.frame (tr.time j)
              (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B} C := by
  obtain ⟨hs0, hfcQ, hflQ⟩ := genesis_voter_facts hrun hnc hsync hF hinv hp hP hPs hc hcall hd
    hti hy hcy hes hib hjb hKB hBK
  exact suffix_agree_from hrun hnc (hsync.toFrom hrun) hp hP hPs hc hcall hd hti hPQ hsD hDQ hviab
    hy hcy hes hdeadline hib hjb (genesis_start hs0) hfcQ hflQ

/-- **No old child of `Q` is eligible at the voter** under growing faults, under the service from
`a` with its catch-up before `a + κ ≤ t_{s−1}`, given that the voter's `F` is below `Q` and
its head height floor is at most the height of every block of its tree above `Q` (the proposer
honest at `t_s + Δ`, the voter at its vote). -/
theorem old_child_ineligible_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s)
    (hPQ : P.parent = some d.head.root)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} (hDQ : ℓp.frame.Anc D d.head)
    (hviab : ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)
    (hdeadline : tr.time j = sp.ts s + sp.Δ)
    (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b) (hs : a + κ ≤ sp.ts ((s : Int) - 1))
    (hfcQ : Anc (tr.HonestBlocksAt H) ℓy.frame.F d.head)
    (hflQ : ∀ B ∈ (tr.state y j).fg.tree, Anc (tr.HonestBlocksAt H) d.head B →
      (tr.state y j).fg.IsViable B)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBv : B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s))
    (hBQ : B.parent = some d.head.root) (hBs : B.slot < s) :
    ¬ AC.headEligible sp ℓy.frame (tr.time j)
      (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B := by
  obtain ⟨h0, hij, hpj, hP', hc', hd', hcy', hsv, hfcQ', hflQ'⟩ :=
    suffix_lift_from hrun hnc hsync hp hP hPs hc hd hti hy hcy hes hs hfcQ hflQ
  exact Compose.old_child_ineligible_of (hrun.upTo h0) (hnc.upTo _) hpj hP' hPs hc' hcall
    hd' hti hPQ hDQ hviab hy hcy' hes hsv hdeadline (le_min hib hij) (le_min hjb le_rfl)
    hfcQ' hflQ' hBv hBQ hBs

/-- **No old child of `Q` is eligible at the voter** under growing faults (the form from
`a = κ = 0`, with the old origins; the proposer honest at `t_s + Δ`, the voter at its vote). -/
theorem old_child_ineligible_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b)
    (hF : FaultyFail tr H b) (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s)
    (hPQ : P.parent = some d.head.root)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} (hDQ : ℓp.frame.Anc D d.head)
    (hviab : ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)
    (hdeadline : tr.time j = sp.ts s + sp.Δ)
    (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBv : B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s))
    (hBQ : B.parent = some d.head.root) (hBs : B.slot < s)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ¬ AC.headEligible sp ℓy.frame (tr.time j)
      (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B := by
  obtain ⟨hs0, hfcQ, hflQ⟩ := genesis_voter_facts hrun hnc hsync hF hinv hp hP hPs hc hcall hd
    hti hy hcy hes hib hjb hKB hBK
  exact old_child_ineligible_from hrun hnc (hsync.toFrom hrun) hp hP hPs hc hcall hd hti hPQ hDQ
    hviab hy hcy hes hdeadline hib hjb (genesis_start hs0) hfcQ hflQ hBv hBQ hBs

/-- **`P` is in the voter's viable voter block tree** under growing faults, under the service from
`a` with its catch-up before `a + κ ≤ t_{s−1}`, given that the voter's `F` is below `Q` and
its head height floor is at most the height of every block of its tree above `Q` (the proposer
honest at `t_s + Δ`, the voter at its vote). -/
theorem proposal_at_voter_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s)
    (hPQ : P.parent = some d.head.root) {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s) (hjb : tr.time j ≤ b)
    (hs : a + κ ≤ sp.ts ((s : Int) - 1))
    (hfcQ : Anc (tr.HonestBlocksAt H) ℓy.frame.F d.head)
    (hflQ : ∀ B ∈ (tr.state y j).fg.tree, Anc (tr.HonestBlocksAt H) d.head B →
      (tr.state y j).fg.IsViable B) :
    P ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s) := by
  obtain ⟨h0, -, hpj, hP', hc', hd', hcy', hsv, hfcQ', hflQ'⟩ :=
    suffix_lift_from hrun hnc hsync hp hP hPs hc hd hti hy hcy hes hs hfcQ hflQ
  exact Compose.proposal_at_voter_of (hrun.upTo h0) (hnc.upTo _) hsv hpj hP' hPs hc' hd' hPQ
    hy hcy' hes (le_min hjb le_rfl) hfcQ' hflQ'

/-- **`P` is in the voter's viable voter block tree** under growing faults (the form from
`a = κ = 0`, with the old origins; the proposer honest at `t_s + Δ`, the voter at its vote). -/
theorem proposal_at_voter_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b)
    (hF : FaultyFail tr H b) (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s)
    (hPQ : P.parent = some d.head.root) {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)
    (hib : tr.time i ≤ b) (hjb : tr.time j ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    P ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s) := by
  obtain ⟨hs0, hfcQ, hflQ⟩ := genesis_voter_facts hrun hnc hsync hF hinv hp hP hPs hc hcall hd
    hti hy hcy hes hib hjb hKB hBK
  exact proposal_at_voter_from hrun hnc (hsync.toFrom hrun) hp hP hPs hc hd hti hPQ hy hcy hes
    hjb (genesis_start hs0) hfcQ hflQ

end Consensus.Goldilocks.Compose.Growing

end
