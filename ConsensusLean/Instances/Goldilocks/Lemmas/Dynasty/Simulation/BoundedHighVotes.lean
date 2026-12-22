module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalClientInputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedCounts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedParticipation
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- High-origin induction and participation are confined to a bounded quarantine
window. Origin-window service remains available through the actual run horizon,
without requiring that later horizon to lie in quarantine. -/
theorem native_high_origin_votes_before
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (dynastySys S epochOf V).Run)
    (hn : 1 ≤ Fintype.card V)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S epochOf) run)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run)
    (g b : Time) (hbh : b ≤ run.2.horizon) :
    let tr := projectedTrace S epochOf run.2 hn
    let sp := S.params (Model.pubOf run.1) hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ law labels proposer dg ini ownOrigin,
    Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin →
    Compose.EventPairing labels → Compose.SelectedEventLaws tr H labels →
    Compose.TickCalendar labels →
    ∀ (cm : Time → Finset (Fin sp.n)) (βK : ℚ),
    AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini →
    Compose.Growing.CommitteeFacts tr H (Generic.dictOfTime sp cm) →
    Generic.CommitteeFaultsUpTo (P := sp.toParams) βK cm H g b →
    βK ≤ 1 / 2 → 0 < sp.committeeSize →
    (∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ b → tr.awake y t) →
    ∀ c, 0 ≤ Healing.cutZ sp.toParams g → Healing.cutZ sp.toParams g ≤ b →
    Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g) →
    Healing.Growing.ResetPremisesUpTo.InQuarantine sp g b →
    SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g run.2.horizon tr.projAC →
    ∀ k, tr.time k ≤ b → ∀ x i j B,
      Healing.Growing.HighOrigin tr H g x i j B → tr.time i ≤ b →
      ∀ y ell e, y ∈ H (tr.time k) → AC.CastAt tr.projAC y k ell e → j < e.msg.slot →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  dsimp only
  intro law labels proposer dg ini ownOrigin hrun pairing events calendar cm βK hac hK
    hcf hβ hpos hawake c hz0 hzb hsnap hq hsync
  let tr := projectedTrace S epochOf run.2 hn
  let sp := S.params (Model.pubOf run.1) hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have G := heldStoreGeometry S epochOf run.2 hn b hv hcol
  have src := Simulation.projectedTrace_sourceCalls S epochOf
    run.2 hn H b
  have label : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ b → Healing.cutZ sp.toParams g ≤ sp.ts j := by
    intro x i j B ho hib
    exact Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos ho hib
      hz0 hzb hsnap
  apply Generic.selected_high_origin_votes_geometry G src hrun hac hK hpos
    (nativeChainAccountabilityFacts S epochOf run hn hv hcol hobs b) hz0 hzb hsnap
  · intro x i j B ho hib
    exact Generic.selected_high_origin_committee_count_geometry G src hrun hac
      hcf hβ hpos hK.hsize ho hib hz0 hzb hsnap (hrun.time_nonneg i) hib
  · intro x i j B ho hib
    exact Generic.selected_high_origin_committee_count_geometry G src hrun hac
      hcf hβ hpos hK.hsize ho hib hz0 hzb hsnap (hz0.trans hzb) le_rfl
  · intro x i j B ho hib
    exact projectedTrace_syncACAt_window S epochOf run.2 hn hv H
      hsync ((AC.le_gbar g).trans (ProtocolBlocks.gbar_le_of_cutZ_le sp (label x i j B ho hib)))
  · intro x i j B ho hib y k ell e hy hc hkb hj
    exact Generic.selected_transfer_service_of_awake hrun calendar hac hawake hcf hβ hpos
      hK ⟨fun x i m hx hm hai hib => hsync.1 x i m hx hm hai (hib.trans hbh),
        fun x i B hx ha hai hib => hsync.2 x i B hx ha hai (hib.trans hbh)⟩
      (label x i j B ho hib) hy hc hkb hj
  · exact ⟨fun x i m hx hm hai hib => hsync.1 x i m hx hm hai (hib.trans hbh),
      fun x i B hx ha hai hib => hsync.2 x i B hx ha hai (hib.trans hbh)⟩
  · intro y k ell e hy hkb hc E C hE hET hEh hEC hlt
    have hC := (Anc.mem hEC (fun h => by subst C; omega)).2
    exact native_left_entry_vote_origin S epochOf run hn hv hcol hb g hz0 (hzb.trans hbh)
      law labels proposer dg ini ownOrigin hrun pairing events calendar ini
      (Generic.dictOfTime sp cm) hac hK y k c hy (hkb.trans hbh) hsnap
      (fun D hD => hkb.trans (hq D hD)) hc hC hE hET hEh hEC hlt

/-- A unanimous honest vote places a bounded reset origin below the seed.
The vote-extension input is supplied by the bounded native high-origin
induction; unanimity has the native warm-vote producer's exact shape. The
seed floor then uses shared held geometry, not a stock transition. -/
theorem native_seed_floor_of_unanimous_vote
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (dynastyFamily S epochOf) (E := E))
    (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) (g b : Time) :
    let tr := projectedTrace S epochOf rho hn
    let sp := S.params (Model.pubOf E) hn
    let H := fun t => {y | rho.key y ∉ rho.faultyAt t}
    ∀ law labels proposer dg ini ownOrigin,
    Growing.LocalRunWith law labels proposer dg H
      (fun v : AC.Vote (Fintype.card V) => v.val) tr ini ownOrigin →
    ∀ (x y : Fin sp.n) (r m k u : Nat) (t : Time) (O Q : Blk sp),
    Healing.Growing.HighOrigin tr H g x r m O → tr.time r ≤ b →
    Q ∈ tr.HonestBlocksAt H →
    (∀ z i e, rho.key z ∉ rho.faultyAt (tr.time i) →
      AC.VoteAt tr.projAC z i e → e.msg.slot = u → e.msg.head = Q.root) →
    (∃ z i e, z ∈ H (tr.time i) ∧ tr.time i ≤ b ∧
      AC.VoteAt tr.projAC z i e ∧ e.msg.slot = u) →
    tr.time r < sp.ts u →
    (∀ i, tr.time i ≤ b → ∀ z ell e, z ∈ H (tr.time i) →
      AC.CastAt tr.projAC z i ell e → m < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg O) →
    0 ≤ t → t ≤ b → (∀ j < k, tr.time j ≤ t) → y ∈ H t →
    Q ∈ (tr.state y k).fg.tree →
    Anc (tr.HonestBlocksAt H) O Q ∧
      Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y k).fg.σ Q.root).h := by
  intro tr sp H law labels proposer dg ini ownOrigin hrun x y r m k u t O Q ho hrb
    hQ hun hvote hru hext ht htb hk hy hQheld
  have hmu : m < u := by
    obtain ⟨_, _, ⟨CV, ell, D, _, hlock, _⟩, _⟩ := ho
    rcases hlock with ⟨ell, C, hu, _⟩ | ⟨ell, A, _, hs, _⟩
    · have htime : tr.time r = sp.ts m + 6 * sp.Δ := hu.2.2.1
      have hts : sp.ts m < sp.ts u := by linarith [sp.toParams.hΔ]
      have := (AC.ts_lt_iff sp).mp hts
      omega
    · have hslot := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg r) (u : Int)).not.mp
        (not_le.mpr hru)
      have hm : sp.slot (tr.time r) = m := hs
      omega
  obtain ⟨z, i, e, hz, hib, ⟨ell, hc⟩, heu⟩ := hvote
  obtain ⟨D, hD, hDr, hOD⟩ := hext i hib z ell e hz hc (heu ▸ hmu)
  have he : D = Q := Simulation.projectedTrace_honest_blocks_root_injective
    S epochOf rho hn hv hcol hD hQ (hDr.trans (hun z i e hz ⟨ell, hc⟩ heu))
  have hOQ : Anc (tr.HonestBlocksAt H) O Q := he ▸ hOD
  refine ⟨hOQ, ?_⟩
  exact Generic.selected_high_of_ancestor_geometry
    (heldStoreGeometry S epochOf rho hn b hv hcol)
    (Simulation.projectedTrace_sourceCalls S epochOf rho hn H b)
    hrun ho hrb ht htb hk hy hQheld hOQ

end Consensus.Goldilocks.Dynasty
end
