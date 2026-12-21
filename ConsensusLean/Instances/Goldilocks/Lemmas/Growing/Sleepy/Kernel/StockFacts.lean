module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Facts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Growing.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.TargetProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SelectedEvents
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignedRows

public section

/-! # Stock producer of the shared sleepy base facts -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

/-- The stock adapters need only the existing run, collision and cache budget
premises, without the sleepy invariant or any arming conclusion. The cache rows are target votes
(`TargetProvenance.cache_target_quorum`), not progress rows. -/
theorem stock_facts {sp : ACParams} [sp.toParams.fg.StockRule] {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}
    (run : Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    (budget : ∀ d, 0 ≤ d → d ≤ b → 2 * (H d)ᶜ.ncard < sp.n) :
    Facts (OnBlockLaw.stock sp.toParams (Payload sp.n)) (tr.stockLabels proposer dg)
      b proposer dg H tr ini := by
  refine ⟨run, stock_eventPairing,
    stock_tickCalendar, stock_selectedEventLaws run,
    goldilocks_ac_projection_from run hnc, honest_blocks_coherent run hnc,
    stock_geometry run hnc b, (fun d hd => stock_attestSources (run.upTo hd).toLocalRun), ?_⟩
  intro y i t d ht hi hy htd hdb X hX
  rcases Store.TargetProvenance.cache_target_quorum
      (Healing.Growing.fg_reachable_at run ht hi hy) X hX with
      hg | ⟨Q, hQ, hv⟩
  · exact Or.inl hg
  have honest : ∃ v ∈ Q, v ∈ H d := by
    by_contra hn
    have hsub : (Q : Set (Fin sp.n)) ⊆ (H d)ᶜ := fun v hv hh => hn ⟨v, hv, hh⟩
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hc
    have hbudget := budget d (ht.trans htd) hdb
    have hq : sp.toParams.fg.q = (2 * sp.n + 2) / 3 := rfl
    omega
  obtain ⟨v, hvQ, hvH⟩ := honest
  obtain ⟨Z, hZ, a, ha, hav, haT, -⟩ := hv v hvQ
  exact Or.inr ⟨v, hvH, Z, hZ, a, ha, hav, haT⟩

/-- Stock: fewer than half of the validators faulty gives `FaultyFail`. -/
theorem faultyFail_of_two {sp : ACParams} [sp.toParams.fg.StockRule] {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}
    (run : Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (budget : ∀ d, 0 ≤ d → d ≤ b → 2 * (H d)ᶜ.ncard < sp.n) : FaultyFail tr H b := by
  refine faultyFail_of_card run.time_nonneg fun t h0 hb => ?_
  have h := budget t h0 hb
  change _ < (2 * sp.n + 2) / 3
  omega

section AnyRule

variable {sp : ACParams} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}

/-- The FG projection of a Goldilocks run is an FG local run. -/
private theorem fg_run (run : Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) :
    Goldilocks.Growing.FGLocalRun (goldilocksNode sp).genesisPayload H (tr.HonestBlocksAt H)
      tr.projFG :=
  fg_projection sp.toParams (goldilocksNode sp) dg H (fun v : AC.Vote sp.n => v.val) tr proposer
    (fun y => requirements_from sp (run.vstart y)) run.genesis_root_ok run.toLocalRun hnc

/-- **The suppliers of the sleepy kernels for any quorum rule**, from `FaultyFail`. -/
theorem historical_facts (run : Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (h : FaultyFail tr H b) :
    HistoricalFacts (OnBlockLaw.stock sp.toParams (Payload sp.n)) (tr.stockLabels proposer dg)
      b proposer dg H tr ini := by
  refine ⟨run, stock_eventPairing, stock_tickCalendar, stock_selectedEventLaws run,
    goldilocks_ac_projection_from run hnc, honest_blocks_coherent run hnc,
    stock_geometry run hnc b, (fun d hd => stock_attestSources (run.upTo hd).toLocalRun), ?_⟩
  intro y i t ht htb hi hy X hX
  rcases h.cache_row (fg_run run hnc)
      (Goldilocks.Growing.LocalRun.storesFG run.toLocalRun) ht htb hi hy X hX with
    hg | ⟨W, -, hrow⟩
  · exact Or.inl hg
  · obtain ⟨Z, hZ, -, a, ha, ⟨haT, -⟩, hs⟩ := RunTrace.signedRow_iff.1 hrow
    exact Or.inr ⟨Z, hZ, a, ha, haT, hs⟩

/-- A held chain has left the height of `E` with a row that names the entry of `E`, signed while
honest. -/
theorem left_rows (run : Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (h : FaultyFail tr H b) {y : Fin sp.n} {i : Nat} {t : Time}
    (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    ∀ E ∈ (tr.state y i).fg.tree, ∀ W ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc E W →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h →
      ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
        (∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j)) ∧
          a.T = ((tr.state y i).fg.σ E.root).Th := by
  intro E hE W hW hEW hlt
  obtain ⟨Z, hZ, -, a, ha, ⟨-, haT⟩, hs⟩ := RunTrace.signedRow_iff.1
    (h.left_row (fg_run run hnc) (Goldilocks.Growing.LocalRun.storesFG run.toLocalRun) ht htb
      hi hy hE hW hEW hlt)
  exact ⟨Z, hZ, a, ha, hs, haT⟩

end AnyRule

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
