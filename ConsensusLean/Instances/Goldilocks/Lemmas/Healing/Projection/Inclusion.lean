module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Order
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick

public section

/-! # Goldilocks Healing: the AC projection of a run

The AC projection of a Goldilocks run is a driven AC trace (clause (a) from the FG's acceptance
tests, C0.5 (b), read on the projection's frames, `Compose.GoldilocksACProjection`; clause (b)
from C0.4 and C0.3: the tick's cuts, and the own block accepted at once), and `Healthy(g)` and
`Catch(2Δ)` read on it (from `GST(g)` over the run, read directly: its message clause and
acceptance relay, each FG acceptance followed by its `ac_on_block` at the next cut; and the run's
`Catch`, with `Σ.F` monotone), inside the honest blocks of the run
(`Compose.GoldilocksACProjection`). The run facts are in `Healing/Projection/Run`. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State} {g ΔF : Time}

/-- **The proposal of an honest proposer's tick is its honest proposal** in the AC projection:
the `ac_proposal` cut after the tick's `ac_on_tick` returns the payload, and the own block is
accepted at once (C0.3), at `t_s`. -/
private theorem honest_proposal_of_tick {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    (hroot : (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload).RootOk dg)
    {p : Fin sp.n} (hp : p ∈ H) {j : Nat} {t : Time} {x : Nat} {fgDue : Bool}
    (hg : tr.GroupAt proposer dg p j t (.tick x fgDue))
    (hP : Node.Proposes proposer p t) {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n}
    (hr : (Node.acProposal (Node.tickStep proposer dg p (tr.state p j) t x .acTick).1 t).2.2 =
      some (d, pay)) :
    AC.HonestProposal tr.projAC p (sp.slot t)
      (Node.mkBlock dg p (tr.state p j).fg t x d.head pay) := by
  have h := hrun.toLocalRun
  obtain ⟨hc1, ht1, hst1⟩ := tick_proposal_call h hp hg hP
  obtain ⟨hacc, ht2⟩ := own_block_accepted h (Compose.requirements_from sp (hrun.vstart p)) hroot
    hnc hp hg hP hr
  obtain ⟨hacc3, ht3, -⟩ := ac_block_after h hp hacc
  have hts : t = sp.ts (sp.slot t) := hP.2.1.trans (sp.slotTime_eq _)
  refine ⟨j + 1,
    ⟨.proposal, Node.frame (Node.tickStep proposer dg p (tr.state p j) t x .acTick).1, []⟩,
    d, pay, Compose.projAC_callAt.2 hc1, rfl, ?_, ht1.trans hts, rfl, rfl, rfl, rfl, j + 3,
    by omega, hacc3, ht3.trans (ht2.trans hts)⟩
  have ht1' : tr.projAC.time (j + 1) = t := ht1
  rw [Compose.projAC_state h hp, hst1, ht1']
  exact hr

/-- An AC call of a tick's time, not a restart, that is not after the tick's `q`-th cut is one of
the tick's cuts up to `q`: only restarts precede a tick at its time. -/
private theorem tick_cut_of_le (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i j q x : Nat} {t : Time} {fgDue : Bool}
    {ℓ : ACLabel (goldilocksNode sp)} {c : Cut (goldilocksNode sp)}
    (hg : tr.GroupAt proposer dg y j t (.tick x fgDue))
    (hq : (Node.exec proposer dg y (tr.state y j) t (.tick x fgDue)).2[q]? = some c)
    (hc : tr.CallAt y i (.ac ℓ)) (ht : tr.time i = t) (hnr : ℓ.call ≠ .restart)
    (hle : i ≤ j + q) :
    ∃ q' ≤ q, (Node.exec proposer dg y (tr.state y j) t (.tick x fgDue)).2[q']? =
      some (.ac ℓ) := by
  have hji : j ≤ i := by
    by_contra hlt
    obtain ⟨ℓ', he, hr⟩ := Compose.before_tick hrun.toLocalRun hy ⟨x, fgDue, hg⟩ hc (by omega) ht
    cases he
    exact hnr hr
  have hlen := (List.getElem?_eq_some_iff.1 hq).1
  have hl := (hg.2.1 (i - j) (by omega)).2.2.2.2
  rw [Nat.add_sub_cancel' hji, hc.2] at hl
  exact ⟨i - j, by omega, List.getElem?_eq_some_iff.2 ⟨_, (Option.some.inj hl).symm⟩⟩

/-- The AC projection of a Goldilocks run is driven (H.2 (run): clause (a) from the FG's
acceptance tests, clause (b) from C0.4). -/
theorem projection_driven_of_run {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    (hroot : (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload).RootOk dg) :
    AC.Driven proposer tr.projAC H := by
  have h := hrun.toLocalRun
  have hac := Compose.goldilocks_ac_projection_from hrun hnc
  have hr := hac.localRun
  have blocks : ∀ y ∈ H, ∀ i B, tr.projAC.AcceptAt y i B → B.root ≠ sp.genesisRoot →
      B.proposer = proposer B.slot ∧ B.slot ≤ sp.slot (tr.projAC.time i) ∧
      ∃ Pb : AC.Blk sp.n (List (FG.Att sp.n)), B.parent = some Pb.root ∧ Pb.slot < B.slot ∧
        (Pb.root = sp.genesisRoot ∨ ∃ k < i, tr.projAC.AcceptAt y k Pb) := by
    intro y hy i B ha hB
    obtain ⟨ℓ, hc, hcall⟩ := ha
    obtain ⟨Φ, hok, hΦU, hprev⟩ : ∃ Φ, (goldilocksNode sp).CallOK (tr.HonestBlocks H) Φ
        (tr.projAC.time i) ℓ.call ℓ.frame ∧ Φ.tree ⊆ tr.HonestBlocks H ∧
        ∀ X ∈ Φ.tree, X.root = sp.genesisRoot ∨ ∃ k < i, tr.projAC.AcceptAt y k X := by
      rcases hr.frameLaw y hy i ℓ hc with
        ⟨-, Φ₀, ⟨htree, hroot₀, -⟩, hin, hok⟩ | ⟨j, ℓ', hj, hc', -, hok⟩
      · refine ⟨Φ₀, hok, hin.2, fun X hX => ?_⟩
        rw [htree, Set.mem_singleton_iff] at hX
        subst hX
        exact Or.inl hroot₀
      · exact ⟨ℓ'.frame, hok, (AC.frameIn_of_callAt hr hy hc').2, fun X hX =>
          (AC.frame_accepted hr hy j hc' X hX).imp_right fun ⟨k, hk, h⟩ => ⟨k, by omega, h⟩⟩
    obtain ⟨⟨-, hΦ'U⟩, hm⟩ := hok
    rw [hcall] at hm
    obtain ⟨hs, -, hslot⟩ := hm
    have hBt : B ∈ ℓ.frame.tree := by rw [hs.tree_eq]; exact ⟨Set.mem_insert _ _, hs.F'_anc_B⟩
    obtain ⟨Pb, hPb, hpar⟩ := hs.parent_mem
    exact ⟨hac.honest.proposer B ⟨y, hy, i, ℓ, hc, hBt⟩ hB, hslot, Pb, hpar,
      hr.coherent.2 Pb (hΦU hPb) B (hΦ'U hBt) hpar, hprev Pb hPb⟩
  refine ⟨blocks, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) a block of an honest proposer's slot is its proposal
    intro y hy i B ha hB hpH
    have hprop := (blocks y hy i B ha hB).1
    obtain ⟨k, rfl, hk, -⟩ := fg_accept_before h hy ha
    obtain ⟨j', -, ⟨acc, ho⟩, hpos⟩ := h.block_unforgeable y hy k B ⟨true, hk⟩ (hprop ▸ hpH)
    generalize hpB : B.proposer = p at ho hpos
    have hp : p ∈ H := hpB ▸ hprop ▸ hpH
    rcases Compose.blockCall_cases h hp ho with hd | ⟨j, x, fgDue, rfl, hg, hP, d, pay, hr', rfl, -⟩
    · exact absurd (by simpa using (hd.2.1 0 (List.length_pos_iff.2 hd.1)).2.2.2.1) hpos
    have hps : proposer (sp.slot (tr.time (j + 2))) = p := hP.2.2
    change AC.HonestProposal tr.projAC (proposer (sp.slot (tr.time (j + 2))))
      (sp.slot (tr.time (j + 2))) _
    rw [hps]
    exact honest_proposal_of_tick hrun hnc hroot hp hg hP hr'
  · -- (b) the tick at every public time
    intro y hy t ht hpub haw
    obtain ⟨j, x, fgDue, hg⟩ := h.tick_of_awake y hy t ht hpub haw
    obtain ⟨hc, htj⟩ := tick_first_cut hg
    exact ⟨j, ⟨.tick, Node.frame (tr.state y j), _⟩, Compose.projAC_callAt.2 hc, rfl, htj⟩
  · -- (b) the proposal at `t_s`
    intro s hs p hp hps haw _
    have hΔ := sp.toParams.hΔ
    have hts0 : 0 ≤ sp.ts s := by unfold ACParams.ts; positivity
    have hpub : sp.toParams.IsPublic (sp.ts s) := ⟨4 * (s : Int), by unfold ACParams.ts; ring⟩
    obtain ⟨j, x, fgDue, hg⟩ := h.tick_of_awake p hp _ hts0 hpub haw
    have hslot : sp.toParams.slotOf (sp.ts s) = s :=
      AC.slot_of_mem sp s le_rfl ((AC.ts_lt_iff sp).2 (by omega))
    have hP : Node.Proposes proposer p (sp.ts s) :=
      ⟨by rw [hslot]; exact hs, by rw [hslot, sp.slotTime_eq]; rfl, by rw [hslot, hps]⟩
    obtain ⟨hc1, ht1, hst1⟩ := tick_proposal_call h hp hg hP
    refine ⟨j + 1, ⟨.proposal, Node.frame (Node.tickStep proposer dg p (tr.state p j) (sp.ts s)
      x .acTick).1, []⟩, Compose.projAC_callAt.2 hc1, rfl, ht1, ?_⟩
    rintro ⟨pay, -, -, d, hd⟩
    have ht1' : tr.projAC.time (j + 1) = sp.ts s := ht1
    rw [Compose.projAC_state h hp, hst1, ht1'] at hd
    have := honest_proposal_of_tick hrun hnc hroot hp hg hP hd
    rw [show sp.slot (sp.ts s) = s from hslot] at this
    exact ⟨_, this⟩
  · -- (b) no object of a public time before its tick
    rintro y hy i j ℓ ℓ' hci hcj htick htime ⟨m, hm⟩
    obtain ⟨jj, ej, qj, hgj, rfl, hqj⟩ := Compose.call_in_group h hy (Compose.projAC_callAt.1 hcj)
    obtain ⟨x, fgDue, rfl⟩ := (exec_ac_call _ _ _ _ (List.mem_of_getElem? hqj)).1 htick
    by_contra hle
    obtain ⟨q, -, hq⟩ := tick_cut_of_le hrun hy hgj hqj (Compose.projAC_callAt.1 hci) htime
      (by simp [hm]) (not_lt.1 hle)
    cases (exec_ac_call _ _ _ _ (List.mem_of_getElem? hq)).2 m hm
  · -- (b) no object of the proposal's time before the proposal
    rintro y hy i j ℓ ℓ' hci hcj hprop htime hobj
    obtain ⟨jj, ej, qj, hgj, rfl, hqj⟩ := Compose.call_in_group h hy (Compose.projAC_callAt.1 hcj)
    obtain ⟨x, fgDue, rfl⟩ := Compose.exec_ac_proposal _ _ _ _ (List.mem_of_getElem? hqj) hprop
    have hqj1 : qj = 1 := (Compose.onTick_ac_index _ _ _ _ _ hqj).1 hprop
    by_contra hle
    obtain ⟨q, hq1, hq⟩ := tick_cut_of_le hrun hy hgj hqj (Compose.projAC_callAt.1 hci) htime
      (by rcases hobj with ⟨m, hm⟩ | ⟨B, hB⟩ <;> simp [*]) (not_lt.1 hle)
    rcases hobj with ⟨m, hm⟩ | ⟨B, hB⟩
    · cases (exec_ac_call _ _ _ _ (List.mem_of_getElem? hq)).2 m hm
    · exact (Compose.onTick_ac_index _ _ _ _ _ hq).2 (by omega) B hB

end Consensus.Goldilocks.Healing

end
