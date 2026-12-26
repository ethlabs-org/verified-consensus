module
public import ConsensusLeanTest.Layers.Slots.TodayBlocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Regimes.Inclusion
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Forwarding
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A leader proposes, today

`todayProposes`, the proof of `TodayProposes`. A validator that is selected to propose in a slot,
and is ready when the slot starts, has been awake since the slot before began, so it has joined
(`joined_awake`). Its node ticks at the start of the slot. The tick asks for a proposal, gets one
because the node has joined, builds the block and gives it to its own store, which accepts it.
The node releases its wrapper around every block that it accepts, in the same event, and the
engine reads that wrapper (`forwardAtAcceptance_at`): this is the proposal. -/

namespace Consensus.Layers.Slots

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

/-- **Today's leaders propose** (`TodayProposes`). -/
theorem todayProposes : TodayProposes := by
  intro V _ _ E S rho c W η hs hf hcoll h4 s hs0 hh p hp hready
  have hv : rho.ExecutionValid := ⟨hs, hf⟩
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨p⟩
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hnc := noCollRun_simTraceAt S rho hn hs hcoll
  have hΔ := (S.params (pubOf E) hn).toParams.hΔ
  have hΔs : (S.params (pubOf E) hn).Δ = E.ΔAC := rfl
  have hcc : (today S rho c W η).catchUp = c := rfl
  have ht0 := ts_eq_time S rho c W η hn s
  rw [← ht0] at hh hready
  have hts0 : 0 ≤ (S.params (pubOf E) hn).ts s := by
    simp only [AC.ACParams.ts]
    positivity
  have hslot : (S.params (pubOf E) hn).toParams.slotOf ((S.params (pubOf E) hn).ts s) = s :=
    AC.slot_of_mem _ s le_rfl (by
      simp only [AC.ACParams.ts]
      push_cast
      linarith)
  have hpub : (S.params (pubOf E) hn).toParams.IsPublic ((S.params (pubOf E) hn).ts s) :=
    ⟨4 * s, by simp only [AC.ACParams.ts]; ring⟩
  have hts : (S.params (pubOf E) hn).ts ((s : Int) - 1) =
      (S.params (pubOf E) hn).ts s - 4 * (S.params (pubOf E) hn).Δ := by
    simp only [AC.ACParams.ts]
    ring
  obtain ⟨d, hdd⟩ : ∃ d, d = (S.params (pubOf E) hn).ts s := ⟨_, rfl⟩
  rw [← hdd] at hh hready hts0 hslot hpub hts
  have hx : p ∉ rho.faultyAt d := hready.1
  have hy := mem_honest S rho hx
  have hkey : rho.key (rho.ownKey p) = p := rho.key.apply_symm_apply p
  have haw : ∀ u, 0 ≤ u → d - 4 * E.ΔAC ≤ u → u ≤ d → E.awake p u = true := fun u h0 h1 h2 =>
    hready.2 u (max_le h0 (by rw [hcc]; linarith)) h2
  have hprop : runProposer S rho hn s = rho.ownKey p :=
    (Finset.mem_singleton.1 (selValid_proposer S rho hn hv.selValid s ▸ hp)).symm
  have hpref := hrun.upTo hts0
  have hawake : (simTrace S rho hn).awake (rho.ownKey p) d :=
    (simTrace_awake_iff S rho hn _ _).2 ((awakeAt_iff S rho hn _ _).2
      ⟨by rw [hkey]; exact haw _ hts0 (by linarith) le_rfl, hts0, hh⟩)
  obtain ⟨j, x, fgDue, hg⟩ := hpref.tick_of_awake _ hy d hts0 hpub
    ((Trace.upTo_awake _ _ _).2 ⟨simTraceAt_eq S rho hn ▸ hawake, le_rfl⟩)
  have hP : Node.Proposes (runProposer S rho hn) (rho.ownKey p) d :=
    ⟨by rw [hslot]; exact hs0, by
      rw [hslot, (S.params (pubOf E) hn).slotTime_eq, hdd]
      simp only [AC.ACParams.ts], (congrArg (runProposer S rho hn) hslot).trans hprop⟩
  -- the node has joined before the tick, and the tick keeps that
  have hj : AC.joined (S.params (pubOf E) hn)
      (((simTraceAt S rho hn).upTo d).state (rho.ownKey p) j).ac d := by
    rw [← Compose.projAC_state hpref.toLocalRun hy j, RunTrace.upTo_projAC]
    refine joined_awake S rho hn hv hcoll hts0 hx (fun u h0 h1 h2 => haw u h0 ?_ h2) j
    have hsl : (S.params (pubOf E) hn).slot d = s := hslot
    rw [hsl, hts, hΔs] at h1
    exact h1
  have hj' : AC.joined (S.params (pubOf E) hn)
      (Node.tickStep (runProposer S rho hn) (digestOf S rho) (rho.ownKey p)
        (((simTraceAt S rho hn).upTo d).state (rho.ownKey p) j) d x .acTick).1.ac d := by
    change AC.joined (S.params (pubOf E) hn) ((goldilocksNode (S.params (pubOf E) hn)).step
      (rho.ownKey p) (((simTraceAt S rho hn).upTo d).state (rho.ownKey p) j).ac
      (Node.frame (((simTraceAt S rho hn).upTo d).state (rho.ownKey p) j)) d .tick).1 d
    unfold AC.joined at hj ⊢
    rw [AC.step_restartTime (sp := S.params (pubOf E) hn) (rho.ownKey p) _ _ _ .tick (by simp)]
    exact hj
  obtain ⟨⟨dh, pay⟩, hr⟩ := Option.ne_none_iff_exists'.1
    (show (Node.acProposal (Node.tickStep (runProposer S rho hn) (digestOf S rho) (rho.ownKey p)
      (((simTraceAt S rho hn).upTo d).state (rho.ownKey p) j) d x .acTick).1 d).2.2 ≠ none from
      mt AC.acProposal_none_iff.mp (not_not.2 hj'))
  obtain ⟨hacc, ht₂⟩ := Healing.own_block_accepted hpref.toLocalRun
    (Compose.requirements_from _ (hpref.vstart (rho.ownKey p))) hpref.genesis_root_ok (hnc.upTo d)
    hy hg hP hr
  obtain ⟨B, hB⟩ : ∃ B : Blk (S.params (pubOf E) hn), B = Node.mkBlock (digestOf S rho)
      (rho.ownKey p) (Node.acProposal (Node.tickStep (runProposer S rho hn) (digestOf S rho)
        (rho.ownKey p) (((simTraceAt S rho hn).upTo d).state (rho.ownKey p) j) d x .acTick).1
        d).1.fg d x dh.head pay := ⟨_, rfl⟩
  rw [← hB] at hacc
  have hBs : B.slot = s := by
    rw [hB]
    exact hslot
  have ht2 : (simTraceAt S rho hn).time (j + 2) = d := ht₂
  -- the wrapper leaves in the event of the acceptance, and the engine reads it
  obtain ⟨r, par, hact, hor, -, -, htime, -, hdec⟩ :=
    (forwardAtAcceptanceAt_iff S rho hn _ _ _).1
      (Obligations.Growing.forwardAtAcceptance_at S rho hn hv) _ (j + 2) B
      (by rw [ht2]; exact hy) ((RunTrace.upTo_acceptAt _).mp hacc).2
  have hsend := (publisherExecution S rho).actual_event r hact
  rw [hor, htime, hkey, ht2] at hsend
  rw [ht2] at hdec
  have hrel : rho.releases p r.object d :=
    ⟨r.event, hsend, (publisherExecution S rho).actual_release r hact⟩
  rw [hdd, ht0] at hrel hx
  exact ⟨r.object, hp, hx, hrel, hn, d, par, B, hBs, hdec⟩

end Consensus.Layers.Slots
end
