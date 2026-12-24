module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderAnchor
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderLaterCasts
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderHeadLocal
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderFloors
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Read protection for a source read with the joint lines, using the reader's selected awake gate:
the gate's record covers the source and is transported to the read. -/
private theorem outage_read_point_of_selected_gate {r : (epbsSystem ep V).Run}
    {T b₀ b₁ t : Time} {x y : V} (clean : CleanRun r) (hfail : FaultyShort r)
    (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    (hx : ReadyRead ep r x T) (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t)
    (lines : OutageLines r (Fintype.card_pos_iff.mpr ⟨x⟩) T b₀ b₁ (confirmedRead r x T)) :
    RunExtends r (confirmedRead r x T) (confirmedRead r y t) := by
  have hv := clean.1
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
  let k := ((epbsSystem ep V).trace r).endCut t
  let a := confirmedRead r x T
  have hk : HonestCut r y k := honestCut_endCut hv hy.1 hy.2.2.1
  have genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a :=
    genesis_le_confirmed hv (honestCut_endCut hv hx.1 hx.2.2.1)
  have floors {i : Nat} (hi : i ≤ k) :=
    outage_reader_floors clean hfail genesis hk (lines.fast k hk.1) hi
  obtain ⟨s, hs, hst, -, -, haw⟩ := outage_reader_window hout hn ht hy
  have hrestore := (outage_restored_slot hout hn hs).2
  have hgate : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) :=
    fun u hu h => haw u hu (h.trans hst)
  obtain ⟨j, _, _, hjk, _, hev, _⟩ := regular_gate_logged hv s hst hy.2.1 hy.2.2.1 haw
  obtain ⟨e, ℓ, G⟩ := regular_gate_of_tick hv hev hgate
  have hj : HonestCut r y (j + 1) := honestCut_of_le hv hjk hk
  have hj' := honestCut_of_le hv hjk.le hk
  have later := outage_reader_later_of_dispatch clean hout post hy hrestore hev hn
    (fun _ _ _ hem hslot hid _ hw _ hready =>
      lines.holder_cast hem hslot.ge hid (fun _ => hw) hready) lines.cast
  change RunExtends r a (confirmedReadAtCut r y k)
  rcases outage_reader_gate_cover_of_lines clean hout post hn hs hj.2 G hgate (floors hjk.le)
      lines with hF | ⟨x', hx', hax'⟩
  · exact read_extends_of_cover hv hk (readCoversAt_iff.mpr (Or.inl
      (hF.trans (finalized_pending_runExtends hv clean.2 hjk.le hk))))
  obtain ⟨_, _, -, anchored, -⟩ := Family.frame_wellFormed_atCut r y j
  have hroot : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = a.root := by
    rcases hax'.cases_head with h | ⟨w, ⟨C, hC, hCr, -⟩, -⟩
    · obtain ⟨⟨B, hB, -, hBr, -⟩, -⟩ := (Confirmation.deepest_spec hx').1
      exact ⟨B, hB, hBr.trans (congrArg Node.root h).symm⟩
    · exact ⟨C, hC, hCr⟩
  have hFa : Extends (eraseFrame ℓ.frame) ⟨(eraseFrame ℓ.frame).F.root, .pending⟩ a := by
    rw [G.frame] at hroot ⊢
    exact anchored a hroot
  have hseed : Extends (eraseFrame ℓ.frame) a e.acPost.latestConfirmed := by
    rw [G.latestConfirmed]
    apply AC.regular_record_extends_of_cover hx' hax' hFa
      (outage_call_anchor_comparable clean hj G.log G.cut hFa
        fun l hl => lines.locks j hj'.1 y hj' l (G.preLocks ▸ hl))
    change ∀ l ∈ e.acPre.locks, (∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = l.target.root) →
      Extends (eraseFrame ℓ.frame) a l.target →
        Extends (eraseFrame ℓ.frame) a e.acPre.latestConfirmed
    rw [G.preLocks, G.preConfirmed, G.frame]
    exact recordCovers_atCut (r := r) (v := y) (k := j) (x := a)
  rcases recordTransport_compat hv clean.2 hev (hv.tick_awake _ _ (List.mem_of_getElem? hev))
    (localDuty_selected hv y) G.log G.cut G.frame hroot hseed hjk hk
    (fun p _ w hw => later j p w le_rfl hjk hw)
    (fun k' hg hk' p w hw => later k' p w hg.le hk' hw)
    (nodesComparable_iff.mpr (floors le_rfl)) with h | ⟨hFa', hrec⟩
  · exact read_extends_of_cover hv hk (readCoversAt_iff.mpr (Or.inl h))
  · exact read_extends_of_cover hv hk (readCoversAt_iff.mpr (Or.inr ⟨hFa', hrec,
      outageReaderHead_of_lines clean hfail hout post hx ht hy lines hFa'⟩))

/-- Discharge the source split before assembling the selected reader gate. The joint producer
is only invoked on the slotted branch; the two genesis-pending cases do not need it. -/
theorem outageReadPoint_of_joint
    (produce : ∀ {r : (epbsSystem ep V).Run} {T b₀ b₁ x},
      CleanRun r → FaultyShort r → OutagePolicy r T b₀ b₁ →
      ACServiceBefore r b₀ → PostStopService r b₁ → PrefixKernel r b₀ → ∀ {σ : Nat} {P : Node},
      OriginBy r b₀ σ P → 4 * r.1.ΔAC * σ ≤ T → RunExtends r (confirmedRead r x T) P →
      OutageLines r (Fintype.card_pos_iff.mpr ⟨x⟩) T b₀ b₁ (confirmedRead r x T)) :
    AnyRule.OutageReadPoint ep V := by
  refine ⟨fun r T b₀ b₁ clean hfail hout pre post x hx t ht y hy => ?_⟩
  have hk := honestCut_endCut clean.1 hy.1 hy.2.2.1
  have hb : b₀ ≤ r.2.horizon := by
    have := hy.2.1
    have := hout.1.2.2.1
    have := r.1.ΔAC_pos
    linarith
  obtain ⟨kernel, eq | below | ⟨σ, P, origin, sourceStart, below⟩⟩ :=
    outage_reader_source clean hfail hout hb pre hx
  · rw [eq]
    exact genesis_le_confirmed clean.1 hk
  · exact below.trans (genesis_le_confirmed clean.1 hk)
  · exact outage_read_point_of_selected_gate clean hfail hout post hx ht hy
      (produce clean hfail hout pre post kernel origin sourceStart below)

end Consensus.EpbsGoldilocks.Correct

end
