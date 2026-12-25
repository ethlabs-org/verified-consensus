module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineOlderEvents
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastRoot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The proposal is in a Sleepy deadline cast frame

The Sleepy supplier of `DeadlineCastMem`, as the healthy `proposal_mem_cast_frame` with the pre-stop
service in place of `NetService`. The cast's finalized block is below the proposal
(`deadline_cast_floor_sleepy`): it is comparable with it (`castRoot_comparable`, given the earlier
events compatible, `deadline_events_compatible`), and not strictly above it, since the post-event
finalized block is not past the proposal (`floorNotPast_of_run`). The proposer's acceptance reaches
the caster by the deadline, its last restart being before the slot (`head_cast_restarts`), so the
proposal is in the call store, and above its finalized block it is in the cast frame. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **The proposal is in an honest deadline cast frame of its slot**, in a Sleepy run, when every
event before the cast is compatible with it. -/
theorem deadline_cast_mem_sleepy (hrun : SleepyFrom r s₀)
    (hsvc : ACService r s₀.gst r.2.horizon)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hslot : s₀.slot < B.slot)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh' : q.emittedHead = some h) (hsl : h.slot = B.slot)
    (ht : q.time = slotStart r B.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hP : ∀ x, EventFrom r s₀ j x → CompatibleNodes r x ⟨B.root, .pending⟩) :
    B ∈ q.frame.tree := by
  have hv := hrun.clean.1
  have hnc := hrun.clean.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hpos := Proposed.slot_pos hB
  have hHP : HonestProposal r i B := by
    refine ⟨hB, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
    rw [← proposed_time hB]
    exact hhold
  have hit : evtTime r i = 4 * r.1.ΔAC * B.slot := proposed_time hB
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1).1
  have hPcut : HonestCut r (r.2.key B.proposer) (i + 1) :=
    ⟨hil, fun hf => hhold (r.2.faultyAt_mono
      (show evtTime r i ≤ evtTime r i + r.1.ΔAC by linarith) hf)⟩
  have hBi := proposal_held_after hv hnc hHP hpos
  have hBh := honestBlocks_of_cut hv hPcut hBi
  -- the cast event and its call store
  obtain ⟨p, e, ℓ, hpe, -, -, hf⟩ := cast_call_store hv hq hh'
  have hp := (List.getElem?_eq_some_iff.mp hpe).1
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh'
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hjt : evtTime r j = q.time := (evtTime_of_getElem hev).trans het
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hvh : r.2.point.HonestAt y (r.2.cutTime (j + 1)) := hjy
  have hjB : evtTime r j = 4 * r.1.ΔAC * B.slot + r.1.ΔAC := by rw [hjt, ht]; rfl
  -- the cast frame's finalized block is below the proposal
  have hcmp := castRoot_comparable hrun hjl hvh hq hh' hP
  set st := fgBeforeCall r y j p with hst
  have hsubH := fgBeforeCall_honestBlocks hv (p := p) (isCall_of_log_index hp).1 hjy
  have hreach := reachable_fgBeforeCall (r := r) y j p
  have hFst : st.F ∈ st.tree := (Goldilocks.Store.cache_invariants _ _ _ st hreach).1
  have hFh : st.F ∈ HonestBlocks r := hsubH hFst
  have hFr : q.frame.F.root = st.F.root := by rw [hf]; rfl
  rw [hFr] at hcmp
  have hLsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hjl) hvh
  have hFpost : Goldilocks.Anc (HonestBlocks r) st.F (Reads.atCut r y (j + 1)).node.fg.F :=
    (fgBeforeCall_F_anc (r := r) y p (Nat.lt_succ_self j)).2.mono hLsub
  have hfloor : Goldilocks.Anc (HonestBlocks r) st.F B := by
    rcases nodesComparable_iff.mp hcmp with h1 | h1
    · exact honest_anc_of_runExtends' hv hnc hFh hBh h1
    · have hBF := honest_anc_of_runExtends' hv hnc hBh hFh h1
      have hnext : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
        simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have heq := (floorNotPast_iff.mp (floorNotPast_of_run hv hnc B)) y (j + 1)
        (Nat.succ_le_of_lt hjl) hvh (by
          change evtTime r j ≤ _
          rw [hjt, ht, hnext]
          linarith) (hBF.trans hFpost)
      rw [← heq]
      exact hFpost
  -- the proposer's acceptance reaches the caster before the cast call
  have hacc := (proposal_own_accept hv hnc hHP hpos).1
  have hx : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := fun hf' =>
    hhold (r.2.point.faultyAt_mono (by linarith) hf')
  have hgi : s₀.gst ≤ evtTime r i := by
    rw [hit]; exact hrun.start.gst.trans (slotStart_le hslot.le)
  have hrs : ∀ k ≤ j, RestartAt r y k → evtTime r k ≤ evtTime r i := by
    intro k hk hR
    refine (head_cast_restarts hv hq hh' k hk hR).trans ?_
    rw [hit, hsl]
    have : ((B.slot - 1 : Nat) : Time) ≤ (B.slot : Time) := by exact_mod_cast Nat.sub_le _ _
    nlinarith
  have hdl (k) (hk : k ≤ j) : deadline r y k (max (evtTime r i) s₀.gst) r.1.ΔAC ≤ evtTime r j := by
    rw [max_eq_left hgi]
    have h1 := Family.deadline_le (r := r) (y := y) (k := k) (τ := evtTime r i)
      (δ := r.1.ΔAC) (S := evtTime r i) (fun l hl hR => hrs l (hl.trans hk) hR)
    rw [max_self] at h1
    rw [hjB, ← hit]
    exact h1
  have hjh : evtTime r j ≤ r.2.horizon := hlaws.cutTime_le_horizon (j + 1) hjl
  obtain ⟨k, p', e', hearl, he', hcut', hlt⟩ := hsvc.relay _ i B hx hacc y j p hjy hp
    ((hdl j le_rfl).trans hjh) (hdl j le_rfl) hfloor
  have hkj : k ≤ j := by rcases hearl with h1 | ⟨h1, -⟩ <;> omega
  have hk : k < j := lt_of_le_of_ne hkj (by
    rintro rfl
    exact absurd (hlt.trans_le (hdl k le_rfl)) (lt_irrefl _))
  have hAy : AcceptAt r y k B := ⟨by omega, e', List.mem_of_getElem? he', hcut'⟩
  have hBst : B ∈ st.tree :=
    (fgBeforeCall_tree_bounds (r := r) y j p).1
      (held_atCut_mono y (Nat.succ_le_of_lt hk) (Family.accept_tree hv hAy))
  -- above the finalized block, the stored proposal is in the cast frame
  have hcoh := honestBlocks_coherent hrun.clean
  have hBF : st.Anc st.F B :=
    ProtocolBlocks.anc_of_anc_universe hreach hcoh hsubH hfloor hBst
  have hErase : eraseBlock B = B := by
    have hpost := (fgBeforeCall_tree_bounds (r := r) y j p).2 hBst
    have hst' := Family.store_header_retained r y (j + 1) B
    have hcv := (Family.covered_atCut r y (j + 1)).erase
    obtain ⟨⟨B', u⟩, hBu, hB'⟩ := List.mem_map.mp (hst'.mp hpost)
    change B' = B at hB'
    subst hB'
    have hm : ((eraseState (Reads.atCut r y (j + 1)).node.ac).blocks).map Prod.fst =
        (Reads.atCut r y (j + 1)).node.ac.blocks.map Prod.fst := by rw [hcv]
    change ((Reads.atCut r y (j + 1)).node.ac.blocks.map (Prod.map eraseBlock id)).map
      Prod.fst = _ at hm
    rw [List.map_map] at hm
    exact (List.map_eq_map_iff.mp hm) _ hBu
  rw [hf]
  exact ⟨B, ⟨hBst, hBF⟩, hErase⟩

variable (ep V) in
/-- **The events before a deadline cast of a held proposal's slot are compatible with it**, when
the earlier honest casts of the slot target it (`deadline_events_compatible`'s statement). -/
def DeadlineEventsCompatible : Prop :=
  ∀ (r : (epbsSystem ep V).Run) (st : Start), SleepyFrom r st → ACService r st.gst r.2.horizon →
    ∀ {i : Nat} {C : Beacon (Fintype.card V)}, Proposed ep r i C → st.slot < C.slot →
    ReadyRead ep r (r.2.key C.proposer) (evtTime r i) →
    r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i + r.1.ΔAC) →
    ∀ {j : Nat}, j < r.2.events.length → evtTime r j ≤ 4 * r.1.ΔAC * C.slot + r.1.ΔAC →
    (∀ a ja, EmittedAt r a ja → a.slot = C.slot → ja < j → a.target = ⟨C.root, .pending⟩) →
    ∀ x, EventFrom r st j x → CompatibleNodes r x ⟨C.root, .pending⟩

theorem deadlineEventsCompatible_iff : DeadlineEventsCompatible ep V ↔
  ∀ (r : (epbsSystem ep V).Run) (st : Start), SleepyFrom r st → ACService r st.gst r.2.horizon →
    ∀ {i : Nat} {C : Beacon (Fintype.card V)}, Proposed ep r i C → st.slot < C.slot →
    ReadyRead ep r (r.2.key C.proposer) (evtTime r i) →
    r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i + r.1.ΔAC) →
    ∀ {j : Nat}, j < r.2.events.length → evtTime r j ≤ 4 * r.1.ΔAC * C.slot + r.1.ΔAC →
    (∀ a ja, EmittedAt r a ja → a.slot = C.slot → ja < j → a.target = ⟨C.root, .pending⟩) →
    ∀ x, EventFrom r st j x → CompatibleNodes r x ⟨C.root, .pending⟩ := Iff.rfl

/-- **The Sleepy supplier of `DeadlineCastMem`, from the earlier events' compatibility.** -/
theorem deadlineCastMem_sleepy_of_compatible (hP : DeadlineEventsCompatible ep V) :
    SleepyDeadlineFamily ep V DeadlineCastMem := by
  refine sleepyDeadlineFamily_iff.mpr fun r st hrun hsvc i B hB hslot hready hhold => ?_
  refine deadlineCastMem_iff.mpr fun y j q h hq hh hsl ht hy hc => ?_
  have hv := hrun.1.1
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
  have hjB : evtTime r j ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC := by
    rw [(evtTime_of_getElem hev).trans het, ht]; rfl
  exact deadline_cast_mem_sleepy hrun hsvc hB hslot hready hhold hq hh hsl ht hy
    (deadlineEventsCompatible_iff.mp hP r st hrun hsvc hB hslot hready hhold
      (List.getElem?_eq_some_iff.mp hev).1 hjB hc)

/-- **The earlier events of every Sleepy deadline cast are compatible with its proposal**
(`deadline_events_compatible`). -/
theorem deadlineEventsCompatible_sleepy : DeadlineEventsCompatible ep V :=
  fun _ _ hrun hsvc _ _ hB hslot hready hhold _ hjl hj hc =>
    deadline_events_compatible hrun hsvc hB hslot hready hhold hjl hj hc

end Consensus.EpbsGoldilocks

end
