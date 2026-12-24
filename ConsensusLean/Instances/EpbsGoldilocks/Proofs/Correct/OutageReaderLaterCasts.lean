module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderRegular
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot

/-! # The outage reader: later confirmations

Every confirmation a post-recovery reader `y` makes at or after its regular gate `j` (the tick at
`4Δs + 6Δ`, with `s` a restored slot) is comparable with the source read `a`. Each supporting HEAD
is a restored cast by a signer retained ready at the confirmation's own event time `d` (never the
read time), and is dispatched by slot: a cast of the first restored slot `j₁` uses
`OutageFirstRestoredCast` (its arming lookback from `first_restored_cast_arming_lookback`, since `d`
is at most the first restored gate, and the holder and live-fast lines up to the gate cut, which
precedes the cast); a cast of a later slot uses the post-window carry. Both contracts enter
instantiated at the run and source read.

* A raw regular result (even one vetoed by `y`) comes from a tally of a slot `q.slot ≥ s`, since
  its phase time is the event time, no earlier than the gate. The restored regular comparator
  (`restored_regular_writer_of_casts`) closes it at the event time.
* A successful optimistic selection has an indexed optimistic tally whose actual
  three-quarter quorum, counted against the outage opponents at the selection time `z`,
  contains a retained ready supporter. The opponents are counted with the committee selected at
  the slot start, so `z` needs no slack below the horizon. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC Consensus.ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **Later confirmations of a post-recovery reader.** Every confirmation `y` makes from its regular
gate `j` on (regular, even if vetoed, or a successful optimistic selection) is comparable with the
source read. Its supporting restored casts are dispatched by slot: the first restored slot through
`OutageFirstRestoredCast` (with the holder and live-fast lines up to the gate cut), later slots
through the post-window carry. Readiness is taken at the confirmation's own event, never at the read
time. -/
theorem outage_reader_later_of_dispatch {r : (epbsSystem ep V).Run}
    {T b₀ b₁ t : Time} {x y : V} {s j : Nat}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    (hy : ReadyRead ep r y t)
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (hev : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (hn : 0 < (Model.pubOf r.1).n)
    (first : ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
      v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ → evtTime r i ≤ d →
      d ≤ r.2.horizon → max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤
        outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon →
      max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * v.slot →
      r.2.key v.signer ∈ (r.2.point.retain d).readyAt
        (max ((epbsSystem ep V).cDur (epbsContract ep) r)
          ((12 * (ep.k : Time) + 7) * r.1.ΔAC - 1)) d →
      RunExtends r (confirmedRead r x T) v.target)
    (carry : ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
      (outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot ∨
        v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ∧
          r.2.point.AwakeOnClosed (r.2.key v.signer)
            (outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon) (evtTime r i)) →
      RunExtends r (confirmedRead r x T) v.target) :
    let k := ((epbsSystem ep V).trace r).endCut t
    ∀ i p u, j ≤ i → i < k → ConfirmedEvent r y i p u →
      NodesComparable r (confirmedRead r x T) u := by
  intro k i p u hji hik hc
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hkpos : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
  obtain ⟨hi, q, hqT, -, hcq⟩ := (ConfirmedEvent.at hc).choose_spec.read hv
  have hjit : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ evtTime r i :=
    (evtTime_of_getElem hev).symm.trans_le (evtTime_mono hv hji hi)
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hyi : r.2.point.HonestAt y (r.2.cutTime (i + 1)) := fun hf => hy.2.2.1
    (r.2.faultyAt_mono ((laws.cutTime_mono (i + 1) _ hik (Nat.findGreatest_le _)).trans
      (cutTime_endCut_le hv hy.1)) hf)
  have hhor : evtTime r i ≤ r.2.horizon := laws.cutTime_le_horizon (i + 1) hi
  -- the confirming read is of a restored slot, and its event is by that slot's gate
  obtain ⟨regular, optimistic⟩ := tallyRead_timing hv hi hqT
  have hd : evtTime r i ≤ 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC := by
    rcases Compat.confirms_iff.mp hcq with ⟨hk, -⟩ | ⟨hk, -⟩
    · exact (regular hk).1.le
    · linarith [(optimistic hk).2]
  have hqrest : b₁ ≤ 4 * r.1.ΔAC * q.slot + r.1.ΔAC := by linarith
  have hlook : max 0 (evtTime r i - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤
      4 * r.1.ΔAC * q.slot := max_le (by positivity) (by nlinarith)
  obtain ⟨hT, hlag, hstop, hbud⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbud
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by have := ep.two_le_k; omega)] at hlag hbud
  -- a ready signer's cast of that slot, dispatched by slot, extends the source read
  have hcast (b : HeadVote (Fintype.card V)) (i' : Nat) (hem : EmittedAt r b i')
      (hbs : b.slot = q.slot) (hle : evtTime r i' ≤ evtTime r i)
      (hR : r.2.key b.signer ∈ (r.2.point.retain (evtTime r i)).readyAt
        (max ((epbsSystem ep V).cDur (epbsContract ep) r)
          ((12 * (ep.k : Time) + 7) * r.1.ΔAC - 1)) (evtTime r i)) :
      RunExtends r (confirmedRead r x T) b.target := by
    rcases ((ProtocolBlocks.outageRestoredLabel_spec (sp := clock ep (Model.pubOf r.1) hn)
      hT hlag hstop hbud).2 q.slot hqrest).eq_or_lt with heq | hlt
    · exact first b i' _ hem (hbs.trans heq.symm) hle hhor (first_restored_cast_arming_lookback
        hout hn clean.1.horizon_nonneg (by rw [heq]; exact hd) hhor) (hbs ▸ hlook) hR
    · exact carry b i' hem (Or.inl (hbs ▸ hlt))
  rcases Compat.confirms_iff.mp hcq with ⟨hk, -⟩ | ⟨hk, -⟩
  · -- a raw regular result, through the restored regular comparator
    have hs1 : 1 ≤ q.slot := by
      by_contra! h0
      rw [Nat.lt_one_iff.mp h0] at hqrest
      push_cast at hqrest
      nlinarith
    exact nodesComparable_iff.mpr
      (restored_regular_writer_of_casts clean hout post hs1 hyi hqT hk hcq hqrest hcast)
  -- a successful optimistic selection: a retained ready supporter in its three-quarter quorum
  obtain ⟨hquorum, hsupp⟩ := optimistic_quorum hk hcq
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let R := (r.2.point.retain (evtTime r i)).readyAt
    (max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)) (evtTime r i)
  let K := r.2.sel (.c1 q.slot)
  let B := K.filter fun k => r.2.key k ∈ ((r.2.point.retain (evtTime r i)).awakeIn
    (max 0 (evtTime r i - η)) (evtTime r i) \ R) ∪ r.2.point.faultyAt (evtTime r i)
  have hcard : K.card = min (Fintype.card V) ep.headSeats :=
    (hv.selValid (.c1 q.slot)).trans (min_comm ..)
  have hne : K.Nonempty := Finset.card_pos.mp
    (hcard ▸ lt_min (Fintype.card_pos_iff.mpr ⟨y⟩) ep.headSeats_pos)
  have counts : 2 * B.card < K.card := (outage_signer_counts_in_slot hout q.slot (evtTime r i)
    hhor hne ⟨le_rfl, lt_add_of_pos_right _ (by positivity)⟩ ⟨hlook, (optimistic hk).1⟩).2
  obtain ⟨k', hk', hkB⟩ : ∃ k ∈ (optimisticSupporters q u).image Ballot.signer, k ∉ B :=
    Finset.exists_mem_notMem_of_card_lt_card (by omega)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
  obtain ⟨hb, hub⟩ := hsupp b hb
  have backed c (hc : c ∈ q.heads.support) :
      c.slot = q.slot ∧ (Reads.atCut r y (i + 1)).node.ac.heads.counts c := by
    obtain ⟨w, hw, hs⟩ := (AC.optTally_iff.mp (Family.optimistic_event hv y hqT hk)).2.2 c hc
    exact ⟨hs, Or.inl (List.mem_map.mpr ⟨(c, w), hw, rfl⟩)⟩
  obtain ⟨parts, emits⟩ := outage_declaration_signers (D := {q.heads with held := q.heads.support})
    hv (Nat.succ_le_of_lt hi) backed hlook le_rfl
  have hR := (Finset.mem_filter.mp
    ((Finset.mem_union.mp (parts (Finset.mem_image_of_mem _ hb))).resolve_right hkB)).2
  obtain ⟨j', hj', hE⟩ := emits b hb hkB
  exact nodesComparable_iff.mpr (run_extends_total clean
    (hcast b j' hE (backed b hb).1 (evtTime_mono hv (Nat.le_of_lt_succ hj') hi) hR)
    (runExtends_of_tally hv hi hyi hqT hub))

end Consensus.EpbsGoldilocks.Correct

end
