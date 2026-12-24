module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderRegularGate
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- A raw regular result at a restored gate, including one vetoed by the writer, is comparable with
the protected node when the ready seats' actual casts extend it. Every ready seat turns out: its
ballot is stamped in the gate's pre-cut pool, and replay transfers it to the tally's held set,
independently of support resolution. The ready seats outnumber the outage opponents, so the result's
strict majority of the participants has a ready supporter. -/
theorem restored_regular_writer_of_casts {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a x : Node}
    (hs : 1 ≤ q.slot) (hh : r.2.point.HonestAt y (evtTime r j))
    (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .regular)
    (hc : Compat.Confirms (Family.params (Reads.atCut r y j)) q x)
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * q.slot + r.1.ΔAC) :
    let d := evtTime r j
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    (∀ b i, EmittedAt r b i → b.slot = q.slot → evtTime r i ≤ d →
      r.2.key b.signer ∈ (r.2.point.retain d).readyAt c d → RunExtends r a b.target) →
    CompatibleNodes r a x := by
  intro d η c cast
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hj, _, _, _, _, reg, pre, _, _, _⟩ := Family.regular_event hv y hq hk
  obtain ⟨hd, pooled⟩ := (tallyRead_timing hv hj hq).1 hk
  obtain ⟨he, haw, use, huse, consumes⟩ := restored_regular_tally_gate hv hh hq hk
  have hhor : d ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j + 1) hj
  have hstart : max 0 (d - η) ≤ 4 * r.1.ΔAC * q.slot := by
    have hn : (0 : Time) ≤ ep.k * r.1.ΔAC := by positivity
    exact max_le (by positivity) (by dsimp only [d, η]; nlinarith)
  let R := (r.2.point.retain d).readyAt c d
  let K := r.2.sel (.c1 q.slot)
  let H := K.filter fun k => r.2.key k ∈ R
  let B := K.filter fun k => r.2.key k ∈
    ((r.2.point.retain d).awakeIn (max 0 (d - η)) d \ R) ∪ r.2.point.faultyAt d
  -- every ready seat's ballot is held by the tally
  have turnout : H ⊆ q.heads.participants := by
    intro k hkH
    obtain ⟨hkK, hready⟩ := Finset.mem_filter.mp hkH
    obtain ⟨i, b, hbk, hbs, hb, hi⟩ := restored_gate_holder_cast hv hs hkK (hd ▸ hhor) (hd ▸ hready)
    obtain ⟨Q, hQ, hQb, hhon⟩ := emittedAt_iff.mp hb
    obtain ⟨hsend, htime, -⟩ := head_cast_sends hv hQ hQb
    have hheads := (tick_first_payload_state hv he (haw _ (by linarith) le_rfl) huse).2.2.2
    have honest : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime j) := fun hf =>
      (Finset.mem_filter.mp hready).2.1
        (hbk ▸ r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) hf)
    obtain ⟨u, _, hu⟩ := restored_head_stamp_at_first_call hv post (htime ▸ hhon) hsend honest huse
      hh hheads (consumes b hbs)
      ((restored_regular_deadline hv he haw hrestore hi).trans (by rw [hd]; linarith))
    exact Finset.mem_image.mpr
      ⟨b, (AC.regTally_iff.mp reg).2.2.1 b u (pre _ (hheads ▸ hu)) hbs, hbk⟩
  -- ready seats outnumber opponents, so the result's majority has a supporter outside them
  have hcard : K.card = min ep.headSeats (Fintype.card V) := hv.selValid (.c1 q.slot)
  have hne : K.Nonempty := Finset.card_pos.mp
    (hcard ▸ lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have hlt : B.card < H.card := (outage_vote_signer_counts hout q.slot d hhor hne
    ⟨hstart.trans (le_add_of_nonneg_right hΔ.le), by dsimp only [d]; linarith⟩).1
  have hdis : Disjoint H B := by
    refine Finset.disjoint_left.mpr fun k kh kb => ?_
    have kr := (Finset.mem_filter.mp kh).2
    rcases Finset.mem_union.mp (Finset.mem_filter.mp kb).2 with ho | hf
    · exact (Finset.mem_sdiff.mp ho).2 kr
    · exact (Finset.mem_filter.mp kr).2.1 (by simpa only [EnvPoint.retain] using hf)
  have hr := ((Compat.confirms_iff.mp hc).resolve_right (fun h => by rw [hk] at h; cases h.1)).2
  have hmaj : q.heads.participants.card < 2 * q.heads.score (Extends q.frame x) :=
    (Confirmation.deepest_spec hr).1.2
  obtain ⟨S, hS, hpart, hballot⟩ :=
    Compat.exists_score_set (D := q.heads) (P := Extends q.frame x)
  obtain ⟨k, hkS, hkB⟩ : ∃ k ∈ S, k ∉ B := by
    by_contra! h
    have hSB := Finset.card_le_card h
    have hparts := Finset.card_le_card (Finset.union_subset turnout hpart)
    rw [Finset.card_union_of_disjoint (hdis.mono_right h)] at hparts
    omega
  obtain ⟨b, hb, rfl, -, hxb, -⟩ := hballot k hkS
  have backed c (hc : c ∈ q.heads.held) :
      c.slot = q.slot ∧ (Reads.atCut r y (j + 1)).node.ac.heads.counts c := by
    obtain ⟨hs, u, hu⟩ := readPooled_iff.mp pooled c (Finset.mem_union_left _ hc)
    exact ⟨hs, Or.inl (List.mem_map.mpr ⟨(c, u), hu, rfl⟩)⟩
  obtain ⟨parts, emits⟩ := outage_declaration_signers hv (Nat.succ_le_of_lt hj) backed hstart le_rfl
  have hready := (Finset.mem_filter.mp
    ((Finset.mem_union.mp (parts (hpart hkS))).resolve_right hkB)).2
  obtain ⟨i, hi, hE⟩ := emits b hb hkB
  exact run_extends_total clean (cast b i hE (backed b hb).1
    (evtTime_mono hv (Nat.le_of_lt_succ hi) hj) hready) (runExtends_of_tally hv hj hh hq hxb)

open Classical in
/-- A regular fast lock has a supporting holder even without holder turnout.
Compare the written target, not the raw regular result. -/
theorem outage_regular_fast_lock_compatible {r : (epbsSystem ep V).Run} {T b₀ b₁ z : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (hz : z ≤ r.2.horizon)
    {l : Lock} {n i : Nat} {y : V} {q : Tally (Fintype.card V)} {a x : Node}
    (written : WrittenBy r l n y i q x) (fast : FastWriter r l y i q)
    (hk : q.kind = .regular) (hf : l.fast = true) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    max 0 (z - η) ≤ 4 * r.1.ΔAC * q.slot →
    4 * r.1.ΔAC * q.slot + r.1.ΔAC ≤ z → evtTime r i ≤ z →
    (∀ b j, j < i → EmittedAt r b j → b.slot = q.slot →
      r.2.key b.signer ∈ (r.2.point.retain z).readyAt c z → RunExtends r a b.target) →
    CompatibleNodes r a l.target := by
  intro η c hstart hvote htime cast
  obtain ⟨b, _, j, hj, hs, hready, he, hl⟩ :=
    outage_regular_fast_writer_cast clean.1 hout hz written fast hk hf hstart hvote htime
  exact run_extends_total clean (cast b j hj he hs hready) hl

end Consensus.EpbsGoldilocks.Correct

end
