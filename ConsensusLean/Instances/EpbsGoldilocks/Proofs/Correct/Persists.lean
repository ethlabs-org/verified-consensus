module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageArmedCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageCallDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HonestHead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe

set_option linter.style.longFile 1700

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Every slot has a committee member. -/
private theorem committee_nonempty {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hn : 0 < (Model.pubOf r.1).n) (s : Nat) : (r.2.sel (.c1 s)).Nonempty := by
  rw [← Finset.card_pos, Compat.headCommittee_card hv]
  exact lt_min hn ep.headSeats_pos

/-- An honest caster is awake at its cast. -/
private theorem emitted_awake {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (h : EmittedAt r a j) :
    r.1.awake (r.2.key a.signer) (evtTime r j) = true := by
  obtain ⟨q, hq, ha, hon⟩ := emittedAt_iff.mp h
  obtain ⟨_, ht, hlo, _⟩ := head_cast_sends hv hq ha
  refine cast_awakeOnClosed hv hq ha (ht ▸ hon) _ (le_trans ?_ hlo) le_rfl
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le _ 1)
    (mul_nonneg (by decide) r.1.ΔAC_pos.le)

open Classical in
/-- A declaration backed by the actual pool counts only holders or opponents in the
outage band. For a non-opponent, every held name is its honest cast: the alternative
pair backing would contradict uniqueness of honest emissions. -/
theorem outage_declaration_signers {r : (epbsSystem ep V).Run} {z : Time}
    (hv : (epbsSystem ep V).Valid r) {y : V} {i s : Nat}
    (hi : i ≤ r.2.events.length) {D : Declaration (Fintype.card V) Node}
    (backed : ∀ a ∈ D.held, a.slot = s ∧ (Reads.atCut r y i).node.ac.heads.counts a) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
    let K := r.2.sel (.c1 s)
    let H := K.filter fun k => r.2.key k ∈ R
    let B := K.filter fun k => r.2.key k ∈ O
    max 0 (z - η) ≤ 4 * r.1.ΔAC * s → r.2.cutTime i ≤ z →
    D.participants ⊆ H ∪ B ∧ ∀ a ∈ D.held, a.signer ∉ B → ∃ j < i, EmittedAt r a j := by
  intro η c R O K H B hws hiz
  let pool := (Reads.atCut r y i).node.ac.heads
  have emit {a : HeadVote (Fintype.card V)} {u : Time} (ha : (a, u) ∈ pool)
      (honest : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i)) :
      ∃ j < i, EmittedAt r a j := pool_ballot_emitted hv hi ha honest
  have seats {a : HeadVote (Fintype.card V)} {u : Time} (ha : (a, u) ∈ pool)
      (hs : a.slot = s) : a.signer ∈ K := by
    change a.signer ∈ r.2.sel (.c1 s)
    rw [← hs]
    exact (Compat.seated_iff.mp (Compat.seated_atCut hv y i)).2 _ ha
  have classify {a : HeadVote (Fintype.card V)} {u : Time} (ha : (a, u) ∈ pool)
      (hs : a.slot = s) : a.signer ∈ H ∪ B := by
    have hseat := seats ha hs
    by_cases hf : r.2.key a.signer ∈ r.2.point.faultyAt z
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hseat, Finset.mem_union_right _ hf⟩)
    obtain ⟨j, hji, hj⟩ := emit ha (fun h => hf (r.2.point.faultyAt_mono hiz h))
    have ht : 4 * r.1.ΔAC * a.slot ≤ evtTime r j := (emittedAt_time hv hj).1
    have hjz : evtTime r j ≤ z := (cutTime_le hv hji hi).trans hiz
    by_cases hr : r.2.key a.signer ∈ R
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hseat, hr⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hseat, Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, evtTime r j, hws.trans (hs ▸ ht), hjz, hf, emitted_awake hv hj⟩,
        hr⟩)⟩)
  have witness {a : HeadVote (Fintype.card V)} (ha : a ∈ pool.map Prod.fst) :
      ∃ u, (a, u) ∈ pool := by
    obtain ⟨⟨_, u⟩, hu, rfl⟩ := List.mem_map.mp ha
    exact ⟨u, hu⟩
  have parts : D.participants ⊆ H ∪ B := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hs, hc⟩ := backed a ha
    rcases hc with h | ⟨_, h, _, _, _, hvs, _, hvk, _⟩
    · obtain ⟨_, hu⟩ := witness h
      exact classify hu hs
    · obtain ⟨_, hu⟩ := witness h
      exact hvk ▸ classify hu (hvs.trans hs)
  refine ⟨parts, fun a ha hB => ?_⟩
  have hin := (Finset.mem_union.mp (parts (Finset.mem_image_of_mem _ ha))).resolve_right hB
  have hr : (r.2.point.retain z).Ready c (r.2.key a.signer) z :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hin).2).2
  have honest : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i) :=
    fun hf => hr.1 (r.2.point.faultyAt_mono hiz hf)
  rcases (backed a ha).2 with h | ⟨v, hb, v', hb', hne, hvs, hvs', hvk, hvk'⟩
  · obtain ⟨_, hu⟩ := witness h
    exact emit hu honest
  · obtain ⟨_, hu⟩ := witness hb
    obtain ⟨_, hu'⟩ := witness hb'
    obtain ⟨j, _, hj⟩ := emit hu (hvk.symm ▸ honest)
    obtain ⟨j', _, hj'⟩ := emit hu' (hvk'.symm ▸ honest)
    exact (hne ((honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) v v' j j' hj hj'
      (hvk.trans hvk'.symm) (hvs.trans hvs'.symm))).elim

open Classical in
/-- A half-committee score cannot consist only of opponents. The chosen
supporter is an actual earlier cast, not the name of an equivocation pair. -/
private theorem outage_half_score_cast {r : (epbsSystem ep V).Run} {T b₀ b₁ z : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    (hz : z ≤ r.2.horizon) {y : V} {i s : Nat} (hi : i ≤ r.2.events.length)
    {D : Declaration (Fintype.card V) Node} {P : Node → Prop}
    (backed : ∀ a ∈ D.held, a.slot = s ∧ (Reads.atCut r y i).node.ac.heads.counts a) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let K := r.2.sel (.c1 s)
    max 0 (z - η) ≤ 4 * r.1.ΔAC * s → 4 * r.1.ΔAC * s + r.1.ΔAC ≤ z →
    r.2.cutTime i ≤ z →
    K.Nonempty → K.card ≤ 2 * D.score P →
    ∃ a ∈ D.support, ∃ j < i, a.slot = s ∧ P a.target ∧
      r.2.key a.signer ∈ R ∧ EmittedAt r a j := by
  intro η c R K hws hvote hiz hne hscore
  let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
  let H := K.filter fun k => r.2.key k ∈ R
  let B := K.filter fun k => r.2.key k ∈ O
  obtain ⟨parts, emitted⟩ := outage_declaration_signers hv hi backed hws hiz
  have counts : 2 * B.card < K.card := (outage_vote_signer_counts hout s z hz hne
    ⟨hws.trans (le_add_of_nonneg_right r.1.ΔAC_pos.le), hvote⟩).2
  obtain ⟨S, hS, hpart, hballot⟩ := Compat.exists_score_set (D := D) (P := P)
  have outside : ∃ k ∈ S, k ∉ B := by
    by_contra! h
    have hs := Finset.card_le_card h
    omega
  obtain ⟨k, hk, hkB⟩ := outside
  obtain ⟨a, ha, rfl, hs, hp, _⟩ := hballot k hk
  have haR := (Finset.mem_union.mp (parts (hpart hk))).resolve_right hkB
  obtain ⟨j, hj, hjE⟩ := emitted a ha hkB
  exact ⟨a, hs, j, hj, (backed a ha).1, hp, (Finset.mem_filter.mp (show _ ∈ H from haR)).2, hjE⟩

open Classical in
/-- The fast target of a regular writer is below a holder's supporting cast.
It is the half-committee fast score, not the regular result's majority, that
provides a holder even when only a few seats participate. -/
theorem outage_regular_fast_writer_cast {r : (epbsSystem ep V).Run} {T b₀ b₁ z : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    (hz : z ≤ r.2.horizon)
    {l : Lock} {n : Nat} {y : V} {i : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (hw : WrittenBy r l n y i q x) (hfast : FastWriter r l y i q)
    (hk : q.kind = .regular) (hf : l.fast = true) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    max 0 (z - η) ≤ 4 * r.1.ΔAC * q.slot →
    4 * r.1.ΔAC * q.slot + r.1.ΔAC ≤ z → evtTime r i ≤ z →
    ∃ a ∈ q.heads.support, ∃ j < i, a.slot = q.slot ∧ r.2.key a.signer ∈ R ∧
      EmittedAt r a j ∧ RunExtends r l.target a.target := by
  intro η c R hstart hvote htime_le
  let sp := Family.params (Reads.atCut r y i)
  obtain ⟨_, hi, hy, hq, _, pool, _, _⟩ := writtenBy_iff.mp hw
  obtain ⟨f, _, hlf, _, _, hscore, _, _⟩ := fastWriter_iff.mp hfast hk hf
  have backed a (ha : a ∈ q.heads.held) :
      a.slot = q.slot ∧ (Reads.atCut r y (i + 1)).node.ac.heads.counts a := by
    obtain ⟨hs, u, hu⟩ := readPooled_iff.mp pool a (Finset.mem_union_left _ ha)
    exact ⟨hs, Or.inl (List.mem_map.mpr ⟨(a, u), hu, rfl⟩)⟩
  have hseats : (r.2.sel (.c1 q.slot)).card = sp.committeeSize := Compat.headCommittee_card hv _
  obtain ⟨a, ha, j, hji, hs, path, hR, hE⟩ := outage_half_score_cast hv hout
    hz hi backed (P := Extends q.frame f) hstart hvote htime_le
    (committee_nonempty hv (Fintype.card_pos_iff.mpr ⟨y⟩) _) (hseats ▸ hscore)
  have hji' : j < i := by
    refine (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hji)).resolve_right fun eq => ?_
    subst j
    obtain ⟨_, _, _, htime, _, hr, _, _, _⟩ := Family.regular_event hv y hq hk
    have ht := (AC.regTally_iff.mp hr).1
    have hvote := (emittedAt_time hv hE).2
    rw [hs] at hvote
    change evtTime r i ≤ 4 * r.1.ΔAC * (q.slot : Time) + r.1.ΔAC at hvote
    change q.time = 4 * r.1.ΔAC * (q.slot + 1 : Nat) + 2 * r.1.ΔAC at ht
    have hΔ := r.1.ΔAC_pos
    push_cast at ht
    rw [mul_add, mul_one] at ht
    linarith only [htime, hvote, ht, hΔ]
  exact ⟨a, ha, j, hji', hs, hR, hE, hlf.trans (runExtends_of_tally hv hi hy hq path)⟩

open Classical in
/-- An optimistic writer may use a same-event HEAD, before the voting deadline. -/
theorem outage_optimistic_writer_cast_before_deadline {r : (epbsSystem ep V).Run}
    {T b₀ b₁ z : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    (hz : z ≤ r.2.horizon)
    {l : Lock} {n : Nat} {y : V} {i : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (hw : WrittenBy r l n y i q x) (hk : q.kind = .optimistic) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    max 0 (z - η) ≤ 4 * r.1.ΔAC * q.slot →
    4 * r.1.ΔAC * q.slot ≤ z → evtTime r i ≤ z →
    ∃ a ∈ q.heads.support, ∃ j ≤ i, a.slot = q.slot ∧ r.2.key a.signer ∈ R ∧
      EmittedAt r a j ∧ RunExtends r l.target a.target := by
  intro η c R hstart hvote htime_le
  let sp := Family.params (Reads.atCut r y i)
  obtain ⟨_, hi, hy, hq, _, pool, hconfirm, hlx⟩ := writtenBy_iff.mp hw
  obtain ⟨_, join, veto, hselect⟩ := (Compat.confirms_iff.mp hconfirm).resolve_left
    (fun h => by rw [hk] at h; cases h.1)
  let D := {q.heads with held := q.heads.support}
  let K := r.2.sel (.c1 q.slot)
  let B := K.filter fun k => r.2.key k ∈
    ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
  have counts : 2 * B.card < K.card := (outage_signer_counts_in_slot hout q.slot z hz
    (committee_nonempty hv (Fintype.card_pos_iff.mpr ⟨y⟩) _)
    ⟨le_rfl, lt_add_of_pos_right _ (Int.mul_pos (by decide) r.1.ΔAC_pos)⟩ ⟨hstart, hvote⟩).2
  have hquorum := Confirmation.actual_quorum_of_optimisticSelect hselect
    (.refl : Extends q.frame x x)
  have hseats : K.card = sp.committeeSize := Compat.headCommittee_card hv _
  change 3 * sp.committeeSize ≤ 4 * (Confirmation.actual q.frame D x).card at hquorum
  have outside : ∃ k ∈ Confirmation.actual q.frame D x, k ∉ B := by
    by_contra! h
    have hs := Finset.card_le_card h
    omega
  obtain ⟨k, hk, hkB⟩ := outside
  obtain ⟨a, ha, rfl, hxa, _⟩ := Compat.mem_actual hk
  have backed b (hb : b ∈ D.held) :
      b.slot = q.slot ∧ (Reads.atCut r y (i + 1)).node.ac.heads.counts b := by
    obtain ⟨hs, u, hu⟩ := readPooled_iff.mp pool b (Finset.mem_union_right _ hb)
    exact ⟨hs, Or.inl (List.mem_map.mpr ⟨(b, u), hu, rfl⟩)⟩
  obtain ⟨parts, emits⟩ := outage_declaration_signers hv hi backed hstart htime_le
  have hR := ((Finset.mem_filter.mp
    ((Finset.mem_union.mp (parts (Finset.mem_image_of_mem _ ha))).resolve_right hkB)).2)
  obtain ⟨j, hj, hE⟩ := emits a ha hkB
  exact ⟨a, ha, j, Nat.le_of_lt_succ hj, (backed a ha).1, hR, hE,
    hlx.trans (runExtends_of_tally hv hi hy hq hxa)⟩

/-- A post-stop writer's tally cannot reach back past the lower window bound:
even the delayed regular tally is at most six Δ after its voting slot starts. -/
private theorem outage_post_stop_writer_window {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁)
    (hv : (epbsSystem ep V).Valid r) {l : Lock} {n j : Nat} {y : V}
    {q : Tally (Fintype.card V)} {x : Node} (written : WrittenBy r l n y j q x)
    (afterStop : b₀ < evtTime r j) :
    let sp := Family.params (Reads.atCut r y j)
    T < sp.ts q.slot ∧ ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts q.slot ∧
      sp.ts q.slot ≤ evtTime r j ∧ (q.kind = .regular → sp.ts q.slot + sp.Δ ≤ evtTime r j) ∧
      evtTime r j ≤ sp.ts q.slot + 6 * sp.Δ := by
  intro sp
  obtain ⟨_, hj, _, hq, _, _, hconfirm, _⟩ := writtenBy_iff.mp written
  have ht : q.time = evtTime r j := (tally_frame_retained r.2 hv y j hj q hq).1
  have hΔ := r.1.ΔAC_pos
  let S : Time := 4 * r.1.ΔAC * q.slot
  have phase : (q.kind = .regular ∧ evtTime r j = S + 6 * r.1.ΔAC) ∨
      (q.kind = .optimistic ∧ S ≤ evtTime r j ∧ evtTime r j < S + 2 * r.1.ΔAC) := by
    rcases Compat.confirms_iff.mp hconfirm with ⟨hk, _⟩ | ⟨hk, _⟩
    · obtain ⟨_, _, _, _, _, hr, _⟩ := Family.regular_event hv y hq hk
      refine Or.inl ⟨hk, ?_⟩
      rw [← ht, (AC.regTally_iff.mp hr).1]
      change 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
      push_cast
      ring
    · obtain ⟨hslot, hlt, _⟩ := AC.optTally_iff.mp (Family.optimistic_event hv y hq hk)
      rw [ht] at hslot hlt
      refine Or.inr ⟨hk, ?_, hlt⟩
      exact (ProtocolBlocks.ts_le_iff_le_slot sp (evtTime_bounds hv hj).1 _).2
        (by exact_mod_cast hslot.le)
  have start : S ≤ evtTime r j := by rcases phase with ⟨_, h⟩ | ⟨_, h, _⟩ <;> linarith
  have delay : evtTime r j ≤ S + 6 * r.1.ΔAC := by
    rcases phase with ⟨_, h⟩ | ⟨_, _, h⟩ <;> linarith
  have hk : 0 ≤ (4 * (ep.k : Time)) * r.1.ΔAC := by positivity
  have lag := hout.1.2.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at lag
  push_cast at lag
  refine ⟨show T < S by linarith, ?_, start, fun hreg => ?_, delay⟩
  · rw [ProtocolBlocks.outageWinStart_eq]
    refine (min_le_left _ _).trans (max_le (show 0 ≤ S by positivity) ?_)
    change b₀ - (4 * (ep.k : Time) + 6) * r.1.ΔAC ≤ S
    linarith
  · obtain ⟨_, h⟩ := phase.resolve_right fun h => by rw [hreg] at h; cases h.1
    change S + r.1.ΔAC ≤ _
    linarith

/-- A lock stored before a call by the stop is comparable with the source origin: its own origin
is by the stop too, even if it was written earlier in the same event. -/
private theorem outage_pre_stop_entry_lock_compatible {r : (epbsSystem ep V).Run} {b₀ : Time}
    (clean : CleanRun r) (kernel : PrefixKernel r b₀) {s i p : Nat} {y : V} {a P : Node}
    (source : OriginBy r b₀ s P) (below : RunExtends r a P)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (hi : HonestCut r y (i + 1)) (ht : evtTime r i ≤ b₀)
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e)
    {l : Lock} (hl : l ∈ e.acPre.locks) : CompatibleNodes r a l.target := by
  rcases entry_locks_anchored clean.1 hi he hl with h | ⟨Q, ⟨y, j, p, hj, hy, hQ⟩, hxQ⟩
  · exact Or.inr (h.symm ▸ genesis)
  obtain ⟨s', hs'⟩ := confirmedEvent_iff_exists_slot.mp hQ
  exact kernel.compatible_below_origins clean source (originBy_iff.mpr ⟨y, j, p,
    hj.trans_le hi.1, (evtTime_mono clean.1 (Nat.lt_succ_iff.mp hj) hi.1).trans ht, hy, hs'⟩)
    below hxQ

open Classical in
/-- Replay compatibility for the selected lock kinds. Carried or clipped locks
inherit compatibility; only a fresh writer needs a new proof. -/
theorem outage_stored_of_writers {r : (epbsSystem ep V).Run} {b₀ : Time}
    (clean : CleanRun r) {a : Node} {cut : Nat}
    (kernel : PrefixKernel r b₀) {s : Nat} {P : Node}
    (source : OriginBy r b₀ s P) (below : RunExtends r a P)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (stop_nonneg : 0 ≤ b₀) (selected : Bool → Prop)
    (writers : ∀ {y i l q x}, b₀ < evtTime r i → WrittenBy r l cut y i q x →
      FastWriter r l y i q → (q.kind = .optimistic → l.fast = true) → selected l.fast →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i)))
        (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
        (eventLog r y i)[p]? = some e → e.cut = .ac ℓ → q ∈ tallyDelta e →
        q.frame = eraseFrame ℓ.frame → l ∈ e.acPost.locks →
        (∀ k ∈ e.acPre.locks, selected k.fast → CompatibleNodes r a k.target) →
        CompatibleNodes r a l.target) :
    (∀ y i, i ≤ cut → HonestCut r y i →
      ∀ l ∈ (Reads.atCut r y i).node.ac.locks, selected l.fast → CompatibleNodes r a l.target) ∧
    (∀ y i, i < cut → HonestCut r y (i + 1) →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
        (eventLog r y i)[p]? = some e → ∀ l ∈ e.acPre.locks, selected l.fast →
        CompatibleNodes r a l.target) := by
  let stop := ((epbsSystem ep V).trace r).endCut b₀
  have hstop := cutTime_endCut_le clean.1 stop_nonneg
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  have ltStop {i : Nat} (hi : i < r.2.events.length) (ht : evtTime r i ≤ b₀) : i < stop :=
    lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_findGreatest (Nat.succ_le_of_lt hi) ht)
  have down {x y : Node} (h : RunExtends r x y) :
      CompatibleNodes r a y → CompatibleNodes r a x := by
    rintro (ha | ha)
    · exact run_extends_total clean ha h
    · exact Or.inr (h.trans ha)
  have event (y : V) (i : Nat) (hi : i < cut) (hy : HonestCut r y (i + 1))
      (afterStop : b₀ < evtTime r i)
      (h0 : ∀ l ∈ (Reads.atCut r y i).node.ac.locks, selected l.fast →
        CompatibleNodes r a l.target) :
      (∀ l ∈ (Reads.atCut r y (i + 1)).node.ac.locks, selected l.fast →
        CompatibleNodes r a l.target) ∧
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
        (eventLog r y i)[p]? = some e → ∀ l ∈ e.acPre.locks, selected l.fast →
        CompatibleNodes r a l.target := by
    let Good (ls : List Lock) := ∀ l ∈ ls, selected l.fast → CompatibleNodes r a l.target
    apply eventLog_locks_forward (P := fun _ => Good) h0
    intro p e he ih
    have hmem := List.mem_of_getElem? he
    cases hc : e.cut with
    | fg f => rw [eventLog_fg_locks hmem hc]; exact ih
    | ac ℓ =>
      obtain ⟨self, hr⟩ := eventLog_ac_step r clean.1 hmem hc
      by_cases hres : ℓ.call = .restart
      · rw [hres] at hr
        rw [← congrArg (fun z => z.1.locks) hr]
        exact ih
      have hfr := acCall_frame_eq_replay he hc
      let st := fgBeforeCall r y i p
      have hb : BoundTree st.tree := by
        have hN := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (i + 1))).2.1
        have hsub := (fgBeforeCall_tree_bounds (r := r) y i p).2
        exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hN C (hsub hC) P (hsub hP)
      have hil : i < r.2.events.length := hy.1
      have lift {x z : Node} (hx : Extends (eraseFrame ℓ.frame) x z) : RunExtends r x z := by
        have hsub := fgBeforeCall_honestBlocks clean.1 hil hy.2 (p := p)
        have hF := (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y i p)).1
        exact ⟨st.F, hsub hF, extends_of_erase (Ψ := st.toFrame) (fun _ h => hsub h.1)
          (hfr ▸ hx)⟩
      have hwrite := Compat.writeStep_step (t := evtTime r i) (AC.erase_anchored hb)
        (congrArg eraseFrame hfr.symm) e.acPre self ℓ.call hres
      rw [hr] at hwrite
      obtain ⟨_, qs, hqs, hw⟩ := Compat.writeStep_iff.mp hwrite
      intro l hl hf
      rcases hw l hl with ⟨k, hk, hfk, _, hx, -⟩ | ⟨q, hq, hqf, hqa, hopt, hw', hfast, hpool⟩
      · exact down (lift (hfr.symm ▸ hx)) (ih k hk (hfk.symm ▸ hf))
      have hdelta : q ∈ tallyDelta e := by
        rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left]
        exact hq
      have hq' : q ∈ Reads.talliesAt r y i := (mem_talliesAt_iff clean.1).mpr ⟨p, e, he, hdelta⟩
      obtain ⟨x, hx, hcx⟩ := Compat.writes_iff.mp hw'
      have hpooled : ReadPooled r y i q := readPooled_iff.mpr fun b hb => by
        obtain ⟨hs, u, hu⟩ := hpool b hb
        exact ⟨hs, u, entry_heads_cut clean.1 y hmem _ hu⟩
      have hEq : q.frame = eraseFrame ℓ.frame := hqf.trans (congrArg eraseFrame hfr.symm)
      have written : WrittenBy r l cut y i q x := writtenBy_iff.mpr
        ⟨hi, hil, hy.2, hq', hqa, hpooled, hcx, lift (hEq ▸ hx)⟩
      have fast : FastWriter r l y i q := fastWriter_iff.mpr fun hk hf' => by
        obtain ⟨f, x', hf', hfx, hcx', hsc, hB, hne⟩ := Compat.fastWrites_iff.mp (hfast hk hf')
        exact ⟨f, x', lift (hEq ▸ hf'), hfx, hcx', hsc, hB, hne⟩
      exact writers afterStop written fast hopt hf p e ℓ he hc hdelta hEq hl ih
  have preCut (y : V) (i : Nat) (hy : HonestCut r y i) (ht : r.2.cutTime i ≤ b₀) :
      ∀ l ∈ (Reads.atCut r y i).node.ac.locks, selected l.fast → CompatibleNodes r a l.target := by
    intro l hl _
    obtain ⟨j, hj, p, w, hw, _, _, _, hlL, hLw⟩ := lockOrigin_slotted_held_atCut clean.1 i hy l hl
    have hyj := honestCut_of_le clean.1 (Nat.succ_le_of_lt hj) hy
    have htime := (laws.cutTime_mono (j + 1) i (Nat.succ_le_of_lt hj) hy.1).trans ht
    exact kernel.compatible_below_origins clean source
      (originBy_iff.mpr ⟨y, j, p, hyj.1, htime, hyj.2, hw⟩) below (hlL.trans hLw)
  have atCut (y : V) (i : Nat) (hi : stop ≤ i) (hic : i ≤ cut) (hy : HonestCut r y i) :
      ∀ l ∈ (Reads.atCut r y i).node.ac.locks, selected l.fast → CompatibleNodes r a l.target := by
    induction i, hi using Nat.le_induction with
    | base => exact preCut y _ hy hstop
    | succ i hi ih =>
      have hil : i < r.2.events.length := hy.1
      have ht : b₀ < evtTime r i := lt_of_not_ge fun h => (ltStop hil h).not_ge hi
      exact (event y i (by omega) hy ht (ih (by omega)
        (honestCut_of_le clean.1 (Nat.le_succ i) hy))).1
  refine ⟨?_, ?_⟩
  · intro y i hi hy
    rcases le_total stop i with h | h
    · exact atCut y i h hi hy
    · exact preCut y i hy ((laws.cutTime_mono i stop h (Nat.findGreatest_le _)).trans hstop)
  · intro y i hi hy p e hp l hl hf
    by_cases hstop' : evtTime r i ≤ b₀
    · exact outage_pre_stop_entry_lock_compatible clean kernel source below genesis hy hstop' hp hl
    have hcut : stop ≤ i := by
      by_contra! h
      exact hstop' ((laws.cutTime_mono (i + 1) stop h (Nat.findGreatest_le _)).trans hstop)
    exact (event y i hi hy (lt_of_not_ge hstop')
      (atCut y i hcut hi.le (honestCut_of_le clean.1 (Nat.le_succ i) hy))).2 p e hp l hl hf

open Classical in
/-- A fixed-window writer puts its fast target below an actual holder cast. -/
theorem outage_window_fast_writer_compatible {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) {a : Node}
    {cut i : Nat} {y : V} {l : Lock} {q : Tally (Fintype.card V)} {x : Node}
    (stop : b₀ < evtTime r i) (written : WrittenBy r l cut y i q x)
    (fast : FastWriter r l y i q) (hf : l.fast = true) :
    let sp := Family.params (Reads.atCut r y i)
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    evtTime r i ≤ z →
    (T < sp.ts q.slot → ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts q.slot →
      ∀ k ≤ i, ∀ b : HeadVote (Fintype.card V), b.slot = q.slot → r.2.key b.signer ∈ R →
        EmittedAt r b k → RunExtends r a b.target) → CompatibleNodes r a l.target := by
  intro sp z η c R hz line
  obtain ⟨_, _, _, _, _, _, hcx, _⟩ := writtenBy_iff.mp written
  obtain ⟨later, hw₀, start, phase, _⟩ := outage_post_stop_writer_window hout clean.1 written stop
  have hlook := (outage_window_start_le hout (Fintype.card_pos_iff.mpr ⟨y⟩)
    clean.1.horizon_nonneg).trans hw₀
  have hhor := ProtocolBlocks.outageWinEnd_le_horizon sp b₁ r.2.horizon
  rcases Compat.confirms_iff.mp hcx with h | h
  · obtain ⟨b, _, k, hki, hb, hR, hE, hbelow⟩ :=
      outage_regular_fast_writer_cast clean.1 hout hhor written fast h.1 hf hlook
        ((phase h.1).trans hz) hz
    exact run_extends_total clean (line later hw₀ k hki.le b hb hR hE) hbelow
  · obtain ⟨b, _, k, hki, hb, hR, hE, hbelow⟩ :=
      outage_optimistic_writer_cast_before_deadline clean.1 hout hhor written h.1 hlook
        (start.trans hz) hz
    exact run_extends_total clean (line later hw₀ k hki b hb hR hE) hbelow

open Classical ProtocolBlocks in
/-- A writer beyond the arming window must score a strictly later restored slot.
Count at the writing event itself; the supporting cast is no later than that event. -/
theorem outage_late_fast_writer_compatible {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    {a : Node} {cut i : Nat} {y : V} {l : Lock} {q : Tally (Fintype.card V)} {x : Node}
    (written : WrittenBy r l cut y i q x) (fast : FastWriter r l y i q) (hf : l.fast = true)
    (stop : b₀ < evtTime r i) :
    let sp := clock ep (Model.pubOf r.1) hn
    let j₁ := outageRestoredLabel sp b₁
    sp.ts j₁ + 6 * sp.Δ ≤ b₁ + (4 * (ep.k : Time) + 6) * sp.Δ →
    outageWinEnd sp b₁ r.2.horizon < evtTime r i →
    (∀ k ≤ i, ∀ b : HeadVote (Fintype.card V), EmittedAt r b k → j₁ < b.slot →
      RunExtends r a b.target) → CompatibleNodes r a l.target := by
  intro sp j₁ gate late casts
  obtain ⟨_, hi, _, _, _, _, hcx, _⟩ := writtenBy_iff.mp written
  have hor := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1).cutTime_le_horizon
    (i + 1) (Nat.succ_le_of_lt hi)
  have above : b₁ + (4 * (ep.k : Time) + 6) * sp.Δ < evtTime r i := by
    rw [outageWinEnd_eq] at late
    exact (min_lt_iff.mp late).resolve_right (not_lt_of_ge hor)
  obtain ⟨_, _, start, phase, delay⟩ := outage_post_stop_writer_window hout clean.1 written stop
  have slot : j₁ < q.slot := by
    by_contra! h
    have hts := (ts_le_iff sp).2 (show (q.slot : Int) ≤ j₁ by exact_mod_cast h)
    exact (not_lt_of_ge (delay.trans ((add_le_add_left hts _).trans gate))) above
  have hlook : max 0 (evtTime r i - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤
      4 * r.1.ΔAC * q.slot := by
    have hΔ := r.1.ΔAC_pos
    refine max_le (by positivity) ?_
    change evtTime r i ≤ 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC at delay
    have hk : 0 ≤ (12 * (ep.k : Time)) * r.1.ΔAC := by positivity
    linarith only [delay, hk, hΔ]
  rcases Compat.confirms_iff.mp hcx with h | h
  · obtain ⟨b, _, k, hki, hb, _, hE, hbelow⟩ :=
      outage_regular_fast_writer_cast clean.1 hout hor written fast h.1 hf hlook (phase h.1) le_rfl
    exact run_extends_total clean (casts k hki.le b hE (hb ▸ slot)) hbelow
  · obtain ⟨b, _, k, hki, hb, _, hE, hbelow⟩ :=
      outage_optimistic_writer_cast_before_deadline clean.1 hout hor written h.1 hlook start le_rfl
    exact run_extends_total clean (casts k hki b hE (hb ▸ slot)) hbelow

open Classical in
/-- The holder casts needed by the lock replay, through a strict event cut. -/
def OutageHolderLine {r : (epbsSystem ep V).Run} (hn : 0 < (Model.pubOf r.1).n)
    (T b₀ b₁ : Time) (a : Node) (cut : Nat) : Prop :=
  let sp := clock ep (Model.pubOf r.1) hn
  let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
  let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let R := (r.2.point.retain z).readyAt c z
  ∀ i < cut, ∀ b : HeadVote (Fintype.card V), EmittedAt r b i → r.2.key b.signer ∈ R →
    T < sp.ts b.slot → w ≤ sp.ts b.slot → evtTime r i ≤ z → RunExtends r a b.target

open Classical in
theorem outageHolderLine_iff {r : (epbsSystem ep V).Run} {hn : 0 < (Model.pubOf r.1).n}
    {T b₀ b₁ : Time} {a : Node} {cut : Nat} :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    OutageHolderLine (r := r) hn T b₀ b₁ a cut ↔
      ∀ i < cut, ∀ b : HeadVote (Fintype.card V), EmittedAt r b i →
        r.2.key b.signer ∈ (r.2.point.retain z).readyAt c z →
        T < sp.ts b.slot → w ≤ sp.ts b.slot → evtTime r i ≤ z → RunExtends r a b.target := by
  exact Iff.rfl

theorem OutageHolderLine.mono {r : (epbsSystem ep V).Run} {hn : 0 < (Model.pubOf r.1).n}
    {T b₀ b₁ : Time} {a : Node} {cut cut' : Nat} (h : OutageHolderLine (r := r) hn T b₀ b₁ a cut)
    (hle : cut' ≤ cut) : OutageHolderLine (r := r) hn T b₀ b₁ a cut' :=
  fun i hi => h i (hi.trans_le hle)

open Classical ProtocolBlocks in
/-- The joint lines for a node `a` around the outage. Every cast of a slot after the first restored
one is above `a`, and so is a cast of that slot by a caster awake since the arming window began.
At every cut the holder line and the live-fast compatibility hold, and every lock stored by an
honest validator is compatible with `a`. -/
structure OutageLines (r : (epbsSystem ep V).Run) (hn : 0 < (Model.pubOf r.1).n)
    (T b₀ b₁ : Time) (a : Node) : Prop where
  cast : ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
    (outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot ∨
      v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ∧
        r.2.point.AwakeOnClosed (r.2.key v.signer)
          (outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon) (evtTime r i)) →
    RunExtends r a v.target
  holder : ∀ n ≤ r.2.events.length, OutageHolderLine (r := r) hn T b₀ b₁ a n
  fast : ∀ n ≤ r.2.events.length, OutageLiveFastCompatible r a n
  locks : ∀ n ≤ r.2.events.length, ∀ y, HonestCut r y n →
    ∀ l ∈ (Reads.atCut r y n).node.ac.locks, CompatibleNodes r a l.target

open Classical in
/-- The strict cut excludes the current event but includes every previous
actual holder ballot in the arming band, including transitional slots. -/
theorem OutageHolderLine.cast_extends {r : (epbsSystem ep V).Run}
    {hn : 0 < (Model.pubOf r.1).n} {T b₀ b₁ : Time} {a : Node} {cut : Nat}
    (line : OutageHolderLine (r := r) hn T b₀ b₁ a cut)
    {i : Nat} {b : HeadVote (Fintype.card V)} (hi : i < cut) (hem : EmittedAt r b i) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    r.2.key b.signer ∈ (r.2.point.retain z).readyAt c z →
      T < sp.ts b.slot → w ≤ sp.ts b.slot → evtTime r i ≤ z → RunExtends r a b.target :=
  line i hi b hem

/-- A supporting vote of a merged declaration supports the base or is a resolved held vote. -/
private theorem merge_support {n s : Nat} {base : Declaration n Node}
    {ds : List (Declaration n Node)} {va res : HeadVote n → Prop} {v : HeadVote n}
    (h : v ∈ (base.merge s ds va res).support) :
    v ∈ base.support ∨ v ∈ (base.merge s ds va res).held ∧ res v := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  unfold Declaration.merge at h ⊢
  induction ds generalizing base with
  | nil => exact Or.inl h
  | cons d ds ih =>
    rcases ih h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Or.inl h
      · obtain ⟨h, hr⟩ := Finset.mem_filter.mp h
        exact Or.inr ⟨(AC.merge_base _ s ds va res).1
          (Finset.mem_union_right _ (Finset.mem_inter.mp h).1), hr⟩
    · exact Or.inr h

/-- Resolved support, whether read from the pool or merged from a declaration, is held and
names a block in the same frame that is used for the unlock test. -/
private theorem views_support_held_root {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {v : HeadVote sp.n}
    (hv : v ∈ (AC.views sp A Φ t false).support) :
    v ∈ (AC.views sp A Φ t false).held ∧ ∃ B ∈ Φ.tree, B.root = v.target.root := by
  classical
  by_cases hs : sp.slot t = 0
  · simp [AC.views, hs] at hv
  unfold AC.views at hv ⊢
  simp only [hs, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hv ⊢
  rcases merge_support hv with h | ⟨hheld, hstamp⟩
  · refine ⟨(AC.merge_base _ _ _ _ _).1 ?_, batch_root_of_support h⟩
    unfold State.headView Pool.read at h ⊢
    exact (Finset.mem_filter.mp h).1
  · unfold State.headStamp at hstamp
    split at hstamp
    · rename_i h
      obtain ⟨B, hB, hr, _⟩ := h
      exact ⟨hheld, B, hB, hr⟩
    · exact (lt_irrefl _ hstamp).elim

/-- Ancestry in the frame of an honest call is ancestry in the run. -/
private theorem runExtends_of_call {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j p : Nat} (hj : HonestCut r y (j + 1))
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hℓ : e.cut = .ac ℓ) {a b : Node}
    (h : Extends (eraseFrame ℓ.frame) a b) : RunExtends r a b := by
  have sub := fgBeforeCall_honestBlocks hv hj.1 hj.2 (p := p)
  rw [acCall_frame_eq_replay he hℓ] at h
  exact runExtends_of_erase (Φ := (fgBeforeCall r y j p).toFrame) (fun _ h => sub h.1)
    ⟨_, sub (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y j p)).1⟩ h

/-- Restrict run ancestry to a replayed call frame. The upper end need only be held: it is above
the lower one, which is in the frame or above its finalized tip. -/
theorem outage_call_extends {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hℓ : e.cut = .ac ℓ) (hj : HonestCut r y (j + 1))
    {a b : Node} (hb : ∃ B ∈ (fgBeforeCall r y j p).tree, B.root = b.root)
    (hab : RunExtends r a b) (source : (∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = a.root) ∨
      RunExtends r ⟨ℓ.frame.F.root, .pending⟩ a) :
    Extends (eraseFrame ℓ.frame) a b := by
  have hr := reachable_fgBeforeCall (r := r) y j p
  have sub := fgBeforeCall_honestBlocks clean.1 hj.1 hj.2 (p := p)
  have coh := honestBlocks_coherent clean
  have local' {A B : Beacon (Fintype.card V)} (h : Goldilocks.Anc (HonestBlocks r) A B) :=
    ProtocolBlocks.anc_of_anc_universe hr coh sub h
  rw [acCall_frame_eq_replay he hℓ] at source ⊢
  obtain ⟨B, hB, hBr⟩ := hb
  obtain ⟨A, hA, hAr, hFA⟩ : ∃ A ∈ HonestBlocks r, A.root = a.root ∧
      Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j p).F A := by
    rcases source with ⟨_, ⟨A, hA, rfl⟩, hAr⟩ | hFa
    · exact ⟨A, sub hA.1, hAr, hA.2.mono sub⟩
    · exact anc_of_runExtends clean.1 clean.2
        (sub (Store.cache_invariants _ _ _ _ hr).1) rfl hFa
  have hAB := local' (honest_anc_of_runExtends clean.1 clean.2 hab hA hAr (sub hB) hBr) hB
  have hAst := anc_mem_left hAB hB
  have hFA' := local' hFA hAst
  exact frame_extends_of_runExtends (honestBlocks_root_inj clean) hr sub
    ⟨eraseBlock A, ⟨A, ⟨hAst, hFA'⟩, rfl⟩, hAr⟩
    ⟨eraseBlock B, ⟨B, ⟨hB, hFA'.trans hAB⟩, rfl⟩, hBr⟩ hab

/-- A non-PENDING prefix can stop at its viable beacon or proceed through a
viable child binding its status. An equal-root row only witnesses the beacon. -/
private theorem outage_stopping_witness {r : (epbsSystem ep V).Run}
    (clean : CleanRun r) (hfail : FaultyShort r)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hj : HonestCut r y (j + 1)) {a : Node}
    (rows : ∀ row, HonestRow r j row → CompatibleNodes r a ⟨row.T, .pending⟩)
    (hs : a.status ≠ .pending) :
    let Φ := eraseFrame ℓ.frame
    ∀ B ∈ Φ.tree, B.root = a.root →
      B ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds B C a.status := by
  let st := fgBeforeCall r y j p
  have hr := reachable_fgBeforeCall (r := r) y j p
  have sub : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks clean.1 hj.1 hj.2
  have local' {A B : Beacon (Fintype.card V)} (h : Goldilocks.Anc (HonestBlocks r) A B) :
      B ∈ st.tree → st.Anc A B :=
    ProtocolBlocks.anc_of_anc_universe hr (honestBlocks_coherent clean) sub h
  intro Φ D hD hDr
  have hf : Φ = eraseFrame st.toFrame := congrArg eraseFrame (acCall_frame_eq_replay he hc)
  rw [hf] at hD ⊢
  obtain ⟨B, ⟨hB, hFB⟩, rfl⟩ := hD
  obtain ⟨ρ, status⟩ := a
  obtain rfl : B.root = ρ := hDr
  have ht : ∀ Y ∈ st.tree, ∀ row ∈ Y.fgPayload, HonestRow r j row → 0 < row.h →
      ∀ E ∈ st.tree, E.root = row.T → st.Anc E B ∨
        ∃ C ∈ st.tree, ChildBinds B C status ∧ st.Anc C E := by
    intro _ _ row _ hrow _ E hE hEr
    by_cases hsame : E.root = B.root
    · exact Or.inl (honestBlocks_root_inj clean (sub hE) (sub hB) hsame ▸ .refl)
    rcases rows row hrow with h | h <;> rw [← hEr] at h
    · obtain ⟨G, hG, hpath⟩ := runExtends_iff.mp h
      obtain ⟨_, C, hC, hbind, hstatus, hCE⟩ :=
        extends_child (honestBlocks_root_inj clean) (sub hB) hpath hsame
      have hheld := local' (honest_anc_of_runExtends clean.1 clean.2 ⟨G, hG, hCE⟩ hC rfl
        (sub hE) rfl) hE
      exact Or.inr ⟨C, anc_mem_left hheld hE, hstatus.resolve_left hs ▸ hbind, hheld⟩
    · exact Or.inl
        (local' (honest_anc_of_runExtends clean.1 clean.2 h (sub hE) rfl (sub hB) rfl) hB)
  rcases viable_or_child hr (certRows_beforeCall clean hfail hj p) 0 ht hB
      (Store.entry_input hr B.root).1 with
    hV | ⟨C, hC, hbind, E, hE, hCE, _, hV, _⟩
  · exact Or.inl ⟨B, ⟨hB, hFB, hV⟩, rfl⟩
  · have hFC := hFB.tail ⟨hB, hC, hbind.1⟩
    exact Or.inr ⟨eraseBlock C, ⟨⟨C, ⟨hC, hFC⟩, rfl⟩, anc_erase (Goldilocks.Anc.restrict .refl hFC),
      eraseBlock E, ⟨E, ⟨hE, hFC.trans hCE⟩, rfl⟩, ⟨E, ⟨hE, hFC.trans hCE, hV⟩, rfl⟩,
      anc_erase (Goldilocks.Anc.restrict hFC hCE)⟩, hbind⟩

/-- Finality is genesis or is named by an honest FG row in the replay, which
supplies its comparability with the prefix. -/
theorem outage_finalized_compatible {r : (epbsSystem ep V).Run}
    (clean : CleanRun r) (hfail : FaultyShort r)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hj : HonestCut r y (j + 1)) {a : Node}
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (locks : OutageLiveFastCompatible r a j) :
    CompatibleNodes r a ⟨ℓ.frame.F.root, .pending⟩ := by
  rw [acCall_frame_eq_replay he hc]
  rcases (certRows_beforeCall clean hfail hj p).cache_row (reachable_fgBeforeCall (r := r) y j p)
    _ (Or.inr rfl) with hg | ⟨_, _, _, _, _, row, _, ⟨hT, _⟩, hrow⟩
  · exact Or.inr (hg ▸ genesis)
  · exact hT ▸ outage_honest_row_compatible clean locks hrow

open Classical in
/-- Every target written by a successful regular call is below its confirmation;
targets inherited from `live` already pass the input domain check. -/
private theorem regular_lock_targets_ready {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} {x : Node}
    (hR : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hc : Confirmation.getConfirmation Φ s { A.headView Φ s ⊤ with
      support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support } = some x)
    (ready : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ x → ReadyPayload B A.holds A.sampled id) :
    ∀ l ∈ (AC.regular sp A Φ t s).locks, FullReadyIn Φ A l.target := by
  intro l hl
  unfold AC.regular at hl
  dsimp only at hl
  rw [hc] at hl
  dsimp only at hl
  refine fullReadyIn_iff.mpr fun hs B hB hBr => ?_
  -- a fresh target is the deepest node below the result with some property
  have fresh {f : Node → Prop} {g : Node → Lock} (hg : ∀ z, (g z).target = z)
      (hf : ∀ z, f z → Extends Φ z x)
      (h : l ∈ ((Confirmation.deepest Φ f).map g).toList) :
      ReadyPayload B A.holds A.sampled id := by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
    rw [hg] at hs hBr
    refine ready B hB ?_
    rw [show (⟨B.root, .full⟩ : Node) = z by cases z; cases hs; cases hBr; rfl]
    exact hf z (Confirmation.deepest_spec hz).1
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · exact fresh (fun _ => rfl) (fun _ h => h.1.2.2.1) hl
    · exact fresh (fun _ => rfl) (fun _ h => h.1.2.2.1) hl
  · obtain ⟨-, -, -, -, -, -, -, ⟨C, hC, hCr, hp | ⟨hf, -⟩⟩, -⟩ := AC.mem_live hl
    · rw [hs] at hp; cases hp
    · obtain rfl : C = B := hR hC.1 hB (hCr.trans hBr.symm)
      exact hf hs

/-- An interval awake to its end contains no restart after its start. -/
private theorem outage_last_restart_le_of_awake {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat} {t w : Time}
    (hj : r.2.events[j]? = some (.tick y t)) (awake : r.2.point.AwakeOnClosed y w (evtTime r j)) :
    ∀ u, lastRestart r y j = some u → u ≤ w := by
  intro u h
  obtain ⟨i, hij, hi, rfl⟩ := lastRestart_some h
  obtain ⟨q, hq⟩ := Family.restart_event hv hi
  rw [evtTime_of_getElem hj] at awake
  have hne : i ≠ j := by
    rintro rfl
    cases hj.symm.trans hq
  rw [evtTime_of_getElem hq]
  exact WithBot.coe_le_coe.mp ((le_restartTime_atCut hv y j i (hij.lt_of_ne hne) q hq).trans
    (restart_le_of_awake_tick hv hj awake))

open Classical ProtocolBlocks in
/-- A regular gate whose resolution cutoff `ts s + 2Δ` is by the stop, of a caller honest and awake
since `w ≤ ts s`: FG already covers the prefix, or the holder casts certify the actual result above
it, the readiness of every written lock, and strict readiness of the FULL prefix below it. A
supporting honest HEAD supplies the envelopes and availability, even if its own target is strictly
above the regular result. -/
theorem outage_prefix_gate_result_of_awake {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {σ s j : Nat} {a P : Node} {y : V} {w : Time}
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P)
    (below : RunExtends r a P) (later : σ < s)
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (G : RegularGate r y j s e ℓ)
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hw₀ : 0 ≤ w) (hw : w ≤ 4 * r.1.ΔAC * s) (hd : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ b₀)
    (awake : r.2.point.AwakeOnClosed y w (evtTime r j))
    (honest : ∀ u ≤ evtTime r j, r.2.point.HonestAt y u) :
    let p := Family.params (Reads.atCut r y j)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ x, Confirmation.Candidate Φ s a ∧ Confirmation.getConfirmation Φ s
        { A.headView Φ s ⊤ with support := (A.headView Φ s (.of (p.ts s + 2 * p.Δ))).support } =
          some x ∧ Extends Φ a x ∧ (∀ l ∈ e.acPost.locks, FullReadyIn Φ e.acPost l.target) ∧
        ∀ D ∈ Φ.tree, Extends Φ ⟨D.root, .full⟩ a →
          ReadyPayload D e.acPre.holds (fun b => ∃ τ < evtTime r j,
            (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id := by
  intro p A Φ
  have hv := clean.1
  let d := evtTime r j
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let R := (r.2.point.retain d).readyAt c d
  let O := ((r.2.point.retain d).awakeIn (max 0 (d - η)) d \ R) ∪ r.2.point.faultyAt d
  let K := r.2.sel (.c1 s)
  let H := K.filter fun k => r.2.key k ∈ R
  let B := K.filter fun k => r.2.key k ∈ O
  let u := 4 * r.1.ΔAC * s + r.1.ΔAC
  have hΔ := r.1.ΔAC_pos
  have ht : d = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := evtTime_of_getElem G.tick
  have hj := (List.getElem?_eq_some_iff.mp G.tick).1
  have hH : HonestCut r y (j + 1) := ⟨hj, honest _ le_rfl⟩
  have hdh : d ≤ r.2.horizon := (evtTime_bounds hv hj).2
  have hud : u ≤ d := by rw [ht]; dsimp only [u]; linarith
  have hprev : max 0 (d - η) ≤ 4 * r.1.ΔAC * ↑(s - 1) := by
    have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one, ht]
    refine max_le (mul_nonneg (by linarith) (sub_nonneg.mpr (by exact_mod_cast later.pos))) ?_
    dsimp only [η]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hΔ.le]
  have hprevs : max 0 (d - η) ≤ 4 * r.1.ΔAC * s :=
    hprev.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s 1) (by linarith))
  have hwu : max u w = u := max_eq_left (hw.trans (le_add_of_nonneg_right hΔ.le))
  have hc : r.2.cutTime j ≤ d := cutTime_le hv (Nat.le_succ j) hj
  have hcount : B.card < H.card := (outage_vote_signer_counts hout s d hdh
    (committee_nonempty hv hn s) ⟨hprevs.trans (le_add_of_nonneg_right hΔ.le), hud⟩).1
  have hready (k) (hk : k ∈ H) : (r.2.point.retain d).Ready c (r.2.key k) d :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2
  have hh (k) (hk : k ∈ H) (t : Time) (ht : t ≤ d) : r.2.point.HonestAt (r.2.key k) t :=
    fun hf => (hready k hk).1 (r.2.point.faultyAt_mono ht hf)
  have hcastWake : max 0 (d - c - 1) ≤ 4 * r.1.ΔAC * ↑(s - 1) := by
    refine (max_le_max_left 0 ?_).trans hprev
    linarith [show η - 1 ≤ c from le_max_right _ _]
  have haw := hv.tick_awake _ _ (List.mem_of_getElem? G.tick)
  have hparts : (A.headView Φ s ⊤).participants ⊆ H ∪ B := by
    refine (outage_declaration_signers hv (y := y) hj.le (fun v hv' => ?_) hprevs hc).1
    obtain ⟨t, hvt, hvs⟩ := AC.mem_headView_held (A := A) (Φ := Φ) (cut := ⊤) hv'
    exact ⟨hvs, Or.inl (List.mem_map.mpr
      ⟨(v, t), (tick_first_payload_state hv G.tick haw G.log).2.2.2 ▸ hvt, rfl⟩)⟩
  have restart := outage_last_restart_le_of_awake hv G.tick awake
  have early : max u w + r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    rw [hwu]; dsimp only [u]; linarith
  have call : (4 * r.1.ΔAC * s + 2 * r.1.ΔAC : Time) ≤ d := by rw [ht]; linarith
  rcases regular_gate_cover_or_result_of_holder_casts hv clean.2 pre G.tick haw G.log G.cut
      ⟨hj.le, honest _ hc⟩ (honest _ le_rfl) restart hw₀ (early.trans hd) early call compare hcount
      (fun k hk => hh k hk _ hc) hparts G.heads G.envelopes
      (fun k hk => outage_prefix_seat_cast hv kernel origin below later (Finset.mem_filter.mp hk).1
        (by omega) (hud.trans hdh) ((le_max_left u w).trans ((le_add_of_nonneg_right hΔ.le).trans
          (early.trans hd))) (hh k hk _ hud)
        (fun t ht htu => (hready k hk).2 t (hcastWake.trans ht) (htu.trans hud))) with
    h | ⟨x, hcan, hx, hax, v, i, hem, hiu, hxv⟩
  · exact Or.inl h
  have line : ∀ D ∈ Φ.tree, Extends Φ ⟨D.root, .full⟩ x → ReadyPayload D e.acPre.holds
      (fun b => ∃ τ < evtTime r j,
        (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id := by
    rintro _ ⟨D, hD, rfl⟩ hDx
    obtain ⟨q, hq, hqv, hon⟩ := emittedAt_iff.mp hem
    have hDH : D ∈ HonestBlocks r := by
      rw [G.frame] at hD
      exact honestBlocks_of_cut hv ⟨hj.le, honest _ hc⟩ hD.1
    obtain ⟨P, k, hb, hav, hsource⟩ := full_source_of_head_tally_run hv clean.2 hq hqv
      ((head_cast_sends hv hq hqv).2.1 ▸ hon) hiu (hud.trans hdh) hDH
      (runExtends_of_call hv hH G.log G.cut (hDx.trans hxv))
    exact full_ready_pre_tick_of_service hv (relayed_of_valid hv).1 pre hb hav hsource G.tick haw
      G.log (G.envelopes D hD P hb) (honest _ le_rfl) hw₀ restart (early.trans hd)
      (early.trans call) awake
  have hR : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree := by
    dsimp only [Φ]
    rw [acCall_frame_eq_replay G.log G.cut]
    exact AC.erase_injOn (reachable_fgBeforeCall (r := r) y j 0)
  obtain ⟨henv, hobs⟩ := entry_payload_step hv y (List.mem_of_getElem? G.log)
  refine Or.inr ⟨x, hcan, hx, hax, fun l hl => ?_, fun D hD hDa => line D hD (hDa.trans hax)⟩
  refine (regular_lock_targets_ready hR hx (fun D hD hDx => ?_) l (G.locks ▸ hl)).mono henv hobs
  obtain ⟨P, hp, hb, τ, _, hτ⟩ := line D hD hDx
  exact ⟨P, hp, hb, τ, hτ⟩

open Classical ProtocolBlocks in
/-- Unless FG covers the prefix at the writer, each row required for arming is the result of an
earlier pre-stop gate, retained through the writer and still on the line in its current frame. -/
private theorem outage_writer_saved_rows {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {σ s j : Nat} {a P : Node} {y : V}
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P) (below : RunExtends r a P)
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (G : RegularGate r y j s e ℓ)
    (cover : ¬ RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hFa : RunExtends r ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ a) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := outageWinStart sp b₀ r.2.horizon
    b₀ ≤ r.2.horizon → sp.ts σ ≤ T → coverLabel sp b₀ - 1 ≤ s → s ≤ coverLabel sp b₀ →
    r.2.point.AwakeOnClosed y w (evtTime r j) → (∀ u ≤ evtTime r j, r.2.point.HonestAt y u) →
    ∀ m : Int, (s : Int) - ep.k < m → m < s → ∃ x,
      (eraseState e.acPre).saved m = some x ∧ Extends (eraseFrame ℓ.frame) a x := by
  intro sp w horizon hσ hs₀ hs₁ awake honest m hm₀ hm₁
  have hv := clean.1
  have hj := (List.getElem?_eq_some_iff.mp G.tick).1
  have hH : HonestCut r y (j + 1) := ⟨hj, honest _ le_rfl⟩
  have hks : ep.k < coverLabel sp b₀ := by
    obtain ⟨hT, hlag, _, _⟩ := hout.1
    change T + ((4 * ep.k + 6 : Nat) : Time) * sp.Δ ≤ b₀ at hlag
    push_cast at hlag
    exact (armed_label_lt (sp := sp) (σ := σ) hT hlag hσ).2
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
  have hq₁ : q < s := by omega
  obtain ⟨hσq, hq, hgStop, i, hij, f, κ, G'⟩ :=
    outage_saved_row_logged hv hout hn G.tick horizon hσ hs₀ hs₁ hm₀ hq₁ awake (honest _ le_rfl)
  have hw := (outage_saved_row_window hout hn horizon hσ hs₀ hs₁ hm₀ hq₁).2.2.1
  have hijt := evtTime_mono hv hij.le hj
  have hFi := finalized_pending_runExtends hv clean.2 hij.le (honestCut_of_le hv (Nat.le_succ j) hH)
  rcases outage_prefix_gate_result_of_awake clean hout hn pre kernel origin below hσq G'
      (Or.inr (hFi.trans hFa)) (outage_source_deadline hout hn horizon).1 hw
      (by linarith [r.1.ΔAC_pos]) (fun u hwu hui => awake u hwu (hui.trans hijt))
      (fun u hu => honest u (hu.trans hijt)) with hf | ⟨x, _, hresult, hax, _, _⟩
  · exact (cover (hf.trans hFi)).elim
  obtain ⟨_, ⟨B, hB, rfl⟩, _, hroot, _⟩ := (Confirmation.deepest_spec hresult).1.1
  rw [G'.frame] at hB
  have no : ∀ k, i < k → k < j → ∀ u, r.2.events[k]? ≠ some (.restart y u) := fun k hik hkj u hk => by
    have h1 := WithBot.coe_le_coe.mp ((le_restartTime_atCut hv y j k hkj u hk).trans
      (restart_le_of_awake_tick hv G.tick (evtTime_of_getElem G.tick ▸ awake)))
    have h2 := evtTime_mono hv hik.le (List.getElem?_eq_some_iff.mp hk).1
    rw [evtTime_of_getElem hk, evtTime_of_getElem G'.tick] at h2
    have h3 := hw.trans (le_add_of_nonneg_right (show (0 : Time) ≤ 6 * r.1.ΔAC by linarith [r.1.ΔAC_pos]))
    have h4 : (4 * r.1.ΔAC * q + 6 * r.1.ΔAC : Time) ≤ 4 * r.1.ΔAC * q := (h2.trans h1).trans hw
    linarith [r.1.ΔAC_pos]
  refine ⟨x, regular_result_at_later_gate hv hq hij no G' G hresult,
    outage_call_extends clean G.log G.cut hH ⟨B, ?_, hroot⟩ (runExtends_of_call hv
      (honestCut_of_le hv (by omega) hH) G'.log G'.cut hax) (Or.inr (by rwa [G.frame]))⟩
  exact (fgBeforeCall_tree_bounds y j 0).1 (store_tree_mono_le (r := r) (v := y) hij.le hj.le hB.1)

open Classical ProtocolBlocks in
/-- A slow lock already held at the selected writer's first call has a pre-stop
regular origin, even when the writer itself runs after the stop. -/
private theorem outage_writer_prior_slow_compatible {r : (epbsSystem ep V).Run}
    {T b₀ b₁ : Time} (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) {y : V} {j s σ : Nat} {a P : Node}
    (kernel : PrefixKernel r b₀) (source : OriginBy r b₀ σ P) (below : RunExtends r a P)
    (hj : HonestCut r y j)
    (tick : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)))
    (label : s ≤ coverLabel (clock ep (Model.pubOf r.1) hn) b₀)
    {l : Lock} (hl : l ∈ (Reads.atCut r y j).node.ac.locks) (slow : l.fast = false) :
    CompatibleNodes r a l.target := by
  obtain ⟨i, hij, q, hq, _, _, opt, x, hx, hlocal⟩ := writer_atCut y j l hl
  have hi : HonestCut r y (i + 1) := honestCut_of_le clean.1 (by omega) hj
  obtain ⟨hk, hx⟩ : q.kind = .regular ∧ _ := (Compat.confirms_iff.mp hx).resolve_right
    (fun h => by rw [slow] at opt; exact Bool.false_ne_true (opt h.1))
  obtain ⟨t, m, htick, _, hs, ht, _⟩ := regularTally_native
    ((mem_talliesAt_iff clean.1).trans (by simp only [tallyDelta_eq]))
    (fun {e} he {ℓ} hℓ => eventLog_ac_step r clean.1 he hℓ) hq hk
  rw [hs] at ht
  have hit : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * (m + 1 : Nat) + 2 * r.1.ΔAC)) :=
    ht ▸ htick
  have pre := outage_earlier_regular_pre_stop hout clean.1 hn hij hit tick label
  obtain ⟨p, e, he, hqe⟩ := (mem_talliesAt_iff clean.1).mp hq
  obtain ⟨ℓ, hcut⟩ := tallyDelta_ac he hqe
  have hsub := store_subset_honestBlocks clean.1 hj.1 hj.2
  obtain ⟨B, hB, -⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).2.2.1 l hl
  exact kernel.compatible_below_origins clean source
    (originBy_iff.mpr ⟨y, i, p, hi.1, pre, hi.2,
      SlottedConfirmation.of_regular he hcut (tallyDelta_eq e ▸ hqe) hk rfl hx⟩)
    below (runExtends_of_local hsub (hsub hB) hlocal)

/-- A node rooted in the frame of a call is held by the store before the call. -/
theorem held_of_frame_root {r : (epbsSystem ep V).Run} {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hℓ : e.cut = .ac ℓ) {a : Node}
    (h : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = a.root) :
    ∃ B ∈ (fgBeforeCall r y j p).tree, B.root = a.root := by
  rw [acCall_frame_eq_replay he hℓ] at h
  obtain ⟨_, ⟨B, hB, rfl⟩, hBr⟩ := h
  exact ⟨B, hB.1, hBr⟩

/-- **The anchor of a call is comparable with a node of the call's line that every stored lock is
compatible with**: the anchor is the finalized tip or a live target, below a stored lock. -/
theorem outage_call_anchor_comparable {r : (epbsSystem ep V).Run} (clean : CleanRun r) {y : V}
    {j p : Nat} (hj : HonestCut r y (j + 1)) {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hc : e.cut = .ac ℓ) {a : Node}
    (hFa : Extends (eraseFrame ℓ.frame) ⟨(eraseFrame ℓ.frame).F.root, .pending⟩ a)
    (stored : ∀ l ∈ e.acPre.locks, CompatibleNodes r a l.target) :
    let anchor := AC.anchor (Family.params (Reads.atCut r y j)) (eraseState e.acPre)
      (eraseFrame ℓ.frame) (evtTime r j)
    Extends (eraseFrame ℓ.frame) a anchor ∨ Extends (eraseFrame ℓ.frame) anchor a := by
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hf := acCall_frame_eq_replay he hc
  have root := root_of_extends ⟨_, by rw [hf]; exact AC.erase_F_mem hr, rfl⟩ hFa
  refine AC.anchor_comparable hFa fun l hl => ?_
  obtain ⟨k, hk, _, hkr, _, _, _, _, hdown⟩ := AC.mem_live hl
  refine comparable_of_extends (by rw [hf]; exact AC.erase_injOn hr) ((stored k hk).imp ?_ ?_) hdown
  · exact fun h => outage_call_extends clean he hc hj (held_of_frame_root he hc hkr) h (Or.inl root)
  · exact fun h => outage_call_extends clean he hc hj (held_of_frame_root he hc root) h (Or.inl hkr)

/-- Protection of `a` by `seed` before the log index `p` of event `j`: finality covers `a`, or
the state `A` holds the seed lock with a target above `a` and every target of the seed's slot is
ready in the replayed frame. -/
private def OutageArmed (r : (epbsSystem ep V).Run) (y : V) (j p : Nat) (a : Node) (seed : Lock)
    (A : State (Fintype.card V)) : Prop :=
  RunExtends r a ⟨(fgBeforeCall r y j p).F.root, .pending⟩ ∨
    (∃ x, RunExtends r a x ∧ { seed with target := x } ∈ A.locks) ∧
      ∀ l ∈ A.locks, l.slot = seed.slot →
        FullReadyIn (eraseFrame (fgBeforeCall r y j p).toFrame) A l.target

/-- FG calls only restrict the frame to a later finalized subtree: protection passes to a later
index with the same locks and larger payload pools. -/
private theorem OutageArmed.later {r : (epbsSystem ep V).Run} (clean : CleanRun r) {y : V}
    {j p q : Nat} (hj : HonestCut r y (j + 1)) (hpq : p ≤ q) {a : Node} {seed : Lock}
    {A B : State (Fintype.card V)} (h : OutageArmed r y j p a seed A) (locks : B.locks = A.locks)
    (envelopes : ∀ x ∈ A.envelopes, x ∈ B.envelopes)
    (observations : ∀ x ∈ A.observations, x ∈ B.observations)
    (held : ∀ l ∈ A.locks, ∃ X ∈ (fgBeforeCall r y j p).tree, X.root = l.target.root) :
    OutageArmed r y j q a seed B := by
  have hr (k : Nat) := reachable_fgBeforeCall (r := r) y j k
  have sub (k : Nat) := fgBeforeCall_honestBlocks clean.1 hj.1 hj.2 (p := k)
  obtain ⟨grow, hF⟩ := fgBeforeCall_mono (r := r) y j hpq
  refine h.imp (fun h => h.trans (runExtends_pending_of_anc (honestChildBinds clean.1 clean.2)
    (sub p (Store.cache_invariants _ _ _ _ (hr p)).1) (hF.mono (sub q)) .pending))
    fun ⟨hx, ready⟩ => ⟨locks ▸ hx, fun l hl hs => fullReadyIn_iff.mpr fun hf X hX hXr => ?_⟩
  rw [locks] at hl
  exact fullReadyIn_iff.mp ((ready l hl hs).mono envelopes observations) hf X
    (erase_frame_back (hr p) (hr q) grow hF (held l hl) hX hXr) hXr

/-- The payload pools before an index of an event, and at its end, contain those of the event's
cut and of the output of every earlier call. -/
private theorem pools_forward {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (y : V)
    (j : Nat) :
    let grown := fun (k : Nat) (A : State (Fintype.card V)) =>
      ((∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ A.envelopes) ∧
        ∀ x ∈ (Reads.atCut r y j).node.ac.observations, x ∈ A.observations) ∧
      ∀ m < k, ∀ e, (eventLog r y j)[m]? = some e →
        (∀ x ∈ e.acPost.envelopes, x ∈ A.envelopes) ∧
          ∀ x ∈ e.acPost.observations, x ∈ A.observations
    grown (eventLog r y j).length (Reads.atCut r y (j + 1)).node.ac ∧
      ∀ p e, (eventLog r y j)[p]? = some e → grown p e.acPre := by
  refine eventLog_payload_forward (r := r) y j (P := fun k es os =>
    ((∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ es) ∧
      ∀ x ∈ (Reads.atCut r y j).node.ac.observations, x ∈ os) ∧
    ∀ m < k, ∀ e, (eventLog r y j)[m]? = some e →
      (∀ x ∈ e.acPost.envelopes, x ∈ es) ∧ ∀ x ∈ e.acPost.observations, x ∈ os)
    ⟨⟨fun _ h => h, fun _ h => h⟩, fun _ h => (Nat.not_lt_zero _ h).elim⟩ ?_
  intro p e he ⟨⟨h₀, h₁⟩, hm⟩
  obtain ⟨henv, hobs⟩ := entry_payload_step hv y (List.mem_of_getElem? he)
  refine ⟨⟨fun x hx => henv x (h₀ x hx), fun x hx => hobs x (h₁ x hx)⟩, fun m hmp f hf => ?_⟩
  rcases (Nat.lt_succ_iff.mp hmp).lt_or_eq with h | rfl
  · exact ⟨fun x hx => henv x ((hm m h f hf).1 x hx), fun x hx => hobs x ((hm m h f hf).2 x hx)⟩
  · obtain rfl := Option.some.inj (he.symm.trans hf)
    exact ⟨fun _ h => h, fun _ h => h⟩

open Classical in
/-- The setting in which the slow lock `seed`, written by `y` at the regular gate in event `i`, is
carried up to event `j`: the gate's slot is in the arming window after the source read, event `j`
is in the window and before the lock's expiry, and the lines hold for the events before `j`. -/
private structure SeedCarry (r : (epbsSystem ep V).Run) (hn : 0 < (Model.pubOf r.1).n)
    (T b₀ b₁ : Time) (a : Node) (seed : Lock) (y : V) (i j : Nat) : Prop where
  genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a
  tick : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * seed.slot + 6 * r.1.ΔAC))
  later : T < 4 * r.1.ΔAC * seed.slot
  window : ProtocolBlocks.outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon ≤
    4 * r.1.ΔAC * seed.slot
  honest : HonestCut r y (j + 1)
  before : evtTime r j ≤
    ProtocolBlocks.outageWinEnd (clock ep (Model.pubOf r.1) hn) b₁ r.2.horizon
  live : (clock ep (Model.pubOf r.1) hn).slot (evtTime r j) ≤ seed.expiry
  fast : OutageLiveFastCompatible r a j
  line : OutageHolderLine (r := r) hn T b₀ b₁ a j

namespace SeedCarry

variable {r : (epbsSystem ep V).Run} {hn : 0 < (Model.pubOf r.1).n} {T b₀ b₁ : Time} {a : Node}
  {seed : Lock} {y : V} {i j p : Nat}

private theorem mono (hv : (epbsSystem ep V).Valid r)
    (C : SeedCarry r hn T b₀ b₁ a seed y i j) {k : Nat} (hk : k ≤ j) :
    SeedCarry r hn T b₀ b₁ a seed y i k where
  genesis := C.genesis
  tick := C.tick
  later := C.later
  window := C.window
  honest := honestCut_of_le hv (Nat.succ_le_succ hk) C.honest
  before := (evtTime_mono hv hk C.honest.1).trans C.before
  live := (Family.params_slot_mono (L := Reads.atCut r y k)
    (evtTime_mono hv hk C.honest.1)).trans C.live
  fast := C.fast.mono hk
  line := C.line.mono hk

private theorem slot_lt (hv : (epbsSystem ep V).Valid r)
    (C : SeedCarry r hn T b₀ b₁ a seed y i j) (hij : i ≤ j) :
    seed.slot < (Family.params (Reads.atCut r y j)).slot (evtTime r j) :=
  outage_writer_slot_lt hv C.tick (by push_cast; ring) hij C.honest.1

open Classical in
/-- Fewer than half of the seats can unlock `a` at a call after the writer, even if the attempt
emits no HEAD: every other seat's vote of the preceding slot is a holder's earlier cast, which the
holder line puts above `a`. -/
private theorem unlock_count (C : SeedCarry r hn T b₀ b₁ a seed y i j) (clean : CleanRun r)
    (hout : OutagePolicy r T b₀ b₁) (hij : i ≤ j)
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} {A : State (Fintype.card V)}
    (he : (eventLog r y j)[p]? = some e) (hℓ : e.cut = .ac ℓ)
    (hinput : (A = eraseState e.acPre ∧ ℓ.call ≠ .restart) ∨ ∃ self,
      AC.tryHead (Family.params (Reads.atCut r y j)) A (eraseFrame ℓ.frame) (evtTime r j) self =
        (e.acPost, ℓ.emits))
    (hFa : RunExtends r ⟨ℓ.frame.F.root, .pending⟩ a) :
    let sp := Family.params (Reads.atCut r y j)
    let Φ := eraseFrame ℓ.frame
    let D := AC.views sp A Φ (evtTime r j) false
    2 * (D.participants.filter fun k =>
      1 < (D.held.filter fun v => v.signer = k).card ∨ ∃ v ∈ D.support, v.signer = k ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize := by
  intro sp Φ D
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  let t := evtTime r j
  let s := sp.slot t - 1
  let z := ProtocolBlocks.outageWinEnd (clock ep (Model.pubOf r.1) hn) b₁ r.2.horizon
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let R := (r.2.point.retain z).readyAt c z
  let B := (r.2.sel (.c1 s)).filter fun k => r.2.key k ∈
    ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
  have hj := C.honest.1
  have hslot : seed.slot < sp.slot t := C.slot_lt hv hij
  have hts : 4 * r.1.ΔAC * (seed.slot : Time) ≤ 4 * r.1.ΔAC * s :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_sub_one_of_lt hslot) (by linarith)
  have hem := List.mem_of_getElem? he
  have hmono : A.heads ⊆ e.acPost.heads := by
    rcases hinput with ⟨rfl, hc⟩ | ⟨self, hstep⟩
    · obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hem hℓ
      have h := (AC.headStep_step e.acPre ℓ.frame (evtTime r j) self ℓ.call hc).1
      rw [hstep] at h
      exact fun x hx => (AC.headStep_iff.mp h).1 x hx
    · have h := (AC.headStep_tryHead A Φ t self).1
      rw [show AC.tryHead _ A Φ t self = _ from hstep] at h
      exact fun x hx => (AC.headStep_iff.mp h).1 x hx
  have backed : ∀ v ∈ D.held, v.slot = s ∧ (Reads.atCut r y (j + 1)).node.ac.heads.counts v :=
    fun v hv' => (AC.views_held_counts hv').imp_right fun h =>
      AC.counts_mono h fun x hx => entry_heads_cut hv y hem x (hmono hx)
  have lower : max 0 (z - η) ≤ 4 * r.1.ΔAC * s :=
    (outage_window_start_le hout hn hv.horizon_nonneg).trans (C.window.trans hts)
  obtain ⟨parts, emits⟩ := outage_declaration_signers hv hj backed lower C.before
  have hbefore : 4 * r.1.ΔAC * s + r.1.ΔAC < t := by
    have h := (ProtocolBlocks.ts_le_iff_le_slot sp (evtTime_bounds hv hj).1 (sp.slot t)).2 le_rfl
    change 4 * r.1.ΔAC * (sp.slot t : Int) ≤ t at h
    rw [show (sp.slot t : Int) = s + 1 by dsimp only [s]; omega] at h
    linarith
  have count := (outage_vote_signer_counts hout s z (ProtocolBlocks.outageWinEnd_le_horizon ..)
    (committee_nonempty hv hn s) ⟨lower.trans (le_add_of_nonneg_right hΔ.le),
      hbefore.le.trans C.before⟩).2
  refine AC.unlock_count_lt_of_holders (sp := sp) (opponents := B)
    (count.trans_eq (Compat.headCommittee_card hv s)) ?_ ?_
  · intro k _ hB v hv' v' hv'' hk hk'
    obtain ⟨m, _, hm⟩ := emits v hv' (hk ▸ hB)
    obtain ⟨m', _, hm'⟩ := emits v' hv'' (hk' ▸ hB)
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) v v' m m' hm hm'
      (hk.trans hk'.symm) ((backed v hv').1.trans (backed v' hv'').1.symm)
  · rintro _ _ hB v hs rfl
    obtain ⟨hheld, hroot⟩ := views_support_held_root hs
    obtain ⟨m, _, hm⟩ := emits v hheld hB
    have ready := (Finset.mem_filter.mp ((Finset.mem_union.mp
      (parts (Finset.mem_image_of_mem _ hheld))).resolve_right hB)).2
    have hvs := (backed v hheld).1
    have hend := (emittedAt_time hv hm).2
    rw [hvs] at hend
    have hmj := lt_of_evtTime_lt hv (emittedAt_lt_length hv hm) (hend.trans_lt hbefore)
    have hts' : 4 * r.1.ΔAC * (seed.slot : Time) ≤ 4 * r.1.ΔAC * v.slot := hvs ▸ hts
    exact Or.inl (outage_call_extends clean he hℓ C.honest (held_of_frame_root he hℓ hroot)
      (C.line m hmj v hm ready (C.later.trans_le hts') (C.window.trans hts')
        ((evtTime_mono hv hmj.le hj).trans C.before)) (Or.inr hFa))

/-- At an AC call finality covers `a`, or `a` is on the call's line and in its domain, below the
seed lock's target. -/
private theorem replay (C : SeedCarry r hn T b₀ b₁ a seed y i j) (clean : CleanRun r)
    (hfail : FaultyShort r) {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hc : e.cut = .ac ℓ)
    (h : OutageArmed r y j p a seed e.acPre) :
    let Φ := eraseFrame ℓ.frame
    RunExtends r a ⟨ℓ.frame.F.root, .pending⟩ ∨
      ∃ x, { seed with target := x } ∈ e.acPre.locks ∧
        RunExtends r ⟨ℓ.frame.F.root, .pending⟩ a ∧ Extends Φ ⟨Φ.F.root, .pending⟩ a ∧
        AC.domain (Family.params (Reads.atCut r y j)) (eraseState e.acPre) Φ Φ.tree a ∧
        Extends Φ a x := by
  intro Φ
  have hf := acCall_frame_eq_replay he hc
  rcases h with cover | ⟨⟨x, hax, hx⟩, ready⟩
  · exact Or.inl (by rwa [hf])
  have rows : ∀ row, HonestRow r j row → CompatibleNodes r a ⟨row.T, .pending⟩ :=
    fun _ => outage_honest_row_compatible clean C.fast
  refine (outage_armed_call_replay clean hfail C.honest p e he ℓ hc x hax hx rows
    (outage_finalized_compatible clean hfail he hc C.honest C.genesis C.fast)
    (fun eq hs B hB hBr => fullReadyIn_iff.mp
      (ready { seed with target := a } (eq.symm ▸ hx) rfl) hs B (hf ▸ hB) hBr)
    (fun hs => outage_stopping_witness clean hfail he hc C.honest rows hs)).imp_right ?_
  exact fun ⟨hFa, hLocal, hDomain, _⟩ => ⟨x, hx, hFa, hLocal, hDomain,
    outage_call_extends clean he hc C.honest (entry_lock_held clean.1 y j p e he _ hx) hax
      (Or.inr hFa)⟩

/-- One call after the writer keeps the protection: the armed lock carries over, and neither a
current-slot write nor another regular-phase write replaces the seed slot's ready targets. -/
private theorem call (C : SeedCarry r hn T b₀ b₁ a seed y i j) (clean : CleanRun r)
    (hfail : FaultyShort r) (hout : OutagePolicy r T b₀ b₁) (later : i < j ∨ i = j ∧ 0 < p)
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    (h : OutageArmed r y j p a seed e.acPre) : OutageArmed r y j p a seed e.acPost := by
  have hv := clean.1
  have hij : i ≤ j := by omega
  obtain cover | ⟨⟨x, hax, hx⟩, ready⟩ := id h
  · exact Or.inl cover
  have hem := List.mem_of_getElem? he
  cases hc : e.cut with
  | fg f =>
    obtain ⟨henv, hobs⟩ := entry_payload_step hv y hem
    have hl := eventLog_fg_locks hem hc
    exact Or.inr ⟨⟨x, hax, hl ▸ hx⟩, fun l hl' hs => (ready l (hl ▸ hl') hs).mono henv hobs⟩
  | ac ℓ =>
    have hf := acCall_frame_eq_replay he hc
    rcases C.replay clean hfail he hc h with cover | ⟨x, hx, hFa, hLocal, hDomain, hax⟩
    · exact Or.inl (by rwa [hf] at cover)
    have hr := reachable_fgBeforeCall (r := r) y j p
    obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hem hc
    have carried := AC.step_keeps_armed_lock (pre := e.acPre) (Ψ := ℓ.frame) (t := evtTime r j)
      self ℓ.call (hf.symm ▸ AC.erase_finite hr) (hf.symm ▸ AC.erase_injOn hr)
      (hf.symm ▸ AC.erase_F_mem hr) hLocal hDomain hx C.live hax fun U hU _ =>
        C.unlock_count clean hout hij he hc (hU.imp (fun ⟨hA, ht, _⟩ => ⟨hA, fun h => by
          rw [ht] at h; cases h⟩) fun h => ⟨self, h.trans hstep⟩) hFa
    rw [hstep] at carried
    obtain ⟨z, haz, hz⟩ := carried
    refine Or.inr ⟨⟨z, runExtends_of_call hv C.honest he hc haz, hz⟩, ?_⟩
    rw [← hf] at ready ⊢
    exact entry_keeps_ready_target_of_tick hv he hc (C.slot_lt hv hij).ne
      (fun hs ht => outage_after_writer_not_regular_tick hv C.tick (by push_cast; ring) later
        (eventLog_tick_index he hc ht) hs) ready

/-- Protection at the start of a later event, or in the writer's output, holds before every
subsequent call of the event and at the next cut. -/
private theorem event (C : SeedCarry r hn T b₀ b₁ a seed y i j) (clean : CleanRun r)
    (hfail : FaultyShort r) (hout : OutagePolicy r T b₀ b₁)
    (first : i < j ∧ OutageArmed r y j 0 a seed (Reads.atCut r y j).node.ac ∨
      i = j ∧ ∃ f, (eventLog r y j)[0]? = some f ∧ OutageArmed r y j 0 a seed f.acPost) :
    OutageArmed r y (j + 1) 0 a seed (Reads.atCut r y (j + 1)).node.ac ∧
      ∀ p e, (eventLog r y j)[p]? = some e → Earlier i 0 j p →
        OutageArmed r y j p a seed e.acPre := by
  have hv := clean.1
  obtain ⟨poolsEnd, pools⟩ := pools_forward hv y j
  let P := fun (k : Nat) (ls : List Lock) => Earlier i 0 j k → ∀ A : State (Fintype.card V),
    A.locks = ls → ((∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ A.envelopes) ∧
        ∀ x ∈ (Reads.atCut r y j).node.ac.observations, x ∈ A.observations) →
      (∀ m < k, ∀ e, (eventLog r y j)[m]? = some e →
        (∀ x ∈ e.acPost.envelopes, x ∈ A.envelopes) ∧
          ∀ x ∈ e.acPost.observations, x ∈ A.observations) → OutageArmed r y j k a seed A
  have start : P 0 (Reads.atCut r y j).node.ac.locks := by
    intro h0 A hA cut _
    obtain ⟨_, h⟩ := first.resolve_right fun h => by rcases h0 with h' | ⟨_, h'⟩ <;> omega
    refine h.later clean C.honest le_rfl hA cut.1 cut.2 fun l hl => ?_
    simpa only [fgBeforeCall, List.take_zero, List.foldl_nil] using
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).2.2.1 l hl
  have step : ∀ p e, (eventLog r y j)[p]? = some e → P p e.acPre.locks →
      P (p + 1) e.acPost.locks := by
    intro p e he ih _ A hA _ prior
    have post : OutageArmed r y j p a seed e.acPost := by
      by_cases hp : Earlier i 0 j p
      · exact C.call clean hfail hout hp he (ih hp _ rfl (pools p e he).1 (pools p e he).2)
      obtain ⟨hij, f, hf, h⟩ := first.resolve_left fun h => hp (Or.inl h.1)
      obtain rfl : p = 0 := by_contra fun h => hp (Or.inr ⟨hij, Nat.pos_of_ne_zero h⟩)
      exact Option.some.inj (he.symm.trans hf) ▸ h
    exact post.later clean C.honest (Nat.le_succ p) hA (prior p (Nat.lt_succ_self p) e he).1
      (prior p (Nat.lt_succ_self p) e he).2 (entry_post_held hv y j he)
  obtain ⟨last, each⟩ := eventLog_locks_forward (P := P) start step
  have hlen : Earlier i 0 j (eventLog r y j).length := first.imp And.left
    fun ⟨h, f, hf, _⟩ => ⟨h, (List.getElem?_eq_some_iff.mp hf).1⟩
  have h := last hlen _ rfl poolsEnd.1 poolsEnd.2
  unfold OutageArmed at h ⊢
  rw [CallReplayFull] at h
  exact ⟨by simpa only [fgBeforeCall, List.take_zero, List.foldl_nil] using h,
    fun p e he hp => each p e he hp _ rfl (pools p e he).1 (pools p e he).2⟩

/-- Carry the writer's protection across cuts to the start of event `j`. -/
private theorem at_cut (C : SeedCarry r hn T b₀ b₁ a seed y i j) (clean : CleanRun r)
    (hfail : FaultyShort r) (hout : OutagePolicy r T b₀ b₁) (hij : i < j)
    {f : LogEntry (Family.params (Reads.atCut r y i))} (hf : (eventLog r y i)[0]? = some f)
    (armed : OutageArmed r y i 0 a seed f.acPost) :
    OutageArmed r y j 0 a seed (Reads.atCut r y j).node.ac := by
  suffices ∀ k, i + 1 ≤ k → k ≤ j → OutageArmed r y k 0 a seed (Reads.atCut r y k).node.ac from
    this j hij le_rfl
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    exact fun hkj => ((C.mono clean.1 (by omega)).event clean hfail hout
      (Or.inr ⟨rfl, f, hf, armed⟩)).1
  | succ k hk ih =>
    exact fun hkj => ((C.mono clean.1 (by omega)).event clean hfail hout
      (Or.inl ⟨hk, ih (by omega)⟩)).1

end SeedCarry

/-- Restrict the later FULL line to the writer frame. The writer already held the protected tip and
hence held its parents, even if later finality has clipped the line to a smaller subtree. Its strict
timestamps remain strict even if the later call has the same event time. -/
private theorem outage_call_line_ready_of_writer {r : (epbsSystem ep V).Run}
    (clean : CleanRun r) {y : V} {i j q p : Nat}
    (earlier : Earlier i q j p) (hj : HonestCut r y (j + 1))
    {f : LogEntry (Family.params (Reads.atCut r y i))}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {κ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hf : (eventLog r y i)[q]? = some f) (hκ : f.cut = .ac κ)
    (he : (eventLog r y j)[p]? = some e) (hℓ : e.cut = .ac ℓ) {a : Node}
    (root : ∃ A ∈ (eraseFrame κ.frame).tree, A.root = a.root)
    (ready : ∀ B ∈ (eraseFrame κ.frame).tree, Extends (eraseFrame κ.frame) ⟨B.root, .full⟩ a →
      ReadyPayload B f.acPre.holds (fun b => ∃ τ < evtTime r i,
        (⟨b.slot, b.root, b.payload⟩, τ) ∈ f.acPre.observations) id) :
    ∀ B ∈ (eraseFrame ℓ.frame).tree, Extends (eraseFrame ℓ.frame) ⟨B.root, .full⟩ a →
      ReadyPayload B e.acPre.holds (fun b => ∃ τ < evtTime r j,
        (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id := by
  have hv := clean.1
  have hij : i ≤ j := by rcases earlier with h | ⟨h, _⟩ <;> omega
  have hi := honestCut_of_le hv (Nat.succ_le_succ hij) hj
  have subS := fgBeforeCall_honestBlocks hv hi.1 hi.2 (p := q)
  have subU := fgBeforeCall_honestBlocks hv hj.1 hj.2 (p := p)
  have hr := reachable_fgBeforeCall (r := r) y i q
  have hF : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y i q).F (fgBeforeCall r y j p).F := by
    rcases earlier with hij | ⟨rfl, hqp⟩
    · have h₀ := (fgBeforeCall_F_anc (r := r) y q hij).2
      have h₁ := fgBeforeCall_mono (r := r) y j (Nat.zero_le p)
      exact (h₀.mono (h₁.1.trans subU)).trans (h₁.2.mono subU)
    · exact ((fgBeforeCall_mono (r := r) y i hqp.le).2).mono subU
  rintro _ ⟨B, hB, rfl⟩ hBa
  have run : RunExtends r ⟨B.root, .full⟩ a := runExtends_of_call hv hj he hℓ hBa
  rw [acCall_frame_eq_replay he hℓ] at hB
  obtain ⟨A, hA, hAr⟩ := held_of_frame_root hf hκ root
  have hBS := anc_mem_left (ProtocolBlocks.anc_of_anc_universe hr (honestBlocks_coherent clean) subS
    (honest_anc_of_runExtends hv clean.2 run (subU hB.1) rfl (subS hA) hAr) hA) hA
  have hBf : eraseBlock B ∈ (eraseFrame κ.frame).tree := by
    rw [acCall_frame_eq_replay hf hκ]
    exact ⟨B, ⟨hBS, ProtocolBlocks.anc_of_anc_universe hr (honestBlocks_coherent clean) subS
      (hF.trans (hB.2.mono subU)) hBS⟩, rfl⟩
  obtain ⟨P, ⟨u, hu⟩, hb, τ, ht, hτ⟩ := ready _ hBf
    (outage_call_extends clean hf hκ hi ⟨A, hA, hAr⟩ run (Or.inl ⟨_, hBf, rfl⟩))
  have grow : (∀ x ∈ f.acPre.envelopes, x ∈ e.acPre.envelopes) ∧
      ∀ x ∈ f.acPre.observations, x ∈ e.acPre.observations := by
    rcases earlier with hij | ⟨rfl, hqp⟩
    · obtain ⟨henv, hobs⟩ := entry_payload_step hv y (List.mem_of_getElem? hf)
      obtain ⟨env', obs'⟩ := (pools_forward hv y i).1.2 q (List.getElem?_eq_some_iff.mp hf).1 f hf
      obtain ⟨env'', obs''⟩ := payload_before_entry hv y j p e he
      exact ⟨fun x hx => env'' x (envelope_mono r.2 hv y hij (Nat.le_of_lt hj.1)
          (env' x (henv x hx))),
        fun x hx => obs'' x (samples_mono r.2 y hij (obs' x (hobs x hx)))⟩
    · exact payload_entry_mono hv y i hf p e he hqp.le
  exact ⟨P, ⟨u, grow.1 _ hu⟩, hb, τ, ht.trans_le (evtTime_mono hv hij hj.1), grow.2 _ hτ⟩

/-- From the actual writer to a later HEAD. The HEAD is above the finalized tip of the call's
frame, and above the armed lock's protected node when that tip does not cover it. -/
private theorem SeedCarry.head {r : (epbsSystem ep V).Run} {hn : 0 < (Model.pubOf r.1).n}
    {T b₀ b₁ : Time} {a : Node} {seed : Lock} {y : V} {i j p : Nat}
    (C : SeedCarry r hn T b₀ b₁ a seed y i j) (clean : CleanRun r) (hfail : FaultyShort r)
    (hout : OutagePolicy r T b₀ b₁) (earlier : Earlier i 0 j p)
    {f : LogEntry (Family.params (Reads.atCut r y i))}
    {κ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (hf : (eventLog r y i)[0]? = some f) (hκ : f.cut = .ac κ)
    (armed : OutageArmed r y i 0 a seed f.acPost)
    (root : ∃ B ∈ (eraseFrame κ.frame).tree, B.root = a.root)
    (line : ∀ B ∈ (eraseFrame κ.frame).tree, Extends (eraseFrame κ.frame) ⟨B.root, .full⟩ a →
      ReadyPayload B f.acPre.holds (fun b => ∃ τ < evtTime r i,
        (⟨b.slot, b.root, b.payload⟩, τ) ∈ f.acPre.observations) id)
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    {em : AC.Em (Family.params (Reads.atCut r y j))} {v : HeadVote (Fintype.card V)}
    (hem : em ∈ ℓ.emits) (hm : em.msg = .head v) : RunExtends r a v.target := by
  have hv := clean.1
  have hp : OutageArmed r y j p a seed e.acPre := by
    refine (C.event clean hfail hout ?_).2 p e he earlier
    rcases earlier with hij | ⟨rfl, _⟩
    · exact Or.inl ⟨hij, C.at_cut clean hfail hout hij hf armed⟩
    · exact Or.inr ⟨rfl, f, hf, armed⟩
  have hframe := acCall_frame_eq_replay he hc
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hF : (eraseFrame ℓ.frame).F ∈ (eraseFrame ℓ.frame).tree := hframe ▸ AC.erase_F_mem hr
  have anchored : ∀ x : Node, (∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = x.root) →
      Extends (eraseFrame ℓ.frame) ⟨(eraseFrame ℓ.frame).F.root, .pending⟩ x := by
    rw [hframe]
    refine AC.erase_anchored (boundTree_iff.mpr fun C hC B hB => ?_)
    have grow := (fgBeforeCall_tree_bounds (r := r) y j p).2
    exact boundTree_iff.mp (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
      C (grow hC) B (grow hB)
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
  have hem' : em ∈ ((epbsAC (Family.params (Reads.atCut r y j))).step self e.acPre ℓ.frame
      (evtTime r j) ℓ.call).2 := hstep.symm ▸ hem
  rcases C.replay clean hfail he hc hp with cover | ⟨x, hx, hFa, hLocal, hDomain, hax⟩
  · obtain ⟨A, hs, _⟩ := AC.head_input_tallies hem' hm
    rw [hs] at hem'
    exact cover.trans (runExtends_of_call hv C.honest he hc
      (anchored v.target (tryHead_target_root A _ _ self hF em hem' v hm)))
  refine runExtends_of_call hv C.honest he hc (AC.step_head_extends_of_armed_lock hem' hm
    (hframe.symm ▸ AC.erase_finite hr) (hframe.symm ▸ AC.erase_injOn hr)
    (hframe.symm ▸ (entry_lockChain hv y j p e he).2) hF hLocal anchored hDomain hx C.live hax
    (fun U h => C.unlock_count clean hout (by rcases earlier with h | ⟨h, _⟩ <;> omega) he hc
      (Or.inr ⟨self, h.trans hstep⟩) hFa)
    fun _ => outage_call_line_ready_of_writer clean earlier C.honest hf hκ he hc root line)

open Classical ProtocolBlocks in
/-- The selected regular gate either already covers the source by finality or
installs a slow lock. Result, saved rows and veto all refer to this call. -/
private theorem outage_arm_selected_writer {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {σ s j : Nat} {a P : Node} {y : V}
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P)
    (below : RunExtends r a P) (hsT : 4 * r.1.ΔAC * σ ≤ T) (hgen : a ≠ ⟨ep.genesisRoot, .pending⟩)
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (G : RegularGate r y j s e ℓ)
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (fast : ∀ l ∈ e.acPre.locks, l.fast = true → CompatibleNodes r a l.target) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := outageWinStart sp b₀ r.2.horizon
    b₀ ≤ r.2.horizon → coverLabel sp b₀ - 1 ≤ s → s ≤ coverLabel sp b₀ → T < sp.ts s →
    r.2.point.AwakeOnClosed y w (evtTime r j) → (∀ u ≤ evtTime r j, r.2.point.HonestAt y u) →
    let Φ := eraseFrame ℓ.frame
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      OutageArmed r y j 0 a ⟨a, s, false, s + ep.k⟩ e.acPost ∧
      (∃ B ∈ Φ.tree, B.root = a.root) ∧
      ∀ D ∈ Φ.tree, Extends Φ ⟨D.root, .full⟩ a →
        ReadyPayload D e.acPre.holds (fun b => ∃ τ < evtTime r j,
          (⟨b.slot, b.root, b.payload⟩, τ) ∈ e.acPre.observations) id := by
  intro sp w horizon hs₀ hs₁ later awake honest Φ
  have hv := clean.1
  obtain ⟨_, hwprev, hdeadline⟩ := outage_writer_vote_window hout hn hs₀ hs₁
  have hw : outageWinStart sp b₀ r.2.horizon ≤ sp.ts s :=
    hwprev.trans ((ts_le_iff sp).2 (by exact_mod_cast Nat.sub_le s 1))
  have hσs : σ < s := by exact_mod_cast (ts_lt_iff sp).1 (hsT.trans_lt later)
  by_cases cover : RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩
  · exact Or.inl cover
  have hj : HonestCut r y (j + 1) := ⟨(List.getElem?_eq_some_iff.mp G.tick).1, honest _ le_rfl⟩
  have hFa := compare.resolve_left cover
  rcases outage_prefix_gate_result_of_awake clean hout hn pre kernel origin below hσs G compare
      (outage_source_deadline hout hn horizon).1 hw hdeadline awake honest with
    cover | ⟨x, candidate, result, hax, ready, line⟩
  · exact Or.inl cover
  have saved := outage_writer_saved_rows clean hout hn pre kernel origin below G cover hFa horizon
    hsT hs₀ hs₁ awake honest
  replace hFa : RunExtends r ⟨ℓ.frame.F.root, .pending⟩ a := by
    rw [G.frame]
    exact hFa
  have hr := reachable_fgBeforeCall (r := r) y j 0
  have hf := acCall_frame_eq_replay G.log G.cut
  have hTree : Φ.tree.Finite := by dsimp only [Φ]; rw [hf]; exact AC.erase_finite hr
  have hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree := by
    dsimp only [Φ]; rw [hf]; exact AC.erase_injOn hr
  have root : ∃ B ∈ Φ.tree, B.root = a.root := by
    obtain ⟨B, hB, _, hBr, _⟩ := id candidate
    exact ⟨B, hB, hBr⟩
  have stored : ∀ l ∈ e.acPre.locks, CompatibleNodes r a l.target := by
    intro l hl
    cases h : l.fast with
    | true => exact fast l hl h
    | false =>
      have phase : (4 * r.1.ΔAC * s + 6 * r.1.ΔAC : Time) =
          4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC := by push_cast; ring
      exact outage_writer_prior_slow_compatible clean hout hn kernel origin below
        (honestCut_of_le hv (Nat.le_succ j) hj) (phase ▸ G.tick) hs₁ (G.preLocks ▸ hl) h
  have hFΦ : Extends Φ ⟨Φ.F.root, .pending⟩ a :=
    outage_call_extends clean G.log G.cut hj (held_of_frame_root G.log G.cut root) hFa
      (Or.inl ⟨Φ.F, by dsimp only [Φ]; rw [hf]; exact AC.erase_F_mem hr, rfl⟩)
  have hVeto : ¬ AC.veto (Family.params (Reads.atCut r y j)) (eraseState e.acPre) Φ
      (evtTime r j) a := fun h =>
    (outage_call_anchor_comparable clean hj G.log G.cut hFΦ stored).elim h.1 h.2
  obtain ⟨q, haq, _, hlock⟩ :=
    AC.regular_arms_slow_lock hTree hRoot result candidate hgen hax hVeto saved
  refine Or.inr ⟨Or.inr ⟨⟨q, runExtends_of_call hv hj G.log G.cut haq, G.locks ▸ hlock⟩,
    fun l hl _ => ?_⟩, root, line⟩
  rw [← hf]
  exact ready l hl

open Classical ProtocolBlocks in
/-- A cast after the stop, by a caster honest and awake since the start of the arming window, is
above the source: use the caster's actual earlier regular writer. An earlier finalized cover needs
no lock; otherwise the prior holder line carries the lock across the logs. Only the counted seats,
not the caster, must satisfy readiness at the counting endpoint. -/
theorem outage_holder_cast_of_window {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    (hfail : FaultyShort r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {a P : Node} {σ j : Nat}
    (kernel : PrefixKernel r b₀) (source : OriginBy r b₀ σ P)
    (below : RunExtends r a P) (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a)
    (nonGenesis : a ≠ ⟨ep.genesisRoot, .pending⟩)
    (previous : OutageHolderLine (r := r) hn T b₀ b₁ a j)
    (locks : OutageLiveFastCompatible r a j)
    {v : HeadVote (Fintype.card V)} (hem : EmittedAt r v j) (stop : b₀ < evtTime r j) :
    let y := r.2.key v.signer
    let sp := clock ep (Model.pubOf r.1) hn
    v.slot ≤ coverLabel sp b₀ + ep.k → evtTime r j ≤ outageWinEnd sp b₁ r.2.horizon →
    r.2.point.AwakeOnClosed y (outageWinStart sp b₀ r.2.horizon) (evtTime r j) →
    (∀ u ≤ evtTime r j, r.2.point.HonestAt y u) → RunExtends r a v.target := by
  intro y sp expires hz awake honest
  have hv := clean.1
  obtain ⟨s, hs₀, hs₁, later, hw, live, i, hij, f, κ, G⟩ :=
    outage_holder_writer_logged hv hout hn hem stop awake honest expires
  have hj : HonestCut r y (j + 1) := ⟨emittedAt_lt_length hv hem, honest _ le_rfl⟩
  have hit := evtTime_mono hv hij.le hj.1
  have hi : HonestCut r y (i + 1) := honestCut_of_le hv (by omega) hj
  have hb : b₀ ≤ r.2.horizon := stop.le.trans (hz.trans (outageWinEnd_le_horizon ..))
  have compare := outage_finalized_compatible clean hfail G.log G.cut hi genesis (locks.mono hij.le)
  rw [G.frame] at compare
  have stored := (outage_stored_of_writers clean (cut := i + 1) kernel source below genesis
    (hout.1.1.trans ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) r.1.ΔAC_pos.le)).trans
      hout.1.2.1)) (· = true) fun stop written fast _ hf _ _ _ _ _ _ _ _ _ => by
        obtain ⟨hk, hkl, _⟩ := writtenBy_iff.mp written
        have hkz := ((evtTime_mono hv (Nat.le_of_lt_succ hk) hi.1).trans hit).trans hz
        refine outage_window_fast_writer_compatible clean hout stop written fast hf hkz ?_
        intro later' hw' m hm b hbs hR hEm
        exact previous m ((hm.trans (Nat.le_of_lt_succ hk)).trans_lt hij) b hEm hR (hbs ▸ later')
          (hbs ▸ hw') ((evtTime_mono hv hm hkl).trans hkz)).2
  rcases outage_arm_selected_writer clean hout hn pre kernel source below sourceStart nonGenesis G
      compare (stored y i (Nat.lt_succ_self i) hi 0 f G.log) hb hs₀ hs₁ later
      (fun u hu hui => awake u hu (hui.trans hit)) (fun u hu => honest u (hu.trans hit)) with
    cover | ⟨armed, root, line⟩
  · exact outage_cast_of_finalized_at_cut clean hem (cover.trans
      (finalized_pending_runExtends hv clean.2 hij.le (honestCut_of_le hv (Nat.le_succ j) hj)))
  obtain ⟨q, hq, hvq, hh⟩ := emittedAt_iff.mp hem
  obtain ⟨p, hp⟩ := honestHeadAt_of_recorded hv hq hvq hh
  obtain ⟨_, _, e, he, ℓ, hc, em, hemit, hmsg⟩ := honestHeadAt_iff.mp hp
  exact SeedCarry.head (hn := hn) (T := T) (b₀ := b₀) (b₁ := b₁) (seed := ⟨a, s, false, s + ep.k⟩)
    ⟨genesis, G.tick, later, hw, hj, hz, live, locks, previous⟩ clean hfail hout (Or.inl hij)
    G.log G.cut armed root line he hc hemit hmsg

/-- **A confirmed read from before the outage is a prefix of every ready read after recovery**, for
any quorum rule. -/
theorem protected_of_outageReadPoint (service : AnyRule.RegimeService ep V)
    (outage : AnyRule.OutageReadPoint ep V) {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    (hfail : FaultyShort r) {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) :
    ((epbsSystem ep V).trace r).ProtectedReadyFrom ((epbsSystem ep V).cDur (epbsContract ep) r)
      .confirmed .confirmed T ((epbsSystem ep V).recoveryAt (epbsContract ep) b₁ r) := by
  obtain ⟨hv, hx⟩ := clean
  intro x hxT t ht hth y hyt
  change b₁ + 9 * r.1.ΔAC ≤ t at ht
  change t ≤ r.2.horizon at hth
  have hTt : T ≤ t := calc
    T ≤ T + ((epbsContract ep).params.lag : Time) * r.1.ΔAC := by
      exact le_add_of_nonneg_right (Int.mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le)
    _ ≤ b₀ := hout.1.2.1
    _ ≤ b₁ := hout.1.2.2.1
    _ ≤ b₁ + 9 * r.1.ΔAC := by
      exact le_add_of_nonneg_right (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
    _ ≤ t := ht
  have hsource : ReadyRead ep r x T := ⟨hout.1.1, hTt.trans hth, hxT⟩
  have hreader : ReadyRead ep r y t := ⟨hout.1.1.trans hTt, hth, hyt⟩
  obtain ⟨hpre, hpost⟩ := service.outage r T b₀ b₁ hv hx hout
  exact confirmed_prefix_of_runExtends ⟨hv, hx⟩ (ReadyRead.honestEndCut hsource)
    (ReadyRead.honestEndCut hreader)
    (outage.protection r T b₀ b₁ ⟨hv, hx⟩ hfail hout hpre hpost x hsource t ht y hreader)

/-- The outage read point protects the actual L0 stable ledger. -/
theorem persists_of_outageReadPoint [ep.Stock] (service : AnyRule.RegimeService ep V)
    (outage : AnyRule.OutageReadPoint ep V) : Persists ep V := by
  intro g hg T b₀ b₁ r hv hout
  have hg' : Output.confirmed = g := Option.some.inj hg
  subst g
  by_cases hx : (epbsSystem ep V).Excuse r
  · exact Or.inr hx
  · exact Or.inl (protected_of_outageReadPoint service outage ⟨hv, hx⟩
      (faultyShort_iff.2 (outage_faultyFail ⟨hv, hx⟩ hout)) hout)

end Consensus.EpbsGoldilocks.Correct

end
