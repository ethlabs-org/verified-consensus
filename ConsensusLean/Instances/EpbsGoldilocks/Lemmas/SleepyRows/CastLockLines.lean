module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastLive
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotRoots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover

/-! # The deadline cast's stored locks lie below a warm proposal

Item 10's lock-line conjunct of the deadline replay (`DeadlineCastInputsSubset`): every unexpired
lock of the cast witness rooted in the cast frame lies below `⟨Q, PENDING⟩`, for the honest
proposal `Q` of the cast's slot. Stock proves the same bound on the voter's read point
(`read_locks_below_of_earlier_heads_at`, Goldilocks Growing/Healing/Report/FreshVotesAnchor.lean),
splitting current-slot locks from older ones (`current_lock_passage_of_regular_base_primed_at'`,
CurrentLock.lean).

Here a lock of a slot before `Q`'s is carried unchanged in kind and slot from the last cut before
`ts(Q.slot)`, since no read between `ts(Q.slot)` and the deadline writes one
(`locks_carried_since`). -/

public section

namespace Consensus.EpbsGoldilocks

open FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A regular read of slot `s` is at `ts(s + 1) + 2Δ`. -/
private theorem regular_read_time (hv : (epbsSystem ep V).Valid r) {v : V} {n : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v n) (hk : q.kind = .regular) :
    evtTime r n = 4 * r.1.ΔAC * (q.slot : Int) + 6 * r.1.ΔAC := by
  have hnl := (Family.sends_of_talliesAt hv hq).lt_length
  obtain ⟨-, -, -, -, A, hreg, -⟩ := Family.regular_event hv v hq hk
  have hT : q.time = 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC :=
    (AC.regTally_iff.mp hreg).1
  rw [(tally_frame_retained r.2 hv v n hnl q hq).1] at hT
  change evtTime r n = _ at hT
  rw [hT]; push_cast; ring

/-- **A confirming read in the first two delays of slot `c` reads slot `c` or later**: an
optimistic read reads its own slot, and a regular read of slot `s` is at `ts(s + 1) + 2Δ`. -/
private theorem read_slot_ge (hv : (epbsSystem ep V).Valid r) {v : V} {n c : Nat}
    (hnl : n < r.2.events.length) {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v n)
    {x : Node} (hc : Compat.Confirms (Family.params (Reads.atCut r v n)) q x)
    (hlo : slotStart r c ≤ evtTime r n) (hhi : evtTime r n < slotStart r c + 2 * r.1.ΔAC) :
    c ≤ q.slot := by
  by_contra hlc
  have hΔ := r.1.ΔAC_pos
  have hlc' : (q.slot : Int) + 1 ≤ (c : Int) := by exact_mod_cast (by omega)
  change 4 * r.1.ΔAC * (c : Int) ≤ _ at hlo
  change _ < 4 * r.1.ΔAC * (c : Int) + 2 * r.1.ΔAC at hhi
  rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
  · have hT := regular_read_time hv hq hk
    -- the read is either before `ts(c)` or at `ts(c) + 2Δ`
    rcases hlc'.lt_or_eq with hlt | heq
    · have := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hlt)
        (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
      linarith
    · rw [← heq] at hhi
      linarith
  · have h2 : q.time < 4 * r.1.ΔAC * (q.slot : Int) + 2 * r.1.ΔAC :=
      (AC.optTally_iff.mp (Family.optimistic_event hv v hq hk)).2.1
    rw [(tally_frame_retained r.2 hv v n hnl q hq).1] at h2
    change evtTime r n < _ at h2
    have := mul_le_mul_of_nonneg_left hlc' (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
    linarith

/-- **Locks of earlier slots are carried through the first two delays of a slot.** If every event
from cut `n₀` to cut `n` lies in `[ts(c), ts(c) + 2Δ)`, every lock of slot below `c` held by `v`
at cut `n` is a lock held at cut `n₀`, of the same kind and slot, moved down in the store at `n`
(`read_slot_ge`). -/
private theorem locks_carried_since (hv : (epbsSystem ep V).Valid r) (v : V) {n₀ c : Nat} :
    ∀ n, n₀ ≤ n → n ≤ r.2.events.length →
      (∀ m, n₀ ≤ m → m < n →
        slotStart r c ≤ evtTime r m ∧ evtTime r m < slotStart r c + 2 * r.1.ΔAC) →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.slot < c →
        ∃ l₀ ∈ (Reads.atCut r v n₀).node.ac.locks, l₀.fast = l.fast ∧ l₀.slot = l.slot ∧
          LocalExtends (Reads.atCut r v n) l.target l₀.target := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ _ l hl _ => ⟨l, hl, rfl, rfl, .refl _⟩
  | succ n hn ih =>
    intro hlen hT l hl hlc
    have hnl : n < r.2.events.length := by omega
    obtain ⟨qs, hqs, hS⟩ := Compat.wMoved_iff.mp (wMoved_atCut_succ (r := r) v (j := n))
    rcases hS l hl with ⟨l₁, h₁, hf₁, hs₁, hx⟩ | ⟨q, hq, hqs', -, ⟨x, hc, -⟩, -, -⟩
    · obtain ⟨l₀, h₀, hf₀, hs₀, hx₀⟩ := ih hnl.le (fun m h1 h2 => hT m h1 (by omega)) l₁ h₁
        (hs₁ ▸ hlc)
      exact ⟨l₀, h₀, hf₀.trans hf₁, hs₀.trans hs₁, hx.trans (hx₀.mono (store_grows_atCut_succ v))⟩
    · obtain ⟨hlo, hhi⟩ := hT n hn (by omega)
      have := read_slot_ge hv hnl ((mem_talliesAt_of_append hqs).mpr hq) hc hlo hhi
      omega

/-- Extension in an honest cut's store is extension in the run. -/
private theorem runExtends_of_cut (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    (hcut : HonestCut r y k) {x z : Node} (h : LocalExtends (Reads.atCut r y k) x z) :
    RunExtends r x z :=
  have hsub := store_subset_honestBlocks hv hcut.1 hcut.2
  runExtends_of_local hsub (hsub (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1).1) h

/-- **A cast-witness lock of an earlier slot lies below the proposal.** At a deadline
cast of `Q`'s slot, a lock of the witness of slot below `Q.slot`, unexpired at `Q.slot`, is a lock
of the cut before the cast (no read in the cast's event writes one, `read_slot_ge`), hence one
held at the last cut before `ts(Q.slot)` moved down (`locks_carried_since`). There a fast lock is
comparable with `⟨Q, PENDING⟩` (`FastLocksComparable`); a slow lock of slot `Q.slot - 1` is not yet
written (`no_prevSlot_slowLock`), and an older one lies below `⟨Q, PENDING⟩`
(`OlderSlowCarry`). Its slot is at least `Q.slot - k` since it expires at most `k` slots after
it (`lockExpiry_atCut`). It is not above `⟨Q, PENDING⟩`: the carried lock's target is named by a
block held before `ts(Q.slot)`, of slot below `Q.slot` (`lockSlot_atCut`). -/
private theorem olderCastLock_below (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {Q : Beacon (Fintype.card V)} (hpos : 0 < Q.slot)
    (hQH : Q ∈ HonestBlocks r)
    {y : V} {j : Nat} (hjl : j < r.2.events.length)
    (hjt : evtTime r j = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y (evtTime r j))
    {h : HeadVote (Fintype.card V)} {A : State (Fintype.card V)} (hCL : CastLocks r y j h A)
    (hFast : FastLocksComparable r Q)
    (hSlow : OlderSlowCarry r Q)
    {l : Lock} (hl : l ∈ A.locks) (hexp : Q.slot ≤ l.expiry) (hls : l.slot < Q.slot) :
    RunExtends r l.target ⟨Q.root, .pending⟩ := by
  have hΔ := r.1.ΔAC_pos
  have hlo : slotStart r Q.slot ≤ evtTime r j := by linarith
  have hhi : evtTime r j < slotStart r Q.slot + 2 * r.1.ΔAC := by linarith
  have honest {n : Nat} (hn : n ≤ j + 1) : HonestCut r y n :=
    ⟨hn.trans hjl, honestAt_of_le (cutTime_le hv hn hjl) hy⟩
  rcases (castLocks_iff.mp hCL).2 l hl with ⟨l₀, hl₀, hs₀, hf₀, he₀, hx₀⟩ |
      ⟨q', hq', hqs', -, ⟨x, hc, -⟩, -, -⟩
  swap
  · have := read_slot_ge hv hjl hq' hc hlo hhi
    omega
  -- the last cut before `ts(Q.slot)`
  let n₀ := Nat.findGreatest (fun n => r.2.cutTime n < slotStart r Q.slot) j
  have hn₀j : n₀ ≤ j := Nat.findGreatest_le j
  have hcut₀ : r.2.cutTime n₀ < slotStart r Q.slot := by
    refine Nat.findGreatest_spec (P := fun n => r.2.cutTime n < slotStart r Q.slot)
      (Nat.zero_le j) ?_
    change (0 : Time) < 4 * r.1.ΔAC * (Q.slot : Int)
    positivity
  obtain ⟨l₁, hl₁, hf₁, hs₁, hx₁⟩ := locks_carried_since hv y j hn₀j hjl.le
    (fun m h1 h2 => ⟨not_lt.mp (Nat.findGreatest_is_greatest (Nat.lt_succ_of_le h1) h2),
      (evtTime_mono hv h2.le hjl).trans_lt hhi⟩) l₀ hl₀ (hs₀ ▸ hls)
  have hn₀ := honest (hn₀j.trans (Nat.le_succ j))
  have hK : Q.slot - (Family.params (Reads.atCut r y n₀)).k ≤ l₁.slot := by
    have h1 := Family.lockExpiry_atCut r y j l₀ hl₀
    have h2 : (Family.params (Reads.atCut r y j)).k = (Family.params (Reads.atCut r y n₀)).k :=
      rfl
    omega
  have hf := hf₁.trans hf₀
  have hcmp : NodesComparable r ⟨Q.root, .pending⟩ l₁.target := by
    cases hfl : l.fast with
    | true =>
      exact fastLocksComparable_iff.mp hFast y n₀ hn₀.1 hn₀.2 hcut₀ l₁ hl₁ (hf.trans hfl) hK
    | false =>
      by_cases h1 : l₁.slot + 1 = Q.slot
      · exact (no_prevSlot_slowLock hv hn₀.1 (by linarith) hl₁ (hf.trans hfl) h1).elim
      · exact nodesComparable_iff.mpr (Or.inr
          (olderSlowCarry_iff.mp hSlow y n₀ hn₀.1 hn₀.2 hcut₀ l₁ hl₁ (hf.trans hfl) hK (by omega)))
  rcases nodesComparable_iff.mp hcmp with h' | h'
  swap
  · exact runExtends_trans (runExtends_trans (runExtends_of_cut hv (honest le_rfl) hx₀)
      (runExtends_of_cut hv (honest (Nat.le_succ j)) hx₁)) h'
  -- `⟨Q, PENDING⟩` is not below `l₁`'s target, a block of slot below `Q.slot`
  exfalso
  obtain ⟨X, hX, hXr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y n₀)).2.2.1 l₁ hl₁
  have hQs : ((Q.slot - 1 + 1 : Nat) : Int) = Q.slot := by
    exact_mod_cast (show Q.slot - 1 + 1 = Q.slot by omega)
  have hXs := (AC.lockSlot_iff.mp (Family.lockSlot_atCut r hv y hn₀.1 (Q.slot - 1)
    fun m hm e he _ _ => by
      rw [hQs, ← evtTime_of_getElem he]
      exact (cutTime_le hv hm hn₀.1).trans_lt hcut₀)).1 X hX
  have := (Goldilocks.Anc.slot_le (honestBlocks_coherent ⟨hv, hnc⟩) (honest_anc_of_runExtends hv hnc
    h' hQH rfl (store_subset_honestBlocks hv hn₀.1 hn₀.2 hX) hXr)).1
  omega

open Classical in
/-- **An optimistic confirmation in a read before the deadline cast is below the proposal**,
given that the honest HEADs of `Q`'s slot emitted before event `j` target `⟨Q, PENDING⟩`: the
read's quorum has an honest supporter emitted no later than the read
(`optimistic_supporter_emitted`), whose target is above the confirmation. A supporter emitted
in the read's own event `j` would be the cast's ballot `h` (one ballot per slot and signer),
which the pool `heads` does not hold. -/
private theorem optimistic_confirm_below (hv : (epbsSystem ep V).Valid r)
    {Q : Beacon (Fintype.card V)} {d : Time}
    (hHalf : 2 * ((r.2.sel (.c1 Q.slot)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) d).card < min (Fintype.card V) ep.headSeats)
    {y : V} {j₁ j : Nat} (hj₁ : j₁ ≤ j) (hjl₁ : j₁ < r.2.events.length)
    (hjd : r.2.cutTime (j₁ + 1) ≤ d)
    (hy₁ : r.2.point.HonestAt y (r.2.cutTime (j₁ + 1)))
    {q' : Tally (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r y j₁) (hk : q'.kind = .optimistic)
    (hqs : q'.slot = Q.slot) {x : Node}
    (hc : Compat.Confirms (Family.params (Reads.atCut r y j₁)) q' x)
    (hcasts : ∀ a ja, EmittedAt r a ja → a.slot = Q.slot → ja < j →
      a.target = ⟨Q.root, .pending⟩)
    (hown : j₁ = j → ∀ a, EmittedAt r a j → a.slot = Q.slot → a ∈ q'.heads.support → False) :
    RunExtends r x ⟨Q.root, .pending⟩ := by
  obtain ⟨hS3, hSm⟩ := optimistic_quorum (r := r) hk hc
  obtain ⟨a, j', hj', ha, has, hxa, hasup, -⟩ := optimistic_supporter_emitted hv hjl₁ hy₁ hq' hk
    hjd (by rw [hqs]; exact hHalf) hS3 hSm
  rcases Nat.lt_or_ge j' j with hlt | hge
  · exact hcasts a j' ha (has.trans hqs) hlt ▸ hxa
  · obtain rfl : j' = j := by omega
    exact (hown (by omega) a ha (has.trans hqs) hasup).elim

open Classical in
/-- **A cast-witness lock of the proposal's own slot lies below the proposal**, given that the
honest HEADs of `Q`'s slot emitted before the cast's event target `⟨Q, PENDING⟩` (stock's
current-slot passage, `current_lock_write_readPoint_at` with earlier same-slot heads). Before
the deadline such a lock is written by an optimistic read (a regular read of the slot is at the
next slot's `+ 2Δ`), whose confirmation is below the proposal (`optimistic_confirm_below`): for
a lock of the cut before the event through its writing read (`lock_writer_atCut_fast`), for a
read of the event itself directly, with the cast's own ballot outside the witness's pool. -/
private theorem sameSlotCastLock_below (hv : (epbsSystem ep V).Valid r)
    {Q : Beacon (Fintype.card V)} {d : Time}
    (hHalf : 2 * ((r.2.sel (.c1 Q.slot)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) d).card < min (Fintype.card V) ep.headSeats)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hqd : q.time ≤ d)
    {A : State (Fintype.card V)} (hCL : CastLocks r y j h A)
    (hcasts : ∀ a ja, EmittedAt r a ja → a.slot = Q.slot → ja < j →
      a.target = ⟨Q.root, .pending⟩)
    {l : Lock} (hl : l ∈ A.locks) (hls : l.slot = Q.slot) :
    RunExtends r l.target ⟨Q.root, .pending⟩ := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hq hh
  have hy₁ : HonestCut r y (j + 1) := ⟨hjl, honestAt_of_le hjt.le hy⟩
  have hy₀ : HonestCut r y j := honestCut_of_le hv (Nat.le_succ j) hy₁
  -- a regular read of `Q`'s slot is at `ts(Q.slot + 1) + 2Δ`, after the cast
  have optimistic {v' j₁} {q' : Tally (Fintype.card V)} {x : Node} (hj₁ : j₁ ≤ j)
      (hq' : q' ∈ Reads.talliesAt r v' j₁) (hqs : q'.slot = Q.slot)
      (hc : Compat.Confirms (Family.params (Reads.atCut r v' j₁)) q' x) :
      q'.kind = .optimistic := by
    rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
    · have hle := evtTime_mono hv hj₁ hjl
      rw [regular_read_time hv hq' hk, hjt, ht, hqs] at hle
      change _ ≤ 4 * r.1.ΔAC * (Q.slot : Int) + r.1.ΔAC at hle
      linarith
    · exact hk
  rcases (castLocks_iff.mp hCL).2 l hl with ⟨l₀, hl₀, hs₀, -, -, hx₀⟩ |
      ⟨q', hq', hqs', -, ⟨x, hc, hlx⟩, -, hcnt⟩
  · -- a lock of the cut before the event, through its writing read
    obtain ⟨v', j₁, q', x, hW, -⟩ := lock_writer_atCut hv hjl.le hy₀.2 hl₀
    obtain ⟨hjn, hjl₁, hvj, hq', hqs, -, hc, hlx⟩ := writtenBy_iff.mp hW
    have hqs' : q'.slot = Q.slot := hqs.trans (hs₀.trans hls)
    exact runExtends_trans (runExtends_of_cut hv hy₁ hx₀) (runExtends_trans hlx
      (optimistic_confirm_below hv hHalf hjn.le hjl₁
        ((cutTime_le hv (by omega) hjl).trans (hjt.le.trans hqd)) hvj hq'
        (optimistic hjn.le hq' hqs' hc) hqs' hc hcasts (fun h => by omega)))
  · -- a read of the cast's own event
    have hqs := hqs'.trans hls
    refine runExtends_trans (runExtends_of_cut hv hy₁ hlx) (optimistic_confirm_below hv hHalf
      le_rfl hjl (hjt.le.trans hqd) hy₁.2 hq' (optimistic le_rfl hq' hqs hc) hqs hc hcasts
      fun _ a ha has hasup => ?_)
    obtain ⟨-, u, hu⟩ := hcnt a (Finset.mem_union_right _ hasup)
    have hsig := emitted_signer_key hv hq hh
    have hhE : EmittedAt r h j := emittedAt_iff.mpr ⟨q, hsig ▸ hq, hh, hsig.symm ▸ hy⟩
    obtain ⟨qa, hqa, hea, -⟩ := emittedAt_iff.mp ha
    obtain ⟨e, he, -⟩ := cast_event r hv hq hh
    have hah : a = h := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a h j j ha hhE
      (r.2.key.injective (((castNode hqa he).symm.trans (castNode hq he)).trans hsig.symm))
      (has.trans hs.symm)
    exact (castLocks_iff.mp hCL).1 u (hah ▸ hu)

/-- A post-unlock live lock comes from an unexpired stored lock rooted in the frame, of the same
slot, with its target below that lock's target or below the finalized root's PENDING node. -/
private theorem castLive_source {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {D : Declaration sp.n Node} {batch : Nat} {k : Lock}
    (hk : k ∈ AC.live sp (AC.unlock sp A Φ t D batch) Φ t) :
    ∃ l ∈ A.locks, sp.slot t ≤ l.expiry ∧ (∃ B ∈ Φ.tree, B.root = l.target.root) ∧
      k.slot = l.slot ∧
      (Extends Φ k.target l.target ∨ Extends Φ k.target ⟨Φ.F.root, .pending⟩) := by
  obtain ⟨k₀, hk₀, -, -, hs₀, -, -, -, hkk₀⟩ := AC.mem_live hk
  obtain ⟨k₁, hk₁, hs₁, -, -, hsame, hmove⟩ := AC.unlock_locks hk₀
  obtain ⟨l, hl, he, hr, hs₂, -, -, -, hk₁l⟩ := AC.mem_live hk₁
  refine ⟨l, hl, he, hr, hs₀.trans (hs₁.trans hs₂), ?_⟩
  by_cases hb : batch ≤ k₁.slot
  · rw [hsame hb] at hkk₀; exact Or.inl (hkk₀.trans hk₁l)
  · rcases hmove (by omega) with h | ⟨x, hx, -, hxk, -⟩
    · rw [h] at hkk₀; exact Or.inr hkk₀
    · rw [hx] at hkk₀; exact Or.inl (hkk₀.trans (hxk.trans hk₁l))

open Classical in
/-- **Item 10's lock lines** (`DeadlineCastInputsSubset`): at an honest deadline cast of the
honest proposal `Q`'s slot, every lock of the post-unlock live set the cast anchor reads lies
below `⟨Q, PENDING⟩` in the cast frame (`CastLiveBelow`). Each comes from an unexpired stored
lock `l` of the same slot, with its target below `l`'s or below the finalized root. For `l` of an
earlier slot, `l`'s target is below the proposal by `olderCastLock_below`; for `l` of `Q`'s slot by
`sameSlotCastLock_below`, whose fault charge `hHalf` is at any time `d` after the cast. -/
theorem castLockLines (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    {d : Time}
    (hHalf : 2 * ((r.2.sel (.c1 Q.slot)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) d).card < min (Fintype.card V) ep.headSeats)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hqd : q.time ≤ d) (hMem : Q ∈ q.frame.tree) {A : State (Fintype.card V)}
    (hCL : CastLocks r y j h A)
    (hFast : FastLocksComparable r Q)
    (hSlow : OlderSlowCarry r Q)
    (hcasts : ∀ a ja, EmittedAt r a ja → a.slot = Q.slot → ja < j →
      a.target = ⟨Q.root, .pending⟩) :
    CastLiveBelow (sp := Family.params (Reads.atCut r y j)) A q ⟨Q.root, .pending⟩ := by
  refine castLiveBelow_iff.mpr fun k hk => ?_
  have hΔ := r.1.ΔAC_pos
  obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hq hh
  have hspQ := (cast_times hv hq hh (hs ▸ hpos)).1.trans hs
  obtain ⟨l, hl, hexp, hroot, hkl, hline | hF⟩ := castLive_source hk
  swap
  · exact hF.trans (anchored_of_bound (deadline_cast_frame_ok hv hq hh).rooted.2
      (cast_frame_bound hv hq hh) ⟨Q, hMem, rfl⟩)
  -- no lock of the witness is of a later slot
  have hle : l.slot ≤ Q.slot := by
    have hLS := Family.lockSlot_atCut r hv y hjl.le Q.slot fun m hm e' he' _ _ => by
      have h1 := evtTime_mono hv hm.le hjl
      rw [evtTime_of_getElem he', hjt, ht] at h1
      change e'.time ≤ 4 * r.1.ΔAC * (Q.slot : Int) + r.1.ΔAC at h1
      push_cast
      linarith
    rcases (castLocks_iff.mp hCL).2 l hl with ⟨l₀, hl₀, hs₀, -⟩ |
        ⟨q', hq', hqs', -, ⟨x, hc, -⟩, -, -⟩
    · exact hs₀ ▸ ((AC.lockSlot_iff.mp hLS).2 l₀ hl₀).1
    rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
    · have hT := regular_read_time hv hq' hk
      rw [hjt, ht, hqs'] at hT
      change 4 * r.1.ΔAC * (Q.slot : Int) + r.1.ΔAC = _ at hT
      by_contra hgt
      have := mul_le_mul_of_nonneg_left (show (Q.slot : Int) + 1 ≤ l.slot by omega)
        (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
      linarith
    · exact hqs' ▸ (optimistic_slot_le_cast hv hq hh hq' hk).trans hspQ.le
  refine hline.trans (runExtends_in_cast hv hnc hq hh hjl (honestAt_of_le hjt.le hy) ?_ hroot
    ⟨Q, hMem, rfl⟩)
  rcases hle.lt_or_eq with hlt | heq
  · exact olderCastLock_below hv hnc hpos (honestProposal_mem_honestBlocks hv hnc hQ hpos) hjl
      (hjt.trans ht) (hjt ▸ hy) hCL hFast hSlow hl (hspQ ▸ hexp) hlt
  · exact sameSlotCastLock_below hv hHalf hq hh hs ht hy hqd hCL hcasts hl heq

end Consensus.EpbsGoldilocks

end
