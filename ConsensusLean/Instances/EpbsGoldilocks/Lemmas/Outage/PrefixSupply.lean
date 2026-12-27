module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.AnchoredFrames
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Genesis
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Steps
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastRoot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}

omit [Fintype V] [DecidableEq V] in
private theorem slot_nonneg {E : Env V} (s : Nat) : (0 : Time) ≤ 4 * E.ΔAC * s := by
  have := E.ΔAC_pos
  positivity

open Classical in
/-- The dishonest seats of a head committee are among its outage opponents. -/
private theorem outage_faulty_seats_lt (hv : (epbsSystem ep V).Valid r) {s : Nat} {d : Time}
    {O : Finset V} (h : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      r.2.key k ∈ O ∪ r.2.point.faultyAt d).card < (r.2.sel (.c1 s)).card) :
    2 * ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) d).card <
      min (Fintype.card V) ep.headSeats := by
  rw [Compat.headCommittee_card hv] at h
  refine (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => ?_)).trans_lt h
  obtain ⟨hseat, hf⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hseat, Finset.mem_union_right _ (not_not.mp hf)⟩

/-- Use the committee at the optimistic read itself, even before its HEAD deadline. -/
theorem outage_optimistic_committee_budget (hv : (epbsSystem ep V).Valid r)
    (hout : OutagePolicy r T b₀ b₁) : OptimisticCommitteeBudget r 0 := by
  classical
  apply optimisticCommitteeBudget_iff.mpr
  intro s d _ hlo hh hhi hne
  have hΔ := r.1.ΔAC_pos
  have hη : 0 ≤ (12 * (ep.k : Time) + 7) * r.1.ΔAC := by positivity
  convert outage_faulty_seats_lt hv (outage_signer_counts_in_slot hout s d hh hne
    ⟨hlo, by linarith⟩ ⟨max_le ((slot_nonneg s).trans hlo) (by linarith), le_rfl⟩).2

/-- The lookback window of an observation between a slot's HEAD deadline and its tally reaches
that deadline, and a holder at the observation was awake there since the preceding slot start, as
the cast needs. -/
private theorem outage_vote_window {s : Nat} {d : Time}
    (hd : d ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC) (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ d) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let t := 4 * r.1.ΔAC * s + r.1.ΔAC
    (max 0 (d - η) ≤ t ∧ t ≤ d) ∧
      (r.2.point.retain d).readyAt c d ⊆ (r.2.point.retain d).readyAt (5 * r.1.ΔAC) t := by
  classical
  intro η c t
  have hΔ := r.1.ΔAC_pos
  have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
  have hη : 10 * r.1.ΔAC + 1 ≤ η := by
    dsimp only [η]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hΔ.le, Int.add_one_le_iff.mpr hΔ]
  have hc : η - 1 ≤ c := le_max_right _ _
  refine ⟨⟨max_le (add_nonneg (slot_nonneg s) hΔ.le) (by dsimp only [t]; linarith), ht⟩, ?_⟩
  intro v hv
  simp only [EnvPoint.readyAt, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  refine ⟨hv.1, fun u hu hut => hv.2 u ((max_le_max_left 0 ?_).trans hu) (hut.trans ht)⟩
  dsimp only [t]
  linarith

/-- Observe the tally's faults at `d`, but use the earlier HEAD duty's committee.
Readiness at `d` covers the time since the preceding slot start, needed to cast at `t`. -/
theorem outage_regular_committee_budget (hout : OutagePolicy r T b₀ b₁) (s : Nat) :
    let t := 4 * r.1.ΔAC * s + r.1.ΔAC
    let d := 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
    let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
    d ≤ r.2.horizon → (r.2.sel (.c1 s)).Nonempty → (r.2.point.faultyAt d ∩ K).card <
      ((r.2.point.retain d).readyAt (5 * r.1.ΔAC) t ∩ K).card := by
  classical
  intro t d K hd hne
  obtain ⟨hwin, hready⟩ := outage_vote_window (r := r) (d := d) le_rfl
    (by dsimp only [d]; linarith [r.1.ΔAC_pos])
  exact (Finset.card_le_card (Finset.inter_subset_inter Finset.subset_union_right le_rfl)).trans_lt
    ((outage_vote_opponents_lt hout s d hd hne hwin).trans_le
      (Finset.card_le_card (Finset.inter_subset_inter hready le_rfl)))

open Classical in
/-- Use the outage holders at the tally lookahead, including a terminal partial slot.
Each holder was already ready at the previous HEAD duty and has an actual cast. -/
private theorem outage_counted_casts (hv : (epbsSystem ep V).Valid r)
    (hout : OutagePolicy r T b₀ b₁) (s : Nat)
    (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    (hne : (r.2.sel (.c1 s)).Nonempty) :
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let K := r.2.sel (.c1 s)
    let H := K.filter fun k => r.2.key k ∈ (r.2.point.retain d).readyAt c d
    let O := K.filter fun k => r.2.key k ∈
      ((r.2.point.retain d).awakeIn (max 0 (d - η)) d \
        (r.2.point.retain d).readyAt c d) ∪ r.2.point.faultyAt d
    O.card < H.card ∧ 2 * O.card < K.card ∧
      ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) d ∧
        ∃ a i, EmittedAt r a i ∧ a.signer = k ∧ a.slot = s := by
  intro d η c K H O
  obtain ⟨hwin, hready⟩ := outage_vote_window (r := r) (min_le_left _ _)
    (le_min (by linarith [r.1.ΔAC_pos]) ht)
  obtain ⟨hlt, hhalf⟩ := outage_vote_signer_counts hout s d (min_le_right _ _) hne hwin
  refine ⟨hlt, hhalf, fun k hkH => ?_⟩
  obtain ⟨hkK, hr⟩ := Finset.mem_filter.mp hkH
  have hrt := (Finset.mem_filter.mp (hready hr)).2
  exact ⟨hrt.1, ready_seat_casts r hv hkK (le_add_of_nonneg_right zero_le_one)
    ⟨fun hf => hrt.1 (r.2.point.faultyAt_mono hwin.2 hf), hrt.2⟩ ht⟩

open Classical in
/-- Count actual participants: an honest non-holder who appears in the view
must have voted awake in the lookback window and so counts as an opponent. -/
private theorem outage_participant_margin (hv : (epbsSystem ep V).Valid r)
    (hout : OutagePolicy r T b₀ b₁) (s : Nat)
    (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    (hne : (r.2.sel (.c1 s)).Nonempty) {D : Declaration (Fintype.card V) Node}
    (hseats : D.participants ⊆ r.2.sel (.c1 s)) :
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    (∀ a i, EmittedAt r a i → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) d →
      a ∈ D.held) →
    (∀ k ∈ D.participants, r.2.point.HonestAt (r.2.key k) d →
      ∃ a i, EmittedAt r a i ∧ a.signer = k ∧ a.slot = s) →
    D.participants.card < 2 * (D.participants.filter fun k =>
      r.2.point.HonestAt (r.2.key k) d).card := by
  intro d hheld hemit
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let K := r.2.sel (.c1 s)
  let R := (r.2.point.retain d).readyAt c d
  let H := K.filter fun k => r.2.key k ∈ R
  let B := K.filter fun k => r.2.key k ∈
    ((r.2.point.retain d).awakeIn (max 0 (d - η)) d \ R) ∪ r.2.point.faultyAt d
  let P := D.participants.filter fun k => r.2.point.HonestAt (r.2.key k) d
  obtain ⟨hBH, _, hcast⟩ := outage_counted_casts hv hout s ht hne
  have hHP : H ⊆ P := by
    intro k hk
    obtain ⟨hh, a, i, ha, hak, has⟩ := hcast k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, hheld a i ha has (hak ▸ hh), hak⟩, hh⟩
  have hbad : D.participants \ H ⊆ B := by
    intro k hk
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hk
    refine Finset.mem_filter.mpr ⟨hseats hp, ?_⟩
    by_cases hh : r.2.point.HonestAt (r.2.key k) d
    · apply Finset.mem_union.mpr; left
      refine Finset.mem_sdiff.mpr ⟨?_, fun hr => hn (Finset.mem_filter.mpr ⟨hseats hp, hr⟩)⟩
      obtain ⟨a, i, ha, hak, has⟩ := hemit k hp hh
      obtain ⟨Q, hQ, hQa, _⟩ := emittedAt_iff.mp ha
      obtain ⟨_, _, hlo, hhi⟩ := head_cast_sends hv hQ hQa
      rw [has] at hlo hhi
      have hΔ := r.1.ΔAC_pos
      have hη : 6 * r.1.ΔAC ≤ η := by
        dsimp only [η]
        nlinarith [mul_nonneg (Int.natCast_nonneg ep.k) hΔ.le]
      have hd : d ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := min_le_left _ _
      have hid : evtTime r i ≤ d := hhi.trans (le_min (by linarith) ht)
      have hprev : 4 * r.1.ΔAC * (a.slot - 1 : Nat) ≤ evtTime r i :=
        (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) (by linarith)).trans hlo
      have awake := cast_awakeOnClosed hv hQ hQa
        (hak ▸ fun hf => hh (r.2.point.faultyAt_mono hid hf)) _ hprev le_rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, evtTime r i,
        max_le ((slot_nonneg s).trans hlo) (by linarith), hid, hh, hak ▸ awake⟩
    · exact Finset.mem_union.mpr (Or.inr (by simpa only [EnvPoint.HonestAt, not_not] using hh))
  have hsub : H ⊆ D.participants := hHP.trans (Finset.filter_subset ..)
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  have hlt : (D.participants \ H).card < H.card := (Finset.card_le_card hbad).trans_lt hBH
  have hle := Finset.card_le_card hHP
  change D.participants.card < 2 * P.card
  omega

open Classical in
private theorem outage_successor_margin (hv : (epbsSystem ep V).Valid r)
    (hout : OutagePolicy r T b₀ b₁) {a : HeadVote (Fintype.card V)} {j s : Nat}
    (hs : a.slot = s + 1) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a) :
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    q.heads.participants ⊆ r.2.sel (.c1 s) →
    (∀ a i, EmittedAt r a i → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) d →
      a ∈ q.heads.held) →
    (∀ k ∈ q.heads.participants, r.2.point.HonestAt (r.2.key k) d →
      ∃ a i, EmittedAt r a i ∧ a.signer = k ∧ a.slot = s) →
    q.heads.participants.card < 2 * (q.heads.participants.filter fun k =>
      r.2.point.HonestAt (r.2.key k) d).card := by
  obtain ⟨hSend, _, hlo, _⟩ := head_cast_sends hv hq hqa
  have hjh : evtTime r j ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
      (j + 1) hSend.2.1
  have ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon := by
    rw [hs] at hlo
    push_cast at hlo
    linarith [r.1.ΔAC_pos]
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (Compat.headCommittee_card hv s ▸
    lt_min (Fintype.card_pos_iff.mpr ⟨r.2.key a.signer⟩) ep.headSeats_pos)
  exact outage_participant_margin hv hout s ht hne

/-- Same-slot agreement through the stop uses only service through that stop. -/
theorem outage_origins_same_slot (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    (svc : ACServiceBefore r b₀) {s : Nat} {x z : Node}
    (hx : OriginBy r b₀ s x) (hz : OriginBy r b₀ s z) : CompatibleNodes r x z :=
  origins_same_slot clean svc (outage_optimistic_committee_budget clean.1 hout) s.zero_le
    (slot_nonneg s) hx hz

private theorem outage_selection_supporter (hv : (epbsSystem ep V).Valid r)
    (hout : OutagePolicy r T b₀ b₁) (svc : ACServiceBefore r b₀)
    {y : V} {j p s : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    (ht : evtTime r j ≤ b₀) (hx : SlottedConfirmation r y j p s x) :
    ∃ w i k a, HonestHeadAt r w i k a ∧ i ≤ j ∧ a.slot = s ∧ RunExtends r x a.target := by
  obtain ⟨e, he, ℓ, hℓ, hsel⟩ := slottedConfirmation_iff.mp hx
  rcases hsel with ⟨q, hq, hk, hs, hqsel⟩ | ⟨hs, U, hu, hopt⟩
  · obtain ⟨w, i, k, a, ha, _, hij, has, hext⟩ := regular_selection_supporter_emitted hv svc
      (σ := 0) (slot_nonneg 0) (le_add_of_nonneg_right zero_le_one)
      (fun s _ => outage_regular_committee_budget hout s) he hℓ
      (Nat.zero_le _) ((tallyDelta_eq e).symm ▸ hq) hk hqsel hy ht
    exact ⟨w, i, k, a, ha, hij.le, has.trans hs, hext⟩
  · obtain ⟨w, i, k, a, ha, _, hij, has, hext⟩ := optimistic_selection_supporter_emitted hv
      (outage_optimistic_committee_budget hv hout) s.zero_le hy he hℓ hu hs hopt
    exact ⟨w, i, k, a, ha, hij, has, hext⟩

/-- Both kinds of bounded origin have a real honest supporting HEAD, which itself
lies at or before the selection event and therefore at or before the stop. -/
theorem outage_origin_supporter (hv : (epbsSystem ep V).Valid r)
    (hout : OutagePolicy r T b₀ b₁) (svc : ACServiceBefore r b₀)
    {s : Nat} {x : Node} (hx : OriginBy r b₀ s x) :
    ∃ w i k a, HonestHeadAt r w i k a ∧ evtTime r i ≤ b₀ ∧
      a.slot = s ∧ RunExtends r x a.target := by
  obtain ⟨y, j, p, hj, ht, hy, hx⟩ := originBy_iff.mp hx
  obtain ⟨w, i, k, a, ha, hij, has, hext⟩ := outage_selection_supporter hv hout svc hy ht hx
  exact ⟨w, i, k, a, ha, (evtTime_mono hv hij hj).trans ht, has, hext⟩

/-- A selection can be logged after the successor casts. Its older-slot supporter
still casts strictly before the successor, even in a prefix ending at the stop. -/
private theorem outage_supporter_before_cast (hv : (epbsSystem ep V).Valid r)
    (hout : OutagePolicy r T b₀ b₁) (svc : ACServiceBefore r b₀)
    {s j : Nat} {x : Node} (hx : OriginBy r b₀ s x) {a : HeadVote (Fintype.card V)}
    (ha : EmittedAt r a j) (hs : s < a.slot) :
    ∃ w i p c, i < j ∧ HonestHeadAt r w i p c ∧ c.slot = s ∧ RunExtends r x c.target := by
  obtain ⟨w, i, p, c, hc, _, hcs, hxc⟩ := outage_origin_supporter hv hout svc hx
  have he := emittedAt_of_honestHeadAt hv hc
  have ht := emittedAt_time_lt hv he ha (hcs ▸ hs)
  have hij : i < j := by
    by_contra! hji
    exact ht.not_ge (evtTime_mono hv hji (emittedAt_lt_length hv he))
  exact ⟨w, i, p, c, hij, hc, hcs, hxc⟩

/-- Keep origins wall-clock bounded, but use only casts in the strict engine prefix. -/
private def OutageVotesBefore (r : (epbsSystem ep V).Run) (b : Time) (j : Nat) : Prop :=
  ∀ s x, OriginBy r b s x → ∀ y i p a, i < j → evtTime r i ≤ b →
    HonestHeadAt r y i p a → s < a.slot → RunExtends r x a.target

/-- When the origin is strictly older than the preceding slot, strict induction
already puts every honest predecessor on its refined line. Replay those ballots
and their receipts in the actual successor view. -/
private theorem outage_older_origin_view (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    (svc : ACServiceBefore r b₀) {a : HeadVote (Fintype.card V)} {j s : Nat} {x : Node}
    (votes : OutageVotesBefore r b₀ j) (hx : OriginBy r b₀ s x) (hs : s < a.slot - 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (ht : evtTime r j ≤ b₀) (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
        Extends q.frame x c.target ∧ ∀ b ∈ q.heads.held, b.signer = k → b = c := by
  have hv := clean.1
  obtain ⟨hSend, htime, _, _⟩ := head_cast_sends hv hq hqa
  have ha := emittedAt_iff.mpr ⟨q, hq, hqa, htime.symm ▸ hy⟩
  have hFj := castFrame_root_above_cut clean hSend.2.1 hy hq hqa
  have onLine {c i} (hc : EmittedAt r c i) (hcs : c.slot = a.slot - 1) :
      RunExtends r x c.target := by
    have hlt := emittedAt_time_lt hv hc ha (by omega : c.slot < a.slot)
    have hij : i < j := by
      by_contra! hji
      exact hlt.not_ge (evtTime_mono hv hji (emittedAt_lt_length hv hc))
    obtain ⟨C, hC, hCc, hh⟩ := emittedAt_iff.mp hc
    obtain ⟨p, hp⟩ := honestHeadAt_of_recorded hv hC hCc hh
    exact votes s x hx _ i p c hij (hlt.le.trans ht) hp (hcs ▸ hs)
  have target {c i} (hc : EmittedAt r c i) (hcs : c.slot = a.slot - 1) :=
    cast_predecessor_target_stamp clean svc hq hqa hy ht (slot_nonneg _) hc (by omega)
      (hF.trans (onLine hc hcs)) hFj
  have hslot : a.slot = (a.slot - 1) + 1 := by omega
  apply nextSlot_view_certificate hv svc (slot_nonneg _) hslot hq hqa (htime.symm ▸ hy) ht
    (outage_successor_margin hv hout hslot hq hqa)
  · intro c i hc hcs _
    obtain ⟨B, hB, hBr, _⟩ := target hc hcs
    have hb : ∃ B ∈ q.frame.tree, B.root = c.target.root := ⟨B, hB, hBr⟩
    have hxΦ := castFrame_mem_between clean hq hqa hy hF (onLine hc hcs) hb
    exact castFrame_extends_of_run clean hSend.2.1 hy hq hqa hxΦ hb (onLine hc hcs)
  · intro _ _ W hblocks p e ℓ he hℓ hfr hjoin hrow henv c i hc hcs _
    obtain ⟨B, hB, hBr, hBs, hpending, u, hu, hb⟩ := target hc hcs
    have hbW := hblocks hb
    refine ⟨⟨B, hB, hBr, hBs, hpending⟩, ⟨B, u, hbW, hBr, hu⟩, fun hfull => ?_⟩
    obtain ⟨P, v, hP, hv, hbind⟩ := cast_predecessor_envelope_stamp clean svc hq hqa ha ht
      (slot_nonneg _) hc
      (by omega) hfull he hℓ hfr hjoin (tallyDelta_eq e ▸ hrow) hB hBr
    exact ⟨P, v, B, u, henv hP, hv, hbW, hBr, hbind⟩

open Classical in
/-- Both kinds of adjacent origin and the older-origin induction give the same
strict cover of the actual pre-stop emitting view. -/
private theorem outage_origin_view_cover (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    (svc : ACServiceBefore r b₀) {a : HeadVote (Fintype.card V)} {j s : Nat} {x : Node}
    (votes : OutageVotesBefore r b₀ j) (hx : OriginBy r b₀ s x) (hs : s < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (ht : evtTime r j ≤ b₀) (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) :
    ∃ S : Finset (Fin (Fintype.card V)),
      (∀ k ∈ S, k ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun b => b.signer = k).card ∨
          ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧ Extends q.frame x c.target)) ∧
      (q.heads.participants.filter fun k => k ∉ S ∨
        1 < (q.heads.held.filter fun b => b.signer = k).card).card < S.card :=
  origin_view_cover clean svc (slot_nonneg s) hq ha hy ht hF
    ((Nat.lt_or_ge s (a.slot - 1)).imp
      (fun hold => outage_older_origin_view clean hout svc votes hx hold hq ha hy ht hF)
      fun h => ⟨by omega, hx⟩)
    fun ht' hne => outage_faulty_seats_lt clean.1 (outage_counted_casts clean.1 hout s ht' hne).2.1

private theorem outage_compatible_of_event (clean : CleanRun r)
    (hout : OutagePolicy r T b₀ b₁) (svc : ACServiceBefore r b₀)
    {j s : Nat} {x z : Node} (hx : OriginBy r b₀ s x) (votes : OutageVotesBefore r b₀ j)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hs : s < a.slot)
    (ht : evtTime r j ≤ b₀) (hz : EventWithin r j z) : CompatibleNodes r x z := by
  obtain ⟨y, i, p, hij, hy, hz⟩ := hz
  obtain ⟨t, hsel⟩ := confirmedEvent_iff_exists_slot.mp hz
  have hti := (evtTime_mono clean.1 hij.le (emittedAt_lt_length clean.1 ha)).trans ht
  have oz := originBy_iff.mpr ⟨y, i, p, hsel.event_lt_length, hti, hy, hsel⟩
  rcases lt_trichotomy s t with hst | rfl | hts
  · obtain ⟨w, k, q, c, hc, hki, hct, hzc⟩ :=
      outage_selection_supporter clean.1 hout svc hy hti hsel
    have htk := (evtTime_mono clean.1 hki hsel.event_lt_length).trans hti
    exact run_extends_total clean (votes s x hx w k q c (hki.trans_lt hij) htk hc (hct ▸ hst)) hzc
  · exact outage_origins_same_slot clean hout svc hx oz
  · obtain ⟨w, k, q, c, hkj, hc, hcs, hxc⟩ := outage_supporter_before_cast clean.1 hout svc hx ha hs
    have htk := (evtTime_mono clean.1 hkj.le (emittedAt_lt_length clean.1 ha)).trans ht
    exact run_extends_total clean hxc (votes t z oz w k q c hkj htk hc (hcs ▸ hts))

/-- The finalized root of a cast's frame is compatible with the origin: its certificate has a row
that its signer signed while honest, before the cast. -/
private theorem outage_cast_root_compatible (clean : CleanRun r) (hfail : FaultyShort r)
    {v : V} {j : Nat} (hj : j < r.2.events.length) (hy : r.2.point.HonestAt v (evtTime r j))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {x : Node}
    (hg : RunExtends r ⟨ep.genesisRoot, .pending⟩ x)
    (hEv : ∀ c, EventWithin r j c → CompatibleNodes r x c) :
    CompatibleNodes r x ⟨q.frame.F.root, .pending⟩ := by
  obtain ⟨st, hr, _, hfr, _, hsub, _, _, _⟩ := Family.castStore_in_cut hq ha
  have hroot : q.frame.F.root = st.F.root := by rw [hfr]; rfl
  rw [hroot]
  rcases (certRows_inEvent clean hfail ⟨hj, hy⟩ hr hsub).cache_row hr st.F
    (Or.inr rfl) with hg' | ⟨_, _, _, _, _, row, _, ⟨hT, _⟩, hrow⟩
  · exact Or.inr (hg' ▸ hg)
  obtain ⟨i, hi, hsign, hiHon⟩ := honestRow_iff.1 hrow
  obtain ⟨t, o, hs, ho, hm⟩ := signAt_released hsign
  rw [← hT]
  rcases attestation_source_at_honest_release clean hs ho hm hiHon with h | ⟨c, hc, h⟩
  · exact Or.inr (h.trans hg)
  obtain ⟨w, n, p, hn, hw, hc⟩ := hc
  rcases hEv c ⟨w, n, p, hn.trans_le hi, hw, hc⟩ with hxc | hcx
  · exact run_extends_total clean hxc h
  · exact Or.inr (h.trans hcx)

/-- Compare the pre-emission tallies, never using the current ballot as support. -/
private theorem outage_compatible_of_tally_at_cast (clean : CleanRun r)
    (hout : OutagePolicy r T b₀ b₁) (svc : ACServiceBefore r b₀)
    {j s i i' : Nat} (votes : OutageVotesBefore r b₀ j) {x : Node} (hx : OriginBy r b₀ s x)
    {y : V} (hy : r.2.point.HonestAt y (evtTime r j)) (ht : evtTime r j ≤ b₀)
    {Q : Tally (Fintype.card V)} (hQi : (Reads.talliesAt r y j)[i]? = some Q)
    {a : HeadVote (Fintype.card V)} (hQa : Q.emittedHead = some a) (hs : s < a.slot)
    {q : Tally (Fintype.card V)} (hqi : (Reads.talliesAt r y j)[i']? = some q)
    (hlt : i' < i) {z : Node}
    (hz : Compat.Confirms (Family.params (Reads.atCut r y j)) q z) : CompatibleNodes r x z := by
  have hv := clean.1
  have hQ := List.mem_of_getElem? hQi
  have hq := List.mem_of_getElem? hqi
  have htime := (head_cast_sends hv hQ hQa).2.1
  have hkey := emitted_signer_key hv hQ hQa
  have ha : EmittedAt r a j :=
    emittedAt_iff.mpr ⟨Q, hkey.symm ▸ hQ, hQa, hkey.symm ▸ (htime ▸ hy)⟩
  have hj := emittedAt_lt_length hv ha
  have hBefore : ∀ {k}, k < j → evtTime r k ≤ b₀ :=
    fun hk => (evtTime_mono hv hk.le hj).trans ht
  rcases Compat.confirms_iff.mp hz with ⟨hk, hreg⟩ | ⟨hk, -⟩
  · obtain ⟨p, e, he, hqe⟩ := (mem_talliesAt_iff hv).mp hq
    obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac he hqe
    have hsel := SlottedConfirmation.of_regular he hℓ (tallyDelta_eq e ▸ hqe) hk rfl hreg
    have oz := originBy_iff.mpr ⟨y, j, p, hj, ht, hy, hsel⟩
    rcases lt_trichotomy s q.slot with hlt | heq | hgt
    · obtain ⟨w, k, m, c, hc, _, hkj, hcs, hzc⟩ := regular_selection_supporter_emitted
        hv svc (σ := 0) (slot_nonneg 0) (le_add_of_nonneg_right zero_le_one)
        (fun s _ => outage_regular_committee_budget hout s) he hℓ
        (Nat.zero_le _) hqe hk hreg hy ht
      exact run_extends_total clean (votes s x hx w k m c hkj (hBefore hkj) hc (hcs ▸ hlt)) hzc
    · exact outage_origins_same_slot clean hout svc hx (heq.symm ▸ oz)
    · obtain ⟨w, k, m, c, hkj, hc, hcs, hxc⟩ := outage_supporter_before_cast hv hout svc hx ha hs
      exact run_extends_total clean hxc
        (votes q.slot z oz w k m c hkj (hBefore hkj) hc (hcs ▸ hgt))
  · have hqt := (tally_frame_retained r.2 hv y j q hq).1
    change q.time = evtTime r j at hqt
    have hqs := (AC.optTally_iff.mp (Family.optimistic_event hv y hq hk)).1
    obtain ⟨_, _, hAs, _, _⟩ := walkInput_of_head_cast r hv hQ hQa
    have hlt' : s < q.slot := by rwa [hqs, hqt, htime, ← hAs]
    obtain ⟨c, k, hkj, hc, hcs, hzc⟩ := optimistic_supporter_before_cast hv
      (outage_optimistic_committee_budget hv hout) (Nat.zero_le _) hq hk hy hz ha le_rfl
      (fun _ => own_head_absent_of_tally_lt hv hy hQi hQa hqi hlt hk)
    obtain ⟨W, hW, hWc, hw⟩ := emittedAt_iff.mp hc
    obtain ⟨m, hm⟩ := honestHeadAt_of_recorded hv hW hWc hw
    exact run_extends_total clean (votes s x hx _ k m c hkj (hBefore hkj) hm (hcs ▸ hlt')) hzc

/-- At an honest pre-stop cast, either the finalized root already covers the
origin or the original emitting walk has compatible locks above a comparable root. -/
private theorem outage_cast_step_of_above_root (clean : CleanRun r) (hfail : FaultyShort r)
    (hout : OutagePolicy r T b₀ b₁) (svc : ACServiceBefore r b₀)
    (above : ∀ {y j s x q a}, OutageVotesBefore r b₀ j → OriginBy r b₀ s x → s < a.slot →
      r.2.point.HonestAt y (evtTime r j) → evtTime r j ≤ b₀ →
      q ∈ Reads.talliesAt r y j → q.emittedHead = some a →
      RunExtends r ⟨q.frame.F.root, .pending⟩ x →
      (∀ c, EventWithin r j c → CompatibleNodes r x c) →
      (let L := (Reads.atCut r y j).node.ac
       let sp := Family.params (Reads.atCut r y j)
       ∃ A, WalkInput sp q false A ∧
        (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head a) ∧
        (∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry → CompatibleNodes r x l.target) ∧
        (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
        (∀ e ∈ L.envelopes, e ∈ A.envelopes) ∧ ∀ e ∈ L.observations, e ∈ A.observations) →
      RunExtends r x a.target) :
    ∀ j, OutageVotesBefore r b₀ j := by
  intro j
  induction j with
  | zero =>
    intro _ _ _ _ _ _ _ hi
    exact (Nat.not_lt_zero _ hi).elim
  | succ j ih =>
    intro s x hx y i p a hi ht hha hs
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hil | hij
    · exact ih s x hx y i p a hil ht hha hs
    subst i
    have hv := clean.1
    obtain ⟨hj, hy, _⟩ := honestHeadAt_iff.mp hha
    obtain ⟨q, hq, hqa, _⟩ := tally_of_honestHeadAt hv hha
    have ha := emittedAt_of_honestHeadAt hv hha
    have hEv c := outage_compatible_of_event clean hout svc hx ih ha hs ht (z := c)
    obtain ⟨_, _, _, c, hc, _, _, hxc⟩ := outage_origin_supporter hv hout svc hx
    have hg := genesis_le_of_emitted_target hv (emittedAt_of_honestHeadAt hv hc) hxc
    rcases outage_cast_root_compatible clean hfail hj hy hq hqa hg hEv with h | h
    · exact cast_extends_below_root hv hj hy hq hqa h
    · have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
      have hcut : HonestCut r y j := ⟨hj.le, fun hf =>
        hy (r.2.point.faultyAt_mono (laws.cutTime_mono j (j + 1) (Nat.le_succ j) hj) hf)⟩
      have hInput := castLocks_compatible clean hj hy hq hqa
        (fun l hl _ => (cut_locks_anchored hv hcut hl).elim
          (fun he => ⟨_, .inr hg, he ▸ hg.imp fun _ h => ⟨h.1, .refl⟩⟩)
          fun ⟨c, hc, hlc⟩ => ⟨c, hEv c hc, hlc⟩)
        (fun _ _ _ _ hQi hqi hlt hc =>
          outage_compatible_of_tally_at_cast clean hout svc ih hx hy ht hQi hqa hs hqi hlt hc)
      exact above ih hx hs hy ht hq hqa h hEv hInput

/-- Bound the confirmation behind a ready read by the query time, including when
the read uses the finalized floor rather than its local confirmation record. -/
theorem outage_read_origin (clean : CleanRun r) (hfail : FaultyShort r)
    {v : V} {u : Time} (ready : ReadyRead ep r v u) :
    let L := Reads.atCut r v (((epbsSystem ep V).trace r).endCut u)
    let a := confirmedRead r v u
    let f : Node := ⟨L.node.fg.F.root, .pending⟩
    (∃ s x, OriginBy r u s x ∧ 4 * r.1.ΔAC * s ≤ u ∧ RunExtends r a x) ∨
      (RunExtends r a f ∧ (f = ⟨ep.genesisRoot, .pending⟩ ∨
        ∃ s x, OriginBy r u s x ∧ 4 * r.1.ΔAC * s ≤ u ∧ RunExtends r f x)) := by
  let i := ((epbsSystem ep V).trace r).endCut u
  have hi : HonestCut r v i := honestCut_endCut clean.1 ready.1 ready.2.2.1
  have ht := cutTime_endCut_le clean.1 ready.1
  let laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  have pack {a x : Node} (hx : EventWithin r i x) (hax : RunExtends r a x) :
      ∃ s x, OriginBy r u s x ∧ 4 * r.1.ΔAC * s ≤ u ∧ RunExtends r a x := by
    obtain ⟨w, j, p, hj, hw, hc⟩ := hx
    obtain ⟨s, hs⟩ := confirmedEvent_iff_exists_slot.mp hc
    have htime := (laws.cutTime_mono (j + 1) i hj hi.1).trans ht
    exact ⟨s, x, originBy_iff.mpr ⟨w, j, p, hj.trans_le hi.1, htime, hw, hs⟩,
      (slottedConfirmation_time clean.1 hs).1.trans htime, hax⟩
  rcases confirmed_read_below_floor_or_event clean.1 hi with hf | ⟨x, hx, ha⟩
  · refine Or.inr ⟨hf, ?_⟩
    rcases cache_anchored clean hfail hi (Or.inr rfl) with
      hg | ⟨x, hx, hfx⟩
    · exact Or.inl hg
    · exact Or.inr (pack hx hfx)
  · exact Or.inl (pack hx ha)

open Classical in
/-- The original outage run supplies the exact refined prefix, through the stop. -/
theorem outagePrefixSupply : OutagePrefixSupply ep V := by
  apply outagePrefixSupply_iff.mpr
  intro r T b₀ b₁ clean hfail hout _ svc
  have adm := relayed_of_valid clean.1
  have hv := clean.1
  have votes : ∀ j, OutageVotesBefore r b₀ j := by
    apply outage_cast_step_of_above_root clean hfail hout svc
    intro y j s x q a ih hx hs hy ht hq ha hF hEv hInput
    have hkey := emitted_signer_key hv hq ha
    rw [← hkey] at hy hq hInput
    obtain ⟨A, hA, hem, hLocks, hKeep, hEnv, hObs⟩ := hInput
    obtain ⟨_, i, _, c, hc, _, hcs, hxc⟩ := outage_origin_supporter hv hout svc hx
    have he := emittedAt_of_honestHeadAt hv hc
    have hg := genesis_le_of_emitted_target hv he hxc
    have hsup : ∃ c₀ i₀, EmittedAt r c₀ i₀ ∧ c₀.slot < a.slot ∧
        RunExtends r (Start.genesis ep).node c₀.target := ⟨c, i, he, hcs ▸ hs, hg.trans hxc⟩
    have hEv' : ∀ z, EventFrom r (.genesis ep) j z → CompatibleNodes r x z := fun z hz => by
      rcases eventFrom_iff.mp hz with rfl | ⟨w, k, p, l, hk, hw, -, hz⟩
      · exact .inr hg
      · exact hEv z ⟨w, k, p, hk, hw, confirmedEvent_iff_exists_slot.mpr ⟨l, hz⟩⟩
    have hRec := origin_full_receipts clean adm.1 adm.2 svc he (hcs ▸ hs) hxc
      hq ha hy ht (slot_nonneg _) hF hKeep hEnv hObs
    obtain ⟨st, hr, _, hfr, _, _, _, _, _⟩ := Family.castStore_in_cut hq ha
    have hRoot := hfr ▸ AC.erase_injOn hr
    have hj := (head_cast_sends hv hq ha).1.2.1
    have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have hCover := outage_origin_view_cover clean hout svc ih hx hs hq ha hy ht hF
    refine cast_above_origin_of_domain clean hq ha hy hCover hA hem hLocks
      (origin_domain_of_full_checks clean svc he (hcs ▸ hs) hxc hq ha hy ht (slot_nonneg _) hF
        hfail (startsAt_genesis clean) (.inr hg) hsup hKeep
        (fun Y hY att hatt hh hah hn =>
          origin_row_cast_carrier clean svc (startsAt_genesis clean)
            (outage_optimistic_committee_budget hv hout) (by omega)
            hq ha hy ht (slot_nonneg _) hsup hEv' (by
              intro w n p l z hnj hw _ hz
              have hb := (evtTime_mono hv hnj.le hj).trans ht
              obtain ⟨_, k, _, b, hb, hkn, hbs, hzb⟩ :=
                outage_selection_supporter hv hout svc hw hb hz
              exact ⟨b, k, emittedAt_of_honestHeadAt hv hb, hkn, hbs, hzb⟩)
            hF hY hatt hh hah hn hKeep)
        hA ?_) ?_
    · intro B hB hBx
      obtain ⟨⟨w, hwt, hw⟩, P, u, τ, hP, hu, hut, hτ, hτt⟩ := hRec B hB hBx
      refine ⟨⟨P, ⟨u, hu⟩, hP, τ, hτ⟩, Or.inl ?_, ?_⟩
      · simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
        exact ⟨stamp_lt_of_entry hw rfl hwt,
          stamp_lt_of_entry hu ⟨B, w, hw, rfl, hP⟩ hut⟩
      · intro D hD _ heq
        have hDB := hRoot hD hB (congrArg Node.root heq).symm
        subst D
        exact Or.inr ⟨⟨(B, w), hw, rfl, hwt⟩, (P, u), hu, hP, hut,
          (⟨P.slot, P.root, P.payload⟩, τ), hτ,
          (envelopePayload_eq P).symm.trans (payloadId_of_binds hP).symm, hτt⟩
    · intro sp B hB hBx
      obtain ⟨_, P, u, τ, hP, hu, _, hτ, hτt⟩ := hRec B hB hBx
      exact ⟨P, ⟨u, hu⟩, hP, τ, hτt.trans (cast_times hv hq ha (by omega)).2.2, hτ⟩
  apply prefixKernel_of_steps clean
  · intro s x z hx hz
    exact outage_origins_same_slot clean hout svc hx hz
  · intro s z hz
    exact outage_origin_supporter hv hout svc hz
  · intro _ _ _ k x hx y i p a ha ht hs _
    exact votes (i + 1) k x hx y i p a (Nat.lt_succ_self i) ht ha hs
  · intro y u _ ready
    exact Or.inr (outage_read_origin clean hfail ready)

end Consensus.EpbsGoldilocks

end
