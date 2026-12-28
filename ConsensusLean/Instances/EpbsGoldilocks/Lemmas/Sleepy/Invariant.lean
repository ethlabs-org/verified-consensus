module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HonestHead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SelectionTally
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticCastCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp

/-! # The ePBS Sleepy invariant at engine cuts

Confirmation witnesses keep the tally's slot and refined node. The same engine event can
make more than one AC call, and a regular result can be vetoed without ceasing to be an event. -/

-- Keep read agreement and frame provenance alongside their consumers.
set_option linter.style.longFile 2100

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {st : Start}

open Classical in
/-- Observe the selected committee at `t`, charging faults through the Sleepy lookahead. -/
private theorem sleepy_budget_at {t₀ : Time} (committee : CommitteeSleepyFrom r t₀) (s : Nat)
    (t : Time) (ht0 : t₀ ≤ t) (ht : t ≤ r.2.horizon)
    (hp : (Model.protoOf (epbsFamily ep) r.1).participationRole t = some (Role.c1 s))
    (hne : (r.2.sel (.c1 s)).Nonempty) :
    let d := r.2.point.lookAhead (5 * r.1.ΔAC) t
    let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
    let J := (r.2.point.retain d).readyAt ((epbsSystem ep V).cDur (epbsContract ep) r) t ∩ K
    let F := r.2.point.faultyAt d ∩ K
    F.card < J.card ∧ 2 * F.card < K.card := by
  classical
  let d := r.2.point.lookAhead (5 * r.1.ΔAC) t
  let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
  have hsel : (epbsProgress ep V).selected ((epbsSystem ep V).pt r).env
      ((epbsProgress ep V).ext r) t = K := by
    change (Model.sysExternal epbsSchema (epbsFamily ep) V).selected r.1 (r.2.key, r.2.sel) t = K
    simp only [Model.sysExternal]
    rw [hp]
  have hb := committee t ht0 ht
  rw [hsel] at hb
  specialize hb hne.map
  rw [ite_eq_left (le_refl (0 : Time))] at hb
  let J := (r.2.point.retain d).readyAt ((epbsSystem ep V).cDur (epbsContract ep) r) t ∩ K
  let F := r.2.point.faultyAt d ∩ K
  change (1 / 2 : ℚ) * ((J.card + F.card : Nat) : ℚ) < (J.card : ℚ) at hb
  have hJF : (F.card : ℚ) < J.card := by push_cast at hb; linarith
  have hdis : Disjoint J F := by
    rw [Finset.disjoint_left]
    intro v hv hF
    have hready : (r.2.point.retain d).Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v t := by
      simpa [EnvPoint.readyAt] using (Finset.mem_inter.mp hv).1
    exact hready.1 (Finset.mem_inter.mp hF).1
  have hsum : (J ∪ F).card = J.card + F.card := Finset.card_union_of_disjoint hdis
  have hin : J ∪ F ⊆ K := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hle := Finset.card_le_card hin
  have hlt : F.card < J.card := by exact_mod_cast hJF
  change F.card < J.card ∧ 2 * F.card < K.card
  exact ⟨hlt, by omega⟩

/-- Slot starts are ordered as the slots. -/
theorem slotStart_le {V : Type} {E : Env V} {s t : Nat} (h : s ≤ t) :
    4 * E.ΔAC * (s : Int) ≤ 4 * E.ΔAC * (t : Int) :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by linarith [E.ΔAC_pos])

open Classical in
/-- The slot committee is observed at the HEAD deadline and charged through the
regular tally time, clamped to the run horizon. -/
theorem committee_budget_from {t₀ : Time} (committee : CommitteeSleepyFrom r t₀) (s : Nat)
    (ht0 : t₀ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    (hne : (r.2.sel (.c1 s)).Nonempty) :
    let t := 4 * r.1.ΔAC * s + r.1.ΔAC
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
    let J := (r.2.point.retain d).readyAt ((epbsSystem ep V).cDur (epbsContract ep) r) t ∩ K
    let F := r.2.point.faultyAt d ∩ K
    F.card < J.card ∧ 2 * F.card < K.card := by
  let t := 4 * r.1.ΔAC * s + r.1.ΔAC
  let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
  have hΔ := r.1.ΔAC_pos
  have hd : (t / (4 * r.1.ΔAC)).toNat = s := by
    dsimp only [t]
    rw [add_comm, Int.add_mul_ediv_left _ _ (by linarith),
      Int.ediv_eq_zero_of_lt hΔ.le (by linarith)]
    simp
  have hp : (Model.protoOf (epbsFamily ep) r.1).participationRole t = some (Role.c1 s) := by
    change some (Role.c1 (t / (4 * r.1.ΔAC)).toNat) = _
    rw [hd]
  have hlook : r.2.point.lookAhead (5 * r.1.ΔAC) t = d := by
    unfold EnvPoint.lookAhead
    dsimp only [t, d]
    congr 1
    ring
  simpa only [hlook] using sleepy_budget_at committee s t ht0 ht hp hne

open Classical in
/-- `committee_budget_from` for every slot from the start on. -/
theorem sleepy_committee_budget (sleepy : SleepyFrom r st) (y : V) {s : Nat} (hs : st.slot ≤ s)
    (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon) :
    let t := 4 * r.1.ΔAC * s + r.1.ΔAC
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
    let J := (r.2.point.retain d).readyAt ((epbsSystem ep V).cDur (epbsContract ep) r) t ∩ K
    let F := r.2.point.faultyAt d ∩ K
    F.card < J.card ∧ 2 * F.card < K.card :=
  committee_budget_from sleepy.committee s
    ((slotStart_le hs).trans (le_add_of_nonneg_right r.1.ΔAC_pos.le)) ht
    (headSeats_nonempty sleepy.clean.1 y s)

open Classical in
/-- **Fewer than half of a slot's committee is compromised by the committee clause's look-ahead**
`min (t + 5Δ) horizon` from any time `t` of the slot within the horizon. -/
theorem committee_half_at (sleepy : SleepyFrom r st) (y : V) {s : Nat} (hs : st.slot ≤ s) {t : Time}
    (hlo : 4 * r.1.ΔAC * s ≤ t) (hhi : t < 4 * r.1.ΔAC * (s + 1 : Nat)) (hth : t ≤ r.2.horizon) :
    2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) (min (t + 5 * r.1.ΔAC) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats := by
  have hΔ := r.1.ΔAC_pos
  have hv := sleepy.clean.1
  have hquot : t / (4 * r.1.ΔAC) = (s : Int) :=
    (Int.ediv_eq_iff_of_pos (by linarith)).mpr ⟨by linarith, by push_cast at hhi; linarith⟩
  have hp : (Model.protoOf (epbsFamily ep) r.1).participationRole t = some (.c1 s) :=
    congrArg (fun n => some (Role.c1 n)) ((congrArg Int.toNat hquot).trans (Int.toNat_natCast s))
  have h := (sleepy_budget_at sleepy.committee s t ((slotStart_le hs).trans hlo) hth hp
    (headSeats_nonempty hv y s)).2
  rw [Finset.card_map, headSeats_card hv, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
    Finset.filter_map, Finset.card_map] at h
  convert h using 4
  simp [EnvPoint.HonestAt, EnvPoint.lookAhead]
  rfl

open Classical in
/-- `committee_half_at` from the HEAD duty: the look-ahead is the regular tally's time. -/
theorem sleepy_committee_faults (sleepy : SleepyFrom r st) (y : V) {s : Nat} (hs : st.slot ≤ s)
    (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon) :
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    2 * ((r.2.sel (.c1 s)).filter (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card <
      min (Fintype.card V) ep.headSeats := by
  have hΔ := r.1.ΔAC_pos
  have h := committee_half_at sleepy y hs (by linarith) (by push_cast; linarith) ht
  rwa [show 4 * r.1.ΔAC * s + r.1.ΔAC + 5 * r.1.ΔAC = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC by ring] at h

open Classical in
/-- The retained ready seats of a Sleepy batch outnumber its faulty seats and each
has a recorded cast. Retained readiness certifies honesty through the lookahead,
not just at the cast deadline. -/
theorem sleepy_counted_casts (sleepy : SleepyFrom r st) (y : V) {s : Nat} (hs : st.slot ≤ s)
    (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon) :
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    let K := r.2.sel (.c1 s)
    ∃ S ⊆ K, (K.filter (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card < S.card ∧
      ∀ k ∈ S, r.2.point.HonestAt (r.2.key k) d ∧
        ∃ a i, EmittedAt r a i ∧ a.signer = k ∧ a.slot = s := by
  classical
  let t := 4 * r.1.ΔAC * s + r.1.ΔAC
  let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
  let K := r.2.sel (.c1 s)
  let S := K.filter fun k =>
    (r.2.point.retain d).Ready ((epbsSystem ep V).cDur (epbsContract ep) r) (r.2.key k) t
  let F := K.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) d
  have hS : S.map r.2.key.toEmbedding =
      (r.2.point.retain d).readyAt ((epbsSystem ep V).cDur (epbsContract ep) r) t ∩
        K.map r.2.key.toEmbedding := by
    ext v
    simp [S, EnvPoint.readyAt, and_comm]
  have hF : F.map r.2.key.toEmbedding = r.2.point.faultyAt d ∩ K.map r.2.key.toEmbedding := by
    ext v
    simp [F, EnvPoint.HonestAt, and_comm]
  have hbudget := (sleepy_committee_budget sleepy y hs ht).1
  change (r.2.point.faultyAt d ∩ K.map r.2.key.toEmbedding).card <
    ((r.2.point.retain d).readyAt ((epbsSystem ep V).cDur (epbsContract ep) r) t ∩
      K.map r.2.key.toEmbedding).card at hbudget
  rw [← hF, ← hS, Finset.card_map, Finset.card_map] at hbudget
  refine ⟨S, Finset.filter_subset .., hbudget, ?_⟩
  intro k hk
  obtain ⟨hkK, hr⟩ := Finset.mem_filter.mp hk
  have htd : t ≤ d := le_min (by dsimp only [t]; linarith [r.1.ΔAC_pos]) ht
  exact ⟨hr.1, ready_seat_casts r sleepy.clean.1 hkK
    (by linarith [r.1.ΔAC_pos, twelve_le_cDur (r := r)])
    ⟨fun hf => hr.1 (r.2.point.faultyAt_mono htd hf), hr.2⟩ ht⟩

open Classical in
/-- The two-Δ committee bound from slot `σ` on, including slots cut off before their HEAD
deadline. -/
def OptimisticCommitteeBudget (r : (epbsSystem ep V).Run) (σ : Nat) : Prop :=
  ∀ (s : Nat) (d : Time), σ ≤ s → 4 * r.1.ΔAC * s ≤ d → d ≤ r.2.horizon →
    d ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC → (r.2.sel (.c1 s)).Nonempty →
    2 * ((r.2.sel (.c1 s)).filter (fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) d)).card < min (Fintype.card V) ep.headSeats

open Classical in
theorem optimisticCommitteeBudget_iff {σ : Nat} : OptimisticCommitteeBudget r σ ↔
    ∀ (s : Nat) (d : Time), σ ≤ s → 4 * r.1.ΔAC * s ≤ d → d ≤ r.2.horizon →
      d ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC → (r.2.sel (.c1 s)).Nonempty →
      2 * ((r.2.sel (.c1 s)).filter (fun k =>
        ¬ r.2.point.HonestAt (r.2.key k) d)).card < min (Fintype.card V) ep.headSeats := by
  rfl

/-- The read's own time is a committee observation, even in a terminal partial slot. -/
theorem sleepy_optimistic_committee_budget (sleepy : SleepyFrom r st) :
    OptimisticCommitteeBudget r st.slot := by
  classical
  intro s d hs hlo hh hhi ⟨k, _⟩
  have hΔ := r.1.ΔAC_pos
  refine (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => ?_)).trans_lt
    (committee_half_at sleepy (r.2.key k) hs hlo (by push_cast; linarith) hh)
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, fun h => hk.2 (honestAt_of_le (le_min (by linarith) hh) h)⟩

theorem RunExtends.trans {a b c : Node} (hab : RunExtends r a b) (hbc : RunExtends r b c) :
    RunExtends r a c :=
  -- refined edges depend on the honest tree, not the frame's final or viable heads
  let ⟨B, hB, hab⟩ := hab; let ⟨_, _, hbc⟩ := hbc; ⟨B, hB, hab.trans hbc⟩

/-- Compatibility with `x` passes down a refined extension. -/
theorem CompatibleNodes.below (clean : CleanRun r) {x c d : Node} (h : CompatibleNodes r x c)
    (hdc : RunExtends r d c) : CompatibleNodes r x d :=
  h.elim (fun h => run_extends_total clean h hdc) fun h => Or.inr (hdc.trans h)

/-- A slotted confirmation on the original run, through time `b` inclusive. -/
def OriginBy (r : (epbsSystem ep V).Run) (b : Time) (s : Nat) (x : Node) : Prop :=
  ∃ y i p, i < r.2.events.length ∧ evtTime r i ≤ b ∧
    r.2.point.HonestAt y (evtTime r i) ∧ SlottedConfirmation r y i p s x

theorem originBy_iff {b : Time} {s : Nat} {x : Node} : OriginBy r b s x ↔
    ∃ y i p, i < r.2.events.length ∧ evtTime r i ≤ b ∧
      r.2.point.HonestAt y (evtTime r i) ∧ SlottedConfirmation r y i p s x := by
  rfl

theorem OriginBy.mono {T b : Time} {s : Nat} {P : Node}
    (h : OriginBy r T s P) (hTb : T ≤ b) : OriginBy r b s P := by
  obtain ⟨y, i, p, hi, ht, hy, hx⟩ := h
  exact ⟨y, i, p, hi, ht.trans hTb, hy, hx⟩

/-- Sleepy safety inputs for clients reasoning through `b` on the original run.
`voteLine` preserves the direction and the refined status of the origin. -/
structure PrefixKernel (r : (epbsSystem ep V).Run) (b : Time) : Prop where
  origins : ∀ s t x z, OriginBy r b s x → OriginBy r b t z → CompatibleNodes r x z
  voteLine : ∀ s x, OriginBy r b s x → ∀ y i p v, HonestHeadAt r y i p v →
    evtTime r i ≤ b → s < v.slot → RunExtends r x v.target
  readOrigin : ∀ y T, T ≤ b → ReadyRead ep r y T →
    let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut T)
    let a := confirmedRead r y T
    let f : Node := ⟨L.node.fg.F.root, .pending⟩
    a = ⟨ep.genesisRoot, .pending⟩ ∨
      (∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r a x) ∨
      (RunExtends r a f ∧ (f = ⟨ep.genesisRoot, .pending⟩ ∨
        ∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r f x))

/-- Assemble the shared prefix kernel from same-slot agreement, honest supporters,
directed carry, and read provenance. The two regimes supply these on the original run.
Agreement through slot `s` and the votes through slot `s` give the votes through slot `s + 1`. -/
theorem prefixKernel_of_steps {b : Time} (clean : CleanRun r)
    (same : ∀ s x z, OriginBy r b s x → OriginBy r b s z → CompatibleNodes r x z)
    (supporter : ∀ s z, OriginBy r b s z → ∃ y i p v, HonestHeadAt r y i p v ∧
      evtTime r i ≤ b ∧ v.slot = s ∧ RunExtends r z v.target)
    (carry : ∀ s,
      (∀ k l x z, k ≤ s → l ≤ s → OriginBy r b k x → OriginBy r b l z → CompatibleNodes r x z) →
      (∀ k x, OriginBy r b k x → ∀ y i p v, HonestHeadAt r y i p v →
        evtTime r i ≤ b → k < v.slot → v.slot ≤ s → RunExtends r x v.target) →
      ∀ k x, OriginBy r b k x → ∀ y i p v, HonestHeadAt r y i p v →
        evtTime r i ≤ b → k < v.slot → v.slot ≤ s + 1 → RunExtends r x v.target)
    (readOrigin : ∀ y T, T ≤ b → ReadyRead ep r y T →
      let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut T)
      let a := confirmedRead r y T
      let f : Node := ⟨L.node.fg.F.root, .pending⟩
      a = ⟨ep.genesisRoot, .pending⟩ ∨
        (∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r a x) ∨
        (RunExtends r a f ∧ (f = ⟨ep.genesisRoot, .pending⟩ ∨
          ∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r f x))) :
    PrefixKernel r b := by
  let Votes (s : Nat) := ∀ k x, OriginBy r b k x → ∀ y i p v, HonestHeadAt r y i p v →
    evtTime r i ≤ b → k < v.slot → v.slot ≤ s → RunExtends r x v.target
  -- an honest supporter of the later origin is a common descendant
  have later {s k l x z} (votes : Votes s) (hl : l ≤ s) (hkl : k < l) (hx : OriginBy r b k x)
      (hz : OriginBy r b l z) : CompatibleNodes r x z := by
    obtain ⟨y, i, p, v, hv, ht, rfl, hline⟩ := supporter l z hz
    exact run_extends_total clean (votes k x hx y i p v hv ht hkl hl) hline
  have agree {s} (votes : Votes s) k l x z (hk : k ≤ s) (hl : l ≤ s) (hx : OriginBy r b k x)
      (hz : OriginBy r b l z) : CompatibleNodes r x z := by
    rcases lt_trichotomy k l with h | rfl | h
    exacts [later votes hl h hx hz, same k x z hx hz, (later votes hk h hz hx).symm]
  have votes s : Votes s := by
    induction s with
    | zero => intro k x _ y i p v _ _ hk hs; omega
    | succ s ih => exact carry s (agree ih) ih
  exact ⟨fun s t x z => agree (votes (max s t)) s t x z (le_max_left ..) (le_max_right ..),
    fun s x hx y i p v hv ht hs => votes v.slot s x hx y i p v hv ht hs le_rfl, readOrigin⟩

/-- The call that appends a tally replays as a step other than a restart, and the tally is among
those that the step puts on top of its pre-state's. -/
private theorem tallyDelta_step (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : e ∈ eventLog r y j)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)} (hq : q ∈ tallyDelta e) :
    ∃ self, (epbsAC (Family.params (Reads.atCut r y j))).step self e.acPre ℓ.frame (evtTime r j)
        ℓ.call = (e.acPost, ℓ.emits) ∧ ℓ.call ≠ .restart ∧
      ∀ qs, e.acPost.tallies = qs ++ e.acPre.tallies → q ∈ qs := by
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv he hℓ
  rw [tallyDelta_eq] at hq
  refine ⟨self, hr, fun h => ?_, fun qs h => by
    rwa [h, List.length_append, Nat.add_sub_cancel, List.take_left] at hq⟩
  rw [h] at hr
  have ht : e.acPost.tallies = e.acPre.tallies := (congrArg (·.1.tallies) hr).symm
  rw [ht, Nat.sub_self, List.take_zero] at hq
  cases hq

/-- **An early HEAD is counted in every later regular tally of its slot**: the tally of an honest
validator holds it, or two other ballots of its signer. The tally need not have written a lock. -/
private theorem regular_holds_early (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (svc : ACService r g b) {x y : V} {i j : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (ha : SendOrAdmitAt r x i (.head a))
    (hy : r.2.point.HonestAt y (evtTime r j)) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .regular) (hs : a.slot = q.slot)
    (hg : g ≤ 4 * r.1.ΔAC * q.slot) (hb : evtTime r j ≤ b)
    (hi : evtTime r i ≤ 4 * r.1.ΔAC * q.slot + 5 * r.1.ΔAC) : HoldsOrEquivocates q.heads a := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hj, _, hnr, _, A, hReg, hA, _, hrst, _⟩ := Family.regular_event hv y hq hk
  obtain ⟨-, hjoin, hheld, _⟩ := AC.regTally_iff.mp hReg
  have ht := ((tallyRead_timing hv hj hq).1 hk).1
  have hslot : (Family.params (Reads.atCut r y j)).slot q.time = q.slot + 1 := by
    rw [(tally_frame_retained r.2 hv y j q hq).1]
    refine ProtocolBlocks.slot_of_mem _ (q.slot + 1) ?_ ?_
    · change 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) ≤ evtTime r j
      push_cast
      linarith
    · change evtTime r j < 4 * r.1.ΔAC * ((q.slot + 1 + 1 : Nat) : Int)
      push_cast
      linarith
  have hrs k (hkj : k ≤ j) (hR : RestartAt r y k) : evtTime r k ≤ 4 * r.1.ΔAC * a.slot := by
    have h := restart_le_of_joined hv hnr hrst hjoin k hkj hR
    rwa [hslot, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← hs] at h
  obtain ⟨p, e, he, hqe⟩ := (mem_talliesAt_iff hv).mp hq
  obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac he hqe
  rw [← hs] at hg hi ht
  have hmax : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) ≤
      4 * r.1.ΔAC * a.slot + 5 * r.1.ΔAC := max_le (max_le hi (by linarith)) (by linarith)
  rcases head_held_of_row hv (headRelayRow_of_service hv svc) hx ha (evtTime_nonneg hv i)
    (T := evtTime r j) (by linarith) (by linarith) hy ⟨p, e, ℓ, he, hℓ⟩ hb le_rfl hrs with
    ⟨u, _, hu⟩ | ⟨a₁, a₂, hne, h₁, h₂, hk₁, hk₂, hs₁, hs₂, ⟨u₁, _, hu₁⟩, u₂, _, hu₂⟩
  · exact holdsOrEquivocates_iff.mpr (.inl (hheld a u (hA _ hu) hs))
  · exact holdsOrEquivocates_iff.mpr (.inr ⟨a₁, hheld a₁ u₁ (hA _ hu₁) (hs₁.trans hs), a₂,
      hheld a₂ u₂ (hA _ hu₂) (hs₂.trans hs), hne, h₁, h₂, hk₁, hk₂, hs₁, hs₂⟩)

/-- **A message sent before the early cutoff of a slot reaches the next slot's voting call before
its freeze**, if that call consumes it. -/
private theorem nextSlot_early_relay_at_call (hv : (epbsSystem ep V).Valid r)
    {g b : Time} (svc : ACService r g b)
    {c : HeadVote (Fintype.card V)} {w : V} {s j i p : Nat}
    (hc : EmittedAt r c j) (hs : c.slot = s + 1) (hjb : evtTime r j ≤ b)
    (hi : r.2.point.HonestAt w (evtTime r i)) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hia : evtTime r i < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    {m : Message (Fintype.card V)} (hm : SendOrAdmitAt r w i m)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key c.signer) j))}
    (he : (eventLog r (r.2.key c.signer) j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key c.signer) j)))}
    (hℓ : e.cut = .ac ℓ) (huse : Consumes e (evtTime r j) m) :
    ∃ d ≤ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC, RetainedBefore e.acPre m d := by
  obtain ⟨R, hR, hRc, hh⟩ := emittedAt_iff.mp hc
  obtain ⟨_, hj, hjc, _⟩ := head_cast_sends hv hR hRc
  have hΔ := r.1.ΔAC_pos
  have hd {k : Nat} (hk : k ≤ j) : deadline r (r.2.key c.signer) k (max (evtTime r i) g) r.1.ΔAC ≤
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    have h := Family.deadline_le (τ := max (evtTime r i) g) (δ := r.1.ΔAC)
      (fun l hl hR' => head_cast_restarts hv hR hRc l (hl.trans hk) hR')
    rw [hs, Nat.add_sub_cancel] at h
    have hmax : max (max (evtTime r i) g) (4 * r.1.ΔAC * s) ≤
        4 * r.1.ΔAC * s + 2 * r.1.ΔAC := max_le (max_le hia.le (by linarith)) (by linarith)
    linarith
  have hdj := (hd le_rfl).trans (show _ ≤ evtTime r j by rw [hs] at hjc; push_cast at hjc; linarith)
  obtain ⟨use, he', k, _, _, hkj, _, _, _, hKeep⟩ :=
    svc.message w i m hi hm _ j p e ℓ (hj ▸ hh) he hℓ (hdj.trans hjb) hdj
  obtain rfl : use = e := Option.some.inj (he'.symm.trans he)
  exact ⟨_, hd (hkj.elim (·.le) (·.1.le)), hKeep huse⟩

/-- An envelope admitted before the predecessor's early cutoff has a pre-freeze
receipt at the actual successor call that consumes it. -/
theorem nextSlot_early_envelope_relay_at_call (hv : (epbsSystem ep V).Valid r)
    {g b : Time} (svc : ACService r g b)
    {c : HeadVote (Fintype.card V)} {w : V} {s j m p : Nat}
    (hc : EmittedAt r c j) (hs : c.slot = s + 1)
    (hjb : evtTime r j ≤ b)
    (hmH : r.2.point.HonestAt w (evtTime r m)) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hmEarly : evtTime r m < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    {P : Envelope (Fintype.card V)} (had : SendOrAdmitAt r w m (.envelope P))
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key c.signer) j))}
    (he : (eventLog r (r.2.key c.signer) j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key c.signer) j)))}
    (hℓ : e.cut = .ac ℓ) (huse : Consumes e (evtTime r j) (.envelope P)) :
    RetainedBefore e.acPre (.envelope P) (4 * r.1.ΔAC * s + 3 * r.1.ΔAC) := by
  obtain ⟨d, hd, u, hu, hmem⟩ :=
    nextSlot_early_relay_at_call hv svc hc hs hjb hmH hg hmEarly had he hℓ huse
  exact ⟨u, hu.trans_le hd, hmem⟩

/-- An envelope admitted by a predecessor voter by its voting deadline has a
pre-freeze receipt at a successor call which consumes that envelope. -/
theorem nextSlot_envelope_relay_at_call (hv : (epbsSystem ep V).Valid r)
    {g b : Time} (svc : ACService r g b)
    {a c : HeadVote (Fintype.card V)} (hg : g ≤ 4 * r.1.ΔAC * a.slot) {i j m p : Nat}
    (ha : EmittedAt r a i) (hc : EmittedAt r c j) (hs : c.slot = a.slot + 1) (hm : m ≤ i)
    (hjb : evtTime r j ≤ b)
    {P : Envelope (Fintype.card V)} (had : SendOrAdmitAt r (r.2.key a.signer) m (.envelope P))
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key c.signer) j))}
    (he : (eventLog r (r.2.key c.signer) j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key c.signer) j)))}
    (hℓ : e.cut = .ac ℓ) (huse : Consumes e (evtTime r j) (.envelope P)) :
    RetainedBefore e.acPre (.envelope P) (4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC) := by
  obtain ⟨Q, hQ, hQa, hh⟩ := emittedAt_iff.mp ha
  obtain ⟨hSend, hi, _, hhi⟩ := head_cast_sends hv hQ hQa
  have hmi := evtTime_mono hv hm hSend.2.1
  exact nextSlot_early_envelope_relay_at_call hv svc hc hs hjb (honestAt_of_le (hi ▸ hmi) hh) hg
    ((hmi.trans hhi).trans_lt (by linarith [r.1.ΔAC_pos])) had he hℓ huse

/-- The successor's recorded voter view reads a pool that retains every honest previous-slot
HEAD before the freeze. This is the pool of the tally's writing call, not the end of the event. -/
theorem nextSlot_voter_pool (hv : (epbsSystem ep V).Valid r)
    {g b : Time} (svc : ACService r g b)
    {c : HeadVote (Fintype.card V)} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqc : q.emittedHead = some c) (hc : r.2.point.HonestAt (r.2.key c.signer) q.time) :
    let y := r.2.key c.signer
    let sp := Family.params (Reads.atCut r y j)
    ∃ W, q.heads = AC.views sp W q.frame q.time false ∧
      W.heads ⊆ (Reads.atCut r y (j + 1)).node.ac.heads ∧
      (evtTime r j ≤ b →
        ∀ a w i, SendOrAdmitAt r w i (.head a) → r.2.point.HonestAt w (evtTime r i) →
        g ≤ 4 * r.1.ΔAC * a.slot → evtTime r i < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC →
        c.slot = a.slot + 1 →
        RetainedBefore W (.head a) (4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)) ∧
      (Reads.atCut r y j).node.ac.blocks ⊆ W.blocks ∧
      ∃ (p : Nat) (e : LogEntry sp) (ℓ : Goldilocks.ACLabel (epbsAC sp)),
        (eventLog r y j)[p]? = some e ∧ e.cut = .ac ℓ ∧
        q.frame = eraseFrame ℓ.frame ∧ AC.joined sp e.acPre (evtTime r j) ∧
        q ∈ tallyDelta e ∧ e.acPre.envelopes ⊆ W.envelopes := by
  intro y sp
  obtain ⟨p, e, he, hdelta⟩ := (mem_talliesAt_iff hv).mp hq
  obtain ⟨ℓ, hcut⟩ := tallyDelta_ac he hdelta
  have hem := List.mem_of_getElem? he
  obtain ⟨self, hr, hnr, hmem⟩ := tallyDelta_step hv hem hcut hdelta
  obtain ⟨_, hk, hs, _, _⟩ := walkInput_of_head_cast r hv hq hqc
  obtain ⟨qs, hqs, hV⟩ := AC.voter_step e.acPre ℓ.frame (evtTime r j) self ℓ.call hnr
  rw [congrArg Prod.fst hr] at hqs hV
  obtain ⟨hf, ht, W, hW, hrestart, hin, hout, henv, hblocks⟩ := hV q (hmem qs hqs) hk
  have hj : AC.joined sp e.acPre (evtTime r j) := by
    have hj := (AC.voterTally_iff.mp hW).2.2
    unfold AC.joined at hj ⊢
    rwa [hrestart, ht] at hj
  refine ⟨W, (AC.voterTally_iff.mp hW).1, fun _ hx => entry_heads_cut hv y hem _ (hout _ hx),
    ?_, fun _ hx => hblocks _ (blocks_before_entry hv hem hx),
    p, e, ℓ, he, hcut, hf, hj, hdelta, fun _ hx => henv _ hx⟩
  intro hjb a w i ha hi hg hearly hslot
  have hqslot : q.slot = a.slot := by
    rw [(AC.voterTally_iff.mp hW).2.1, ← hs, hslot, Nat.add_sub_cancel]
  have huse : Consumes e (evtTime r j) (.head a) :=
    ⟨ℓ, hcut, hj, Or.inl ⟨q, (tallyDelta_eq e) ▸ hdelta, hqslot⟩⟩
  obtain ⟨d, hd, hret⟩ := nextSlot_early_relay_at_call hv svc
    (emittedAt_iff.mpr ⟨q, hq, hqc, hc⟩) hslot hjb hi hg hearly ha he hcut huse
  exact AC.counts_mono hret fun x hx =>
    let hx' := List.mem_filter.mp hx
    List.mem_filter.mpr ⟨hin x hx'.1, decide_eq_true ((of_decide_eq_true hx'.2).trans_le hd)⟩

/-- In a subpool of the successor cut, an honest signer's counted ballot must be an
actual entry: the alternative would give two distinct honest emissions of one slot. -/
theorem nextSlot_counted_head (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : j < r.2.events.length) {P : Pool (Fintype.card V) Node}
    (hP : P ⊆ (Reads.atCut r y (j + 1)).node.ac.heads) {a : HeadVote (Fintype.card V)}
    (hh : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)) (ha : P.counts a) :
    ∃ u, (a, u) ∈ P ∧ ∃ i < j + 1, EmittedAt r a i := by
  have emit {b : HeadVote (Fintype.card V)} (hb : b ∈ P.map Prod.fst)
      (hs : b.signer = a.signer) : ∃ u, (b, u) ∈ P ∧ ∃ i < j + 1, EmittedAt r b i := by
    obtain ⟨⟨b', u⟩, hb', hb⟩ := List.mem_map.mp hb
    change b' = b at hb
    subst b'
    exact ⟨u, hb', pool_ballot_emitted hv (Nat.succ_le_of_lt hj) (hP hb') (hs ▸ hh)⟩
  rcases ha with ha | ⟨b, hb, c, hc, hne, hbs, hcs, hbk, hck⟩
  · exact emit ha rfl
  · obtain ⟨_, _, i, _, hbi⟩ := emit hb hbk
    obtain ⟨_, _, k, _, hck'⟩ := emit hc hck
    exact (hne (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b c i k hbi hck'
      (hbk.trans hck.symm) (hbs.trans hcs.symm))).elim

/-- An honest, stamped ballot is held and supported by the merged voter view, and merging
cannot introduce a different ballot of that signer. -/
theorem nextSlot_supported_unique (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : j < r.2.events.length) {q : Tally (Fintype.card V)}
    (W : State (Fintype.card V))
    (hview : q.heads = AC.views (Family.params (Reads.atCut r y j)) W q.frame q.time false)
    (hW : W.heads ⊆ (Reads.atCut r y (j + 1)).node.ac.heads)
    {a : HeadVote (Fintype.card V)} (ha : ∃ i, EmittedAt r a i)
    (hh : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)) :
    let sp := Family.params (Reads.atCut r y j)
    let f := Goldilocks.AC.freeze sp (sp.slot q.time)
    a.slot + 1 = sp.slot q.time →
    Pool.counts (W.heads.filter fun z => decide (z.2 < f)) a →
    (∃ B ∈ q.frame.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
      (B.slot = a.slot → a.target.status = .pending)) →
    (∃ B u, (B, u) ∈ W.blocks ∧ B.root = a.target.root ∧ u < f) →
    (a.target.status = .full → ∃ P p B u, (P, p) ∈ W.envelopes ∧ p < f ∧
      (B, u) ∈ W.blocks ∧ B.root = a.target.root ∧ P.Binds B id) →
    a ∈ q.heads.held ∧ a ∈ q.heads.support ∧
      ∀ b ∈ q.heads.held, b.signer = a.signer → b = a := by
  intro sp f hs hcounts hroot hblock hfull
  obtain ⟨u, hu, -⟩ := nextSlot_counted_head hv hj
    (fun _ hz => hW (List.mem_filter.mp hz).1) hh hcounts
  obtain ⟨huW, huf⟩ := List.mem_filter.mp hu
  have hslot : a.slot = sp.slot q.time - 1 := by omega
  rw [hview]
  obtain ⟨hheld, hsup⟩ := AC.views_mem_of_pool (by omega) hslot
    ⟨u, of_decide_eq_true huf, huW⟩ hroot hblock hfull
  refine ⟨hheld, hsup, fun b hb hk => ?_⟩
  obtain ⟨hbslot, hbcount⟩ := AC.views_held_counts hb
  obtain ⟨_, _, k, _, hbk⟩ := nextSlot_counted_head hv hj hW (hk ▸ hh) hbcount
  obtain ⟨i, hai⟩ := ha
  exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a k i hbk hai hk
    (hbslot.trans hslot.symm)

open Classical in
/-- **The honest seats among the participants of a view of slot `s` outnumber the others**, when
every HEAD of the slot whose signer is honest through the look-ahead is counted: a ready member
casts, and the other participants are compromised by then. -/
theorem honest_participants_majority (sleepy : SleepyFrom r st) (y : V) {s : Nat}
    (hs : st.slot ≤ s) (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    {P : Finset (Fin (Fintype.card V))} (hP : P ⊆ r.2.sel (.c1 s)) :
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    (∀ a i, EmittedAt r a i → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) d →
      a.signer ∈ P) →
    let H := P.filter fun k => r.2.point.HonestAt (r.2.key k) d
    (P \ H).card < H.card := by
  intro d hvote H
  obtain ⟨S, -, hcard, hcasts⟩ := sleepy_counted_casts sleepy y hs ht
  refine ((Finset.card_le_card fun k hk => ?_).trans_lt hcard).trans_le
    (Finset.card_le_card fun k hk => ?_)
  · obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hk
    exact Finset.mem_filter.mpr ⟨hP hp, fun hh => hn (Finset.mem_filter.mpr ⟨hp, hh⟩)⟩
  · obtain ⟨hh, a, i, hE, rfl, has⟩ := hcasts k hk
    exact Finset.mem_filter.mpr ⟨hvote a i hE has hh, hh⟩

/-- The signer of an honest HEAD is honest at the cut after its emission. -/
theorem emittedAt_honestCut (hv : (epbsSystem ep V).Valid r) {c : HeadVote (Fintype.card V)}
    {i : Nat} (hc : EmittedAt r c i) : HonestCut r (r.2.key c.signer) (i + 1) := by
  obtain ⟨Q, hQ, hQc, hh⟩ := emittedAt_iff.mp hc
  exact ⟨emittedAt_lt_length hv hc,
    show r.2.point.HonestAt _ (evtTime r i) from (head_cast_sends hv hQ hQc).2.1 ▸ hh⟩

open Classical in
/-- The strict majority is of actual participants, not of the entire sampled committee. -/
theorem nextSlot_participant_margin (sleepy : SleepyFrom r st) (y : V) {s : Nat}
    (hs : st.slot ≤ s) (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    {D : Declaration (Fintype.card V) Node} (hseats : D.participants ⊆ r.2.sel (.c1 s)) :
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    (∀ a i, EmittedAt r a i → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) d →
      a ∈ D.held) →
    let H := D.participants.filter fun k => r.2.point.HonestAt (r.2.key k) d
    D.participants.card < 2 * H.card := by
  intro d hheld H
  have h : (D.participants \ H).card < H.card := honest_participants_majority sleepy y hs ht hseats
    fun a i hE has hh => Finset.mem_image.mpr ⟨a, hheld a i hE has hh, rfl⟩
  have h' : (D.participants \ H).card + H.card = D.participants.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  exact (by omega : D.participants.card < 2 * H.card)

/-- The participants of the successor voter view of a HEAD of slot `s + 1` are seats of slot `s`,
and a held ballot whose signer is honest at the cast is of slot `s`, emitted by its signer, and the
only one held of that signer. -/
theorem nextSlot_view_seats (hv : (epbsSystem ep V).Valid r) {g b : Time} (svc : ACService r g b)
    {c : HeadVote (Fintype.card V)} {j s : Nat} (hs : c.slot = s + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqc : q.emittedHead = some c) (hc : r.2.point.HonestAt (r.2.key c.signer) q.time) :
    q.heads.participants ⊆ r.2.sel (.c1 s) ∧
      ∀ a ∈ q.heads.held, r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) →
        a.slot = s ∧ (∃ i, EmittedAt r a i) ∧ ∀ b ∈ q.heads.held, b.signer = a.signer → b = a := by
  have hj := (head_cast_sends hv hq hqc).1.2.1
  obtain ⟨W, hview, hW, -⟩ := nextSlot_voter_pool hv svc hq hqc hc
  have counted {a} (ha : a ∈ q.heads.held) : a.slot = s ∧ W.heads.counts a := by
    rw [hview] at ha
    obtain ⟨has, hcount⟩ := AC.views_held_counts ha
    rw [(cast_times hv hq hqc (by omega)).1, hs, Nat.add_sub_cancel] at has
    exact ⟨has, hcount⟩
  have emitted {a} (ha : a ∈ q.heads.held)
      (hh : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)) : ∃ i, EmittedAt r a i := by
    obtain ⟨_, _, i, _, hi⟩ := nextSlot_counted_head hv hj hW hh (counted ha).2
    exact ⟨i, hi⟩
  refine ⟨fun k hk => ?_, fun a ha hh => ⟨(counted ha).1, emitted ha hh, fun b hb hk => ?_⟩⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨rfl, hcount⟩ := counted ha
    have seat {b : HeadVote (Fintype.card V)} (hb : b ∈ W.heads.map Prod.fst) :
        b.signer ∈ r.2.sel (.c1 b.slot) := by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
      exact (Compat.seated_iff.mp (Compat.seated_atCut hv _ (j + 1))).2 z (hW hz)
    rcases hcount with hm | ⟨b, hb, _, _, _, hbs, _, hbk, _⟩
    · exact seat hm
    · exact hbk ▸ hbs ▸ seat hb
  · obtain ⟨i, hi⟩ := emitted hb (hk ▸ hh)
    obtain ⟨k, hk'⟩ := emitted ha hh
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a i k hi hk' hk
      ((counted hb).1.trans (counted ha).1.symm)

open Classical in
/-- **The held honest majority of a successor voter view.** The participants of the recorded
successor voter view that are honest through the look-ahead are a strict majority, each holding
exactly one ballot, emitted by its signer in the predecessor slot. Membership in `held` needs only
the ballot's stamp before the freeze, not its target's resolution in the cast frame, so no floor
hypothesis is needed. -/
theorem nextSlot_view_majority (hv : (epbsSystem ep V).Valid r)
    {g b : Time} (svc : ACService r g b)
    {c : HeadVote (Fintype.card V)} {j s : Nat} (hg : g ≤ 4 * r.1.ΔAC * s) (hs : c.slot = s + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqc : q.emittedHead = some c) (hc : r.2.point.HonestAt (r.2.key c.signer) q.time)
    (hjb : evtTime r j ≤ b)
    (margin : let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
      q.heads.participants ⊆ r.2.sel (.c1 s) →
      (∀ a i, EmittedAt r a i → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) d →
        a ∈ q.heads.held) →
      (∀ k ∈ q.heads.participants, r.2.point.HonestAt (r.2.key k) d →
        ∃ a i, EmittedAt r a i ∧ a.signer = k ∧ a.slot = s) →
      q.heads.participants.card < 2 * (q.heads.participants.filter fun k =>
        r.2.point.HonestAt (r.2.key k) d).card) :
    let H := q.heads.participants.filter fun k =>
      r.2.point.HonestAt (r.2.key k) (min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon)
    q.heads.participants.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧
        (∃ i, EmittedAt r a i ∧ a.slot = s) ∧ ∀ b ∈ q.heads.held, b.signer = k → b = a := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨⟨-, hj, -⟩, _, _, hhi⟩ := head_cast_sends hv hq hqc
  rw [hs] at hhi
  push_cast at hhi
  let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
  have hjd {k} (h : r.2.point.HonestAt (r.2.key k) d) :
      r.2.point.HonestAt (r.2.key k) (evtTime r j) :=
    honestAt_of_le (le_min (by linarith) (evtTime_bounds hv hj).2) h
  obtain ⟨hseats, huniq⟩ := nextSlot_view_seats hv svc hs hq hqc hc
  have emit k (hp : k ∈ q.heads.participants) (hh : r.2.point.HonestAt (r.2.key k) d) :
      ∃ a ∈ q.heads.held, a.signer = k ∧ (∃ i, EmittedAt r a i ∧ a.slot = s) ∧
        ∀ b ∈ q.heads.held, b.signer = k → b = a := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨has, ⟨i, hi⟩, hu⟩ := huniq a ha (hjd hh)
    exact ⟨a, ha, rfl, ⟨i, hi, has⟩, hu⟩
  refine ⟨margin hseats (fun a i ha has hah => ?_) (fun k hp hh => ?_), fun k hk =>
    emit k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2⟩
  · obtain ⟨W, hview, hW, hret, -⟩ := nextSlot_voter_pool hv svc hq hqc hc
    obtain ⟨hslot, hfreeze, _⟩ := cast_times hv hq hqc (by omega)
    rw [hs, Nat.add_sub_cancel, ← has] at hfreeze
    obtain ⟨Q, hQ, hQa, hhonA⟩ := emittedAt_iff.mp ha
    obtain ⟨hSend, hi, _, hib⟩ := head_cast_sends hv hQ hQa
    have hcounts := hret hjb a _ i hSend (hi ▸ hhonA) (has ▸ hg)
      (hib.trans_lt (by linarith)) (hs.trans (congrArg (· + 1) has).symm)
    obtain ⟨u, hu, -⟩ := nextSlot_counted_head hv hj (fun _ hz => hW (List.mem_filter.mp hz).1)
      (hjd hah) hcounts
    obtain ⟨huW, huf⟩ := List.mem_filter.mp hu
    rw [hview]
    exact views_held_of_frozen (by omega) (by omega)
      ⟨u, hfreeze.symm ▸ of_decide_eq_true huf, huW⟩
  · obtain ⟨a, _, hak, ⟨i, hi, has⟩, _⟩ := emit k hp hh
    exact ⟨a, i, hi, hak, has⟩

open Classical in
/-- The recorded successor voter view supplies the majority interface of the carry walk,
once the retained honest targets are resolved before the freeze in that same view. -/
theorem nextSlot_view_certificate (hv : (epbsSystem ep V).Valid r)
    {g b : Time} (svc : ACService r g b)
    {c : HeadVote (Fintype.card V)} {j s : Nat} (hg : g ≤ 4 * r.1.ΔAC * s) (hs : c.slot = s + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqc : q.emittedHead = some c) (hc : r.2.point.HonestAt (r.2.key c.signer) q.time)
    (hjb : evtTime r j ≤ b)
    (margin : let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
      q.heads.participants ⊆ r.2.sel (.c1 s) →
      (∀ a i, EmittedAt r a i → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) d →
        a ∈ q.heads.held) →
      (∀ k ∈ q.heads.participants, r.2.point.HonestAt (r.2.key k) d →
        ∃ a i, EmittedAt r a i ∧ a.signer = k ∧ a.slot = s) →
      q.heads.participants.card < 2 * (q.heads.participants.filter fun k =>
        r.2.point.HonestAt (r.2.key k) d).card)
    {x : Node} (hline : ∀ a i, EmittedAt r a i → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) → Extends q.frame x a.target)
    (hstamps : let sp := Family.params (Reads.atCut r (r.2.key c.signer) j)
      let f := Goldilocks.AC.freeze sp (sp.slot q.time)
      ∀ (W : State sp.n), (Reads.atCut r (r.2.key c.signer) j).node.ac.blocks ⊆ W.blocks →
        ∀ (p : Nat) (e : LogEntry sp) ℓ,
        (eventLog r (r.2.key c.signer) j)[p]? = some e → e.cut = .ac ℓ →
        q.frame = eraseFrame ℓ.frame → AC.joined sp e.acPre (evtTime r j) →
        q ∈ tallyDelta e → e.acPre.envelopes ⊆ W.envelopes →
        ∀ a i, EmittedAt r a i → a.slot = s →
          r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) →
          (∃ B ∈ q.frame.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
            (B.slot = a.slot → a.target.status = .pending)) ∧
          (∃ B u, (B, u) ∈ W.blocks ∧ B.root = a.target.root ∧ u < f) ∧
          (a.target.status = .full → ∃ P p B u, (P, p) ∈ W.envelopes ∧ p < f ∧
            (B, u) ∈ W.blocks ∧ B.root = a.target.root ∧ P.Binds B id)) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
        Extends q.frame x a.target ∧ ∀ b ∈ q.heads.held, b.signer = k → b = a := by
  obtain ⟨⟨-, hj, -⟩, _, _, hhi⟩ := head_cast_sends hv hq hqc
  rw [hs] at hhi
  push_cast at hhi
  obtain ⟨hcslot, hfreeze, _⟩ := cast_times hv hq hqc (by omega)
  rw [hs, Nat.add_sub_cancel] at hfreeze
  obtain ⟨W, hview, hW, hret, hbW, p, e, ℓ, he, hℓ, hf, hjoin, hrow, henv⟩ :=
    nextSlot_voter_pool hv svc hq hqc hc
  obtain ⟨hcard, hH⟩ := nextSlot_view_majority hv svc hg hs hq hqc hc hjb margin
  refine ⟨_, Finset.filter_subset .., hcard, fun k hk => ?_⟩
  obtain ⟨a, ha, rfl, ⟨i, hei, has⟩, hu⟩ := hH k hk
  have hah : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := fun hf =>
    (Finset.mem_filter.mp hk).2 (r.2.point.faultyAt_mono
      (le_min (by linarith [r.1.ΔAC_pos]) (evtTime_bounds hv hj).2) hf)
  obtain ⟨hroot, hblock, hfull⟩ := hstamps W hbW p e ℓ he hℓ hf hjoin hrow henv a i hei has hah
  refine ⟨a, ha, rfl, (nextSlot_supported_unique hv hj W hview hW ⟨i, hei⟩ hah
    (by rw [has, hcslot, hs]) ?_ hroot hblock hfull).2.1, hline a i hei has hah, hu⟩
  rw [hfreeze, ← has]
  obtain ⟨Q, hQ, hQa, hhonA⟩ := emittedAt_iff.mp hei
  obtain ⟨hSend, hi, hia, hib⟩ := head_cast_sends hv hQ hQa
  exact hret hjb a _ i hSend (hi ▸ hhonA) (has ▸ hg)
    (hib.trans_lt (by linarith [r.1.ΔAC_pos])) (hs.trans (congrArg (· + 1) has).symm)

/-- The slot of an event's time starts at or before it and ends after it. -/
theorem slot_evtTime (hv : (epbsSystem ep V).Valid r) {y : V} {i s : Nat}
    (hs : s = (Family.params (Reads.atCut r y i)).slot (evtTime r i)) :
    4 * r.1.ΔAC * s ≤ evtTime r i ∧ evtTime r i < 4 * r.1.ΔAC * (s + 1 : Nat) := by
  have h (z : Int) : 4 * r.1.ΔAC * z ≤ evtTime r i ↔ z ≤ s := hs ▸
    ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y i)) (evtTime_nonneg hv i) z
  exact ⟨(h s).mpr le_rfl, not_le.mp fun hn => absurd ((h _).mp hn) (by push_cast; omega)⟩

/-- A logged regular tally occurs at the regular tally time of its label slot. -/
theorem logged_regular_time (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e)
    {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) :
    evtTime r i = 4 * r.1.ΔAC * (q.slot + 1 : Nat) + 2 * r.1.ΔAC := by
  rw [((tallyRead_timing hv (lt_length_of_mem_eventLog (List.mem_of_getElem? he))
    ((mem_talliesAt_iff hv).mpr ⟨p, e, he, tallyDelta_eq e ▸ hq⟩)).1 hk).1]
  push_cast
  ring

/-- A regular selection happens in the next slot at `+2Δ`; an optimistic selection
is strictly before its own slot's `+2Δ` boundary. -/
theorem slottedConfirmation_time (hv : (epbsSystem ep V).Valid r)
    {y : V} {i p s : Nat} {x : Node} (hx : SlottedConfirmation r y i p s x) :
    4 * r.1.ΔAC * s ≤ evtTime r i ∧
      (evtTime r i < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ∨
        evtTime r i = 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC) := by
  obtain ⟨e, he, ℓ, -, h | h⟩ := slottedConfirmation_iff.mp hx
  · obtain ⟨q, hq, hk, rfl, _⟩ := h
    have ht := logged_regular_time hv he hq hk
    refine ⟨?_, Or.inr ht⟩
    rw [ht]
    push_cast
    linarith [r.1.ΔAC_pos]
  · obtain ⟨hs, U, _, hselect⟩ := h
    refine ⟨(slot_evtTime hv hs).1, Or.inl ?_⟩
    simp only [Confirmation.optimisticSelect] at hselect
    split at hselect
    · rename_i hgate
      rw [hs]
      exact hgate.2.2
    · contradiction

/-- A confirmation of the slot of its event is before the slot's cutoff: it is optimistic. -/
theorem SlottedConfirmation.before_cutoff (hv : (epbsSystem ep V).Valid r) {y : V} {i p s : Nat}
    {x : Node} (hx : SlottedConfirmation r y i p s x)
    (hs : s = (Family.params (Reads.atCut r y i)).slot (evtTime r i)) :
    evtTime r i < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
  (slottedConfirmation_time hv hx).2.resolve_right fun h => by
    linarith [(slot_evtTime hv hs).2, r.1.ΔAC_pos]

/-- A confirmation of slot `s` before the slot's regular update is selected in the slot. -/
theorem SlottedConfirmation.own_slot (hv : (epbsSystem ep V).Valid r) {y : V} {i p s : Nat}
    {x : Node} (hx : SlottedConfirmation r y i p s x)
    (hs : evtTime r i < 4 * r.1.ΔAC * s + 6 * r.1.ΔAC) :
    s = (Family.params (Reads.atCut r y i)).slot (evtTime r i) := by
  obtain ⟨hlo, h | h⟩ := slottedConfirmation_time hv hx
  · refine (ProtocolBlocks.slot_of_mem (Family.params (Reads.atCut r y i)) s hlo ?_).symm
    change evtTime r i < 4 * r.1.ΔAC * (s + 1 : Nat)
    push_cast
    linarith [r.1.ΔAC_pos]
  · push_cast at h
    linarith

/-- Unlike the tally-based writer witness, this dichotomy keeps the actual successful
selection after the emitted HEAD, or the pre-attempt ancestor of the lock. -/
private theorem tryHead_lock_writer {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hF : ∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x)
    {l : Lock} (hl : l ∈ (AC.tryHead sp A Φ t self).1.locks) :
    (∃ k ∈ A.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
      ∃ em ∈ (AC.tryHead sp A Φ t self).2, ∃ a, em.msg = .head a ∧ l.slot = sp.slot t ∧
        let U := AC.receive sp em.readPoint t em.msg
        Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
          (U.headView Φ (sp.slot t) ⊤) = some l.target := by
  have hw (k : Lock) (hk : k ∈ (AC.walk sp A Φ t false).1.locks) :
      ∃ k₀ ∈ A.locks, k₀.slot = k.slot ∧ Extends Φ k.target k₀.target := by
    rw [AC.walk_locks] at hk
    obtain ⟨live, hlive, hs₁, _, _, heq, hmove⟩ := AC.unlock_locks hk
    obtain ⟨old, hold, _, _, hs₂, _, _, _, hdown⟩ := AC.mem_live hlive
    refine ⟨old, hold, (hs₁.trans hs₂).symm, Relation.ReflTransGen.trans ?_ hdown⟩
    by_cases h : sp.slot t - 1 ≤ live.slot
    · rw [heq h]
    · rcases hmove (Nat.lt_of_not_ge h) with he | ⟨x, he, _, hx, _⟩ <;> rw [he]
      · exact hF _ (AC.live_root hlive)
      · exact hx
  revert hl
  unfold AC.tryHead
  dsimp only
  split
  · exact fun hl => Or.inl ⟨l, hl, rfl, .refl⟩
  generalize AC.walk sp A Φ t false = w at hw ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hw ⊢
  split
  · exact fun hl => Or.inl ⟨l, hl, rfl, .refl⟩
  split
  · exact fun hl => Or.inl (hw l hl)
  intro hl
  rcases AC.optimistic_locks hl with hl | hl | ⟨hls, hsel⟩
  · exact Or.inl (hw l hl)
  · obtain ⟨k, hk, _, _, hks, _, _, _, hkDown⟩ := AC.mem_live hl
    obtain ⟨old, hold, hos, hdown⟩ := hw k hk
    exact Or.inl ⟨old, hold, hos.trans hks.symm, hkDown.trans hdown⟩
  · exact Or.inr ⟨_, List.mem_singleton_self _, _, rfl, hls, hsel⟩

/-- The regular call's sole new tally is the one read by both lock writes. -/
private theorem regular_lock_writer {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (s : Nat) :
    ∃ q, (AC.regular sp A Φ t s).tallies = q :: A.tallies ∧ q.kind = .regular ∧
      ∀ l ∈ (AC.regular sp A Φ t s).locks,
        (∃ k ∈ A.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
          l.slot = q.slot ∧ ∃ x, Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
            Extends Φ l.target x := by
  classical
  unfold AC.regular
  dsimp only
  split
  · exact ⟨_, rfl, rfl, fun l h => Or.inl ⟨l, h, rfl, .refl⟩⟩
  · rename_i x hx
    refine ⟨⟨.regular, Φ, t, s, {A.headView Φ s ⊤ with
      support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support}, none, none, none⟩,
      ?_, rfl, ?_⟩
    · simp only [AC.record]; split_ifs <;> rfl
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl <;>
          simp only [Option.mem_toList, Option.map_eq_some_iff] at hl <;>
          obtain ⟨z, hz, rfl⟩ := hl <;>
          exact Or.inr ⟨rfl, x, hx, (Confirmation.deepest_spec hz).1.1.2.2.1⟩
      · obtain ⟨k, hk, _, _, hks, _, _, _, h⟩ := AC.mem_live hl
        exact Or.inl ⟨k, hk, hks.symm, h⟩

private theorem tick_lock_writer {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hF : ∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x) :
    let R := AC.tick sp A Φ t self
    ∀ l ∈ R.1.locks, (∃ k ∈ A.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
      (∃ em ∈ R.2, ∃ a, em.msg = .head a ∧ l.slot = sp.slot t ∧
        let U := AC.receive sp em.readPoint t em.msg
        Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
          (U.headView Φ (sp.slot t) ⊤) = some l.target) ∨
      ∃ q ∈ R.1.tallies.take (R.1.tallies.length - A.tallies.length), q.kind = .regular ∧
        l.slot = q.slot ∧ ∃ x, Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
          Extends Φ l.target x := by
  classical
  -- the regular step's tally stays among the new ones after the PTC ballot's
  have wrote {U R : State sp.n} (qs : List (Tally sp.n)) (hR : R.tallies = qs ++ U.tallies)
      (hU : U = A ∨ U = AC.regular sp A Φ t (sp.slot t - 1)) (l) (hl : l ∈ U.locks) :
      (∃ k ∈ A.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
      ∃ q ∈ R.tallies.take (R.tallies.length - A.tallies.length), q.kind = .regular ∧
        l.slot = q.slot ∧ ∃ x, Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
          Extends Φ l.target x := by
    rcases hU with rfl | rfl
    · exact Or.inl ⟨l, hl, rfl, .refl⟩
    obtain ⟨q, hq, hk, hw⟩ := regular_lock_writer A Φ t (sp.slot t - 1)
    refine (hw l hl).imp_right fun ⟨hs, h⟩ => ⟨q, ?_, hk, hs, h⟩
    rw [hR, hq, ← List.singleton_append, ← List.append_assoc, List.length_append,
      Nat.add_sub_cancel, List.take_left]
    simp
  unfold AC.tick
  dsimp only
  split
  · exact fun l hl => Or.inl ⟨l, hl, rfl, .refl⟩
  split
  · exact fun l hl => (tryHead_lock_writer A Φ t self hF hl).imp_right Or.inl
  split
  · have hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = A ∨
        (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) =
          AC.regular sp A Φ t (sp.slot t - 1) := ite_eq_or_eq ..
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · exact fun l hl => (wrote [_] rfl hU l hl).imp_right Or.inr
    · exact fun l hl => (wrote [] rfl hU l hl).imp_right Or.inr
  · exact fun l hl => Or.inl ⟨l, hl, rfl, .refl⟩

/-- **The writer of a lock held at a call**, keeping the lock's slot: a moved lock keeps it, and a
written lock's slot is its confirmation's. -/
private theorem lock_writer_at_call_slotted (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {l : Lock} (hl : l ∈ e.acPost.locks) :
    let Φ := eraseFrame ℓ.frame
    (∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x) →
    (∃ k ∈ e.acPre.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
      ∃ x, SlottedConfirmation r y j p l.slot x ∧ Extends Φ l.target x := by
  classical
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hℓ
  dsimp only
  intro hF
  let sp := Family.params (Reads.atCut r y j)
  let t := evtTime r j
  let Φ := eraseFrame ℓ.frame
  let A := eraseState e.acPre
  have opt {U : State sp.n} {x : Node} {m : Nat} (hm : m = sp.slot t)
      (hu : OptimisticInput e ℓ t U)
      (hs : Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) : SlottedConfirmation r y j p m x :=
    slottedConfirmation_iff.mpr ⟨e, he, ℓ, hℓ, Or.inr ⟨hm, U, hu, hs⟩⟩
  have inner {R : State sp.n × List (AC.Em sp)} (h : R = (e.acPost, ℓ.emits))
      (hw : ∃ em ∈ R.2, ∃ a, em.msg = .head a ∧ l.slot = sp.slot t ∧
        let U := AC.receive sp em.readPoint t em.msg
        Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
          (U.headView Φ (sp.slot t) ⊤) = some l.target) :
      SlottedConfirmation r y j p l.slot l.target := by
    rw [h] at hw
    obtain ⟨em, hem, a, ha, hls, hs⟩ := hw
    exact opt hls (Or.inl ⟨em, hem, a, ha, rfl⟩) hs
  have inbound (U : State sp.n) (hu : OptimisticInput e ℓ t U) (huL : U.locks = A.locks)
      (h : AC.tryHead sp (AC.optimistic sp U Φ t) Φ t self = (e.acPost, ℓ.emits)) :
      (∃ k ∈ e.acPre.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
        ∃ x, SlottedConfirmation r y j p l.slot x ∧ Extends Φ l.target x := by
    rw [← congrArg (fun z => z.1.locks) h] at hl
    rcases tryHead_lock_writer _ Φ t self hF hl with ⟨k, hk, hks, hdown⟩ | hw
    · rcases AC.optimistic_locks hk with hk | hk | ⟨hkt, hs⟩
      · exact Or.inl ⟨k, huL ▸ hk, hks, hdown⟩
      · obtain ⟨old, ho, _, _, hos, _, _, _, hko⟩ := AC.mem_live hk
        exact Or.inl ⟨old, huL ▸ ho, hos.symm.trans hks, hdown.trans hko⟩
      · exact Or.inr ⟨k.target, opt (hks.symm.trans hkt) hu hs, hdown⟩
    · exact Or.inr ⟨l.target, inner h hw, .refl⟩
  cases hc : ℓ.call with
  | message m =>
    rw [hc] at hr
    exact inbound (AC.receive sp A t m) (Or.inr (Or.inl ⟨m, hc, rfl⟩))
      (by cases m <;> simp only [AC.receive] <;> (try split) <;> rfl) hr
  | block B =>
    rw [hc] at hr
    apply inbound _ (Or.inr (Or.inr ⟨B, hc, rfl⟩)) _ hr
    split <;> rfl
  | tick =>
    rw [hc] at hr
    have h : AC.tick sp A Φ t self = (e.acPost, ℓ.emits) := hr
    rw [← congrArg (fun z => z.1.locks) h] at hl
    rcases tick_lock_writer A Φ t self hF l hl with hw | hw | ⟨q, hq, hk, hlq, x, hx, hdown⟩
    · exact Or.inl hw
    · exact Or.inr ⟨l.target, inner h hw, .refl⟩
    · rw [h] at hq
      exact Or.inr ⟨x, SlottedConfirmation.of_regular he hℓ hq hk hlq.symm hx, hdown⟩
  | restart | toFG =>
    rw [hc] at hr
    have h : e.acPost.locks = e.acPre.locks := (congrArg (fun z => z.1.locks) hr).symm
    exact Or.inl ⟨l, h ▸ hl, rfl, .refl⟩
  | proposal =>
    rw [hc] at hr
    have h : e.acPost.locks = e.acPre.locks :=
      (congrArg (fun z => z.1.locks) hr).symm.trans (AC.proposal_locks (Φ := Φ) (t := t))
    exact Or.inl ⟨l, h ▸ hl, rfl, .refl⟩

private theorem supporter_admitted_early (hv : (epbsSystem ep V).Valid r)
    {x : V} {i : Nat} {q₁ : Tally (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hq₁ : q₁ ∈ Reads.talliesAt r x i)
    (hi : i < r.2.events.length) (hk₁ : q₁.kind = .regular ∨ q₁.kind = .optimistic)
    {a : HeadVote (Fintype.card V)} (ha : a ∈ q₁.heads.support) :
    a.slot = q₁.slot ∧ ∃ k, SendOrAdmitAt r x k (.head a) ∧
      r.2.point.HonestAt x (evtTime r k) ∧
      evtTime r k < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := by
  have before {u} (hau : (a, u) ∈ (Reads.atCut r x (i + 1)).node.ac.heads) :
      ∃ k, SendOrAdmitAt r x k (.head a) ∧ evtTime r k = u ∧ evtTime r k ≤ evtTime r i := by
    obtain ⟨k, hki, hak, hku⟩ := pool_head_admitted hv hau
    exact ⟨k, hak, hku, evtTime_mono hv (Nat.lt_succ_iff.mp hki) hi⟩
  rcases hk₁ with hr | ho
  · obtain ⟨_, _, _, _, _, hreg, _, hpool, _⟩ := Family.regular_event hv x hq₁ hr
    obtain ⟨u, hu, hau, has⟩ := (AC.regTally_iff.mp hreg).2.2.2.1 a ha
    obtain ⟨k, hak, hku, hki⟩ := before (hpool _ hau)
    exact ⟨has, k, hak, honestAt_of_le hki hx, by rw [hku, has]; exact hu⟩
  · obtain ⟨u, hau, has⟩ := (AC.optTally_iff.mp (Family.optimistic_event hv x hq₁ ho)).2.2 a ha
    obtain ⟨k, hak, _, hki⟩ := before hau
    exact ⟨has, k, hak, honestAt_of_le hki hx,
      hki.trans_lt (has ▸ ((tallyRead_timing hv hi hq₁).2 ho).2)⟩

/-- A read's positive name either has an exact frozen receipt in the actual voter
pool or is backed by a conflicting pair in its view. -/
theorem supporter_receipt_at_nextSlot (hv : (epbsSystem ep V).Valid r)
    {g stop : Time} (svc : ACService r g stop) {x : V} {i j : Nat}
    {Q q : Tally (Fintype.card V)} (hg : g ≤ 4 * r.1.ΔAC * Q.slot) {c a : HeadVote (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r x i) (hi : i < r.2.events.length)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hk : Q.kind = .regular ∨ Q.kind = .optimistic)
    (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j) (hqc : q.emittedHead = some c)
    (hc : r.2.point.HonestAt (r.2.key c.signer) q.time) (hs : c.slot = Q.slot + 1)
    (hjb : evtTime r j ≤ stop) (ha : a ∈ Q.heads.support) :
    let y := r.2.key c.signer
    let sp := Family.params (Reads.atCut r y j)
    ∃ W, q.heads = AC.views sp W q.frame q.time false ∧ a.slot = sp.slot q.time - 1 ∧
      ((a ∈ q.heads.held ∧ (∃ t < Goldilocks.AC.freeze sp (sp.slot q.time), (a, t) ∈ W.heads) ∧
        (Reads.atCut r y j).node.ac.blocks ⊆ W.blocks ∧
        ∃ (p : Nat) (e : LogEntry sp) (ℓ : Goldilocks.ACLabel (epbsAC sp)),
          (eventLog r y j)[p]? = some e ∧ e.cut = .ac ℓ ∧ q.frame = eraseFrame ℓ.frame ∧
          AC.joined sp e.acPre (evtTime r j) ∧ q ∈ tallyDelta e ∧ e.acPre.envelopes ⊆ W.envelopes) ∨
        ∃ b ∈ q.heads.held, ∃ d ∈ q.heads.held, b ≠ d ∧
          b.signer = a.signer ∧ d.signer = a.signer ∧ b.slot = a.slot ∧ d.slot = a.slot) := by
  obtain ⟨has, k, hkSend, hkHon, hkEarly⟩ := supporter_admitted_early hv hx hQ hi hk ha
  obtain ⟨W, hview, _, hret, hblocks, hentry⟩ := nextSlot_voter_pool hv svc hq hqc hc
  have hl : c.slot = a.slot + 1 := by omega
  obtain ⟨hqslot, hfreeze, _⟩ := cast_times hv hq hqc (by omega)
  let sp := Family.params (Reads.atCut r (r.2.key c.signer) j)
  change sp.slot q.time = c.slot at hqslot
  have hprev : sp.slot q.time - 1 = a.slot := by rw [hqslot, hl, Nat.add_sub_cancel]
  rw [hl, Nat.add_sub_cancel] at hfreeze
  have held {b : HeadVote (Fintype.card V)} (hb : b.slot = a.slot)
      (hm : b ∈ (W.heads.filter fun z => decide
        (z.2 < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)).map Prod.fst) : b ∈ q.heads.held := by
    obtain ⟨⟨v, t⟩, hpool, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hpool, ht⟩ := List.mem_filter.mp hpool
    rw [hview]
    exact views_held_of_frozen (hqslot.trans_ne (by omega)) (hb.trans hprev.symm)
      ⟨t, hfreeze.symm ▸ of_decide_eq_true ht, hpool⟩
  have hcounts := hret hjb a x k hkSend hkHon (has ▸ hg) hkEarly hl
  refine ⟨W, hview, hprev.symm, ?_⟩
  rcases hcounts with h | ⟨b, hb, d, hd, hbd, hbs, hds, hbk, hdk⟩
  · refine Or.inl ⟨held rfl h, ?_, hblocks, hentry⟩
    obtain ⟨⟨v, t⟩, hpool, rfl⟩ := List.mem_map.mp h
    obtain ⟨hpool, ht⟩ := List.mem_filter.mp hpool
    exact ⟨t, hfreeze.symm ▸ of_decide_eq_true ht, hpool⟩
  · exact Or.inr ⟨b, held hbs hb, d, held hds hd, hbd, hbk, hdk, hbs, hds⟩

/-- A regular or optimistic positive ballot is represented in the actual next-slot
voter view, even when the confirmation itself occurs after that view was read. -/
theorem supporter_relay_to_nextSlot (hv : (epbsSystem ep V).Valid r)
    {g stop : Time} (svc : ACService r g stop) {x : V} {i j : Nat}
    {Q q : Tally (Fintype.card V)} (hg : g ≤ 4 * r.1.ΔAC * Q.slot) {c a : HeadVote (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r x i) (hi : i < r.2.events.length)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hk : Q.kind = .regular ∨ Q.kind = .optimistic)
    (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j) (hqc : q.emittedHead = some c)
    (hc : r.2.point.HonestAt (r.2.key c.signer) q.time) (hs : c.slot = Q.slot + 1)
    (hjb : evtTime r j ≤ stop) (ha : a ∈ Q.heads.support) : HoldsOrEquivocates q.heads a := by
  obtain ⟨_, _, _, ⟨h, _⟩ | ⟨b, hb, d, hd, hbd, hbk, hdk, hbs, hds⟩⟩ :=
    supporter_receipt_at_nextSlot hv svc hg hQ hi hx hk hq hqc hc hs hjb ha
  · exact holdsOrEquivocates_iff.mpr (Or.inl h)
  apply holdsOrEquivocates_iff.mpr
  by_cases h : a ∈ q.heads.held
  · exact Or.inl h
  exact Or.inr ⟨b, hb, d, hd, hbd, fun e => h (e ▸ hb), fun e => h (e ▸ hd), hbk, hdk, hbs, hds⟩

/-- Every name held by the successor cast is represented in the regular view of
its predecessor slot, including names backed by two distinct pool entries. -/
theorem nextSlot_held_relay_to_regular (hv : (epbsSystem ep V).Valid r)
    {g stop : Time} (svc : ACService r g stop) {x : V} {i j : Nat}
    {Q q : Tally (Fintype.card V)} (hg : g ≤ 4 * r.1.ΔAC * Q.slot) {c a : HeadVote (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r x i) (hx : r.2.point.HonestAt x (evtTime r i))
    (hk : Q.kind = .regular) (hq : q ∈ Reads.talliesAt r (r.2.key c.signer) j)
    (hqc : q.emittedHead = some c) (hc : r.2.point.HonestAt (r.2.key c.signer) q.time)
    (hs : c.slot = Q.slot + 1) (hib : evtTime r i ≤ stop)
    (ha : a ∈ q.heads.held) : HoldsOrEquivocates Q.heads a := by
  obtain ⟨W, hview, hW, _⟩ := nextSlot_voter_pool hv svc hq hqc hc
  rw [hview] at ha
  obtain ⟨has, ha⟩ := AC.views_held_counts ha
  obtain ⟨hslots, _, _⟩ := cast_times hv hq hqc (by omega)
  rw [hslots, hs, Nat.add_sub_cancel] at has
  obtain ⟨hSend, hjTime, _, hjBound⟩ := head_cast_sends hv hq hqc
  rw [hs] at hjBound
  push_cast at hjBound
  have relay {b : HeadVote (Fintype.card V)} (hbs : b.slot = a.slot)
      (hb : b ∈ W.heads.map Prod.fst) : HoldsOrEquivocates Q.heads b := by
    obtain ⟨⟨B, t⟩, hpool, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, hkPool, ha, _⟩ := pool_head_admitted hv (hW hpool)
    have ht := evtTime_mono hv (Nat.lt_succ_iff.mp hkPool) hSend.2.1
    exact regular_holds_early hv svc (honestAt_of_le (hjTime ▸ ht) hc) ha hx hQ hk (hbs.trans has)
      hg hib (by linarith)
  rcases ha with ha | ⟨b, hb, d, hd, hbd, hbs, hds, hbk, hdk⟩
  · exact relay rfl ha
  apply holdsOrEquivocates_iff.mpr
  by_cases h : a ∈ Q.heads.held
  · exact Or.inl h
  right
  rcases holdsOrEquivocates_iff.mp (relay hbs hb) with hb' |
    ⟨u, hu, v, hv', huv, _, _, huk, hvk, hus, hvs⟩
  · rcases holdsOrEquivocates_iff.mp (relay hds hd) with hd' |
      ⟨u, hu, v, hv', huv, _, _, huk, hvk, hus, hvs⟩
    · exact ⟨b, hb', d, hd', hbd, fun e => h (e ▸ hb'), fun e => h (e ▸ hd'), hbk, hdk, hbs, hds⟩
    · exact ⟨u, hu, v, hv', huv, fun e => h (e ▸ hu), fun e => h (e ▸ hv'),
        huk.trans hdk, hvk.trans hdk, hus.trans hds, hvs.trans hds⟩
  · exact ⟨u, hu, v, hv', huv, fun e => h (e ▸ hu), fun e => h (e ▸ hv'),
      huk.trans hbk, hvk.trans hbk, hus.trans hbs, hvs.trans hbs⟩

/-- Each supporter of an honest read reaches a regular read of its slot. Neither needs to have
written a lock. -/
private theorem SlotRead.relayed_at_call (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (svc : ACService r g b) {v w : V} {i j s : Nat} {q Q : Tally (Fintype.card V)} {x z : Node}
    (hg : g ≤ 4 * r.1.ΔAC * s) (h : SlotRead r v i q s x) (h' : SlotRead r w j Q s z)
    (hb : evtTime r j ≤ b) (hk : Q.kind = .regular) :
    ∀ a ∈ q.heads.support, HoldsOrEquivocates Q.heads a := by
  intro a ha
  obtain ⟨has, k, hak, hh, hEarly⟩ := supporter_admitted_early hv h.honest h.tally h.lt h.kind ha
  have hs := has.trans (h.slot.trans h'.slot.symm)
  exact regular_holds_early hv svc hh hak h'.honest h'.tally hk hs (h'.slot.symm ▸ hg) hb
    (by rw [hs] at hEarly; linarith [r.1.ΔAC_pos])

/-- Recover the emitting call, not just the event, from a recorded HEAD tally. -/
theorem honestHeadAt_of_recorded (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) : ∃ p, HonestHeadAt r y j p a := by
  obtain ⟨⟨-, hj, -⟩, htime, -⟩ := head_cast_sends hv hq ha
  obtain ⟨p, e, he, hdelta⟩ := (mem_talliesAt_iff hv).mp hq
  obtain ⟨ℓ, hcut⟩ := tallyDelta_ac he hdelta
  obtain ⟨self, hr, hnr, hmem⟩ := tallyDelta_step hv (List.mem_of_getElem? he) hcut hdelta
  obtain ⟨_, qs, hqs, hcast⟩ := AC.tallies_step e.acPre ℓ.frame (evtTime r j) self ℓ.call hnr
  rw [hr] at hqs hcast
  exact ⟨p, honestHeadAt_iff.mpr
    ⟨hj, htime ▸ hy, e, he, ℓ, hcut, (hcast q (hmem qs hqs) a ha).1⟩⟩

/-- An honest HEAD of an older slot precedes an honest HEAD of a later slot. -/
theorem emitted_lt_of_slot_lt (hv : (epbsSystem ep V).Valid r) {a b : HeadVote (Fintype.card V)}
    {n j : Nat} (hb : EmittedAt r b n) (ha : EmittedAt r a j) (hs : b.slot < a.slot) : n < j := by
  by_contra! hnj
  have hgap := slotStart_le (E := r.1) (Nat.succ_le_of_lt hs)
  push_cast at hgap
  have hlo : _ ≤ evtTime r j := (emittedAt_time hv ha).1
  have hhi : evtTime r n ≤ _ := (emittedAt_time hv hb).2
  linarith [r.1.ΔAC_pos, evtTime_mono hv hnj (emittedAt_lt_length hv hb)]

/-- The exact optimistic view is available for run-level counting. The quorum comes
from successful selection, not from recording that the call attempted optimism. -/
theorem optimistic_quorum_at_call (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} {x : Node} (hu : OptimisticInput e ℓ (evtTime r j) U)
    (hs : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ q ∈ Reads.talliesAt r y j, q ∈ tallyDelta e ∧ q.kind = .optimistic ∧
      q.frame = eraseFrame ℓ.frame ∧ q.time = evtTime r j ∧ q.slot = sp.slot (evtTime r j) ∧
      q.heads = U.headView q.frame q.slot ⊤ ∧
      Confirmation.Candidate q.frame q.slot x ∧
      3 * sp.committeeSize ≤ 4 * (Confirmation.actual q.frame {q.heads with held := q.heads.support}
        x).card := by
  classical
  let sp := Family.params (Reads.atCut r y j)
  let t := evtTime r j
  let Φ := eraseFrame ℓ.frame
  let q : Tally sp.n :=
    ⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩
  have hq : q ∈ tallyDelta e := by
    rw [tallyDelta_eq]
    exact selection_tally_at_call hv he hℓ hu hs
  refine ⟨q, (mem_talliesAt_iff hv).mpr ⟨p, e, he, hq⟩, hq, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t) q.heads =
    some x at hs
  simp only [Confirmation.optimisticSelect] at hs
  split at hs
  · have h := (Confirmation.deepest_spec hs).1
    exact ⟨h.1, h.2.2⟩
  · contradiction

open Classical in
/-- Every retained ready seat contributes to the actual regular view, even if the
receiver already holds an equivocation by that seat. -/
private theorem regular_margin_of_ready_casts (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (svc : ACService r g b) {c : Time} (hc : 5 * r.1.ΔAC ≤ c + 1)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .regular) (hg : g ≤ 4 * r.1.ΔAC * q.slot)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hb : evtTime r j ≤ b)
    (budget : let t := 4 * r.1.ΔAC * q.slot + r.1.ΔAC
      let K := (r.2.sel (.c1 q.slot)).map r.2.key.toEmbedding
      (r.2.point.faultyAt (evtTime r j) ∩ K).card <
        ((r.2.point.retain (evtTime r j)).readyAt c t ∩ K).card) :
    let F := Finset.univ.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) (evtTime r j)
    (r.2.sel (.c1 q.slot) ∩ F).card < (q.heads.participants \ F).card := by
  intro F
  have hΔ := r.1.ΔAC_pos
  have hj := (Family.regular_event hv y hq hk).1
  have hjtime := ((tallyRead_timing hv hj hq).1 hk).1
  have hh := (evtTime_bounds hv hj).2
  have hF : (r.2.sel (.c1 q.slot) ∩ F).map r.2.key.toEmbedding = r.2.point.faultyAt (evtTime r j) ∩
      (r.2.sel (.c1 q.slot)).map r.2.key.toEmbedding := by
    ext v
    simp [F, EnvPoint.HonestAt, and_comm]
  dsimp only at budget
  rw [← hF, Finset.card_map] at budget
  refine budget.trans_le (Finset.card_le_card (s := _)
    (t := (q.heads.participants \ F).map r.2.key.toEmbedding) ?_ |>.trans_eq (Finset.card_map _))
  intro v hvJ
  obtain ⟨k, hkC, rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hvJ).2
  have hr : (r.2.point.retain (evtTime r j)).Ready c (r.2.key k)
      (4 * r.1.ΔAC * q.slot + r.1.ΔAC) := by
    simpa [EnvPoint.readyAt] using (Finset.mem_inter.mp hvJ).1
  obtain ⟨a, i, hem, has, hslot⟩ := ready_seat_casts r hv hkC hc
    ⟨honestAt_of_le (by linarith) hr.1, hr.2⟩ (by linarith)
  obtain ⟨Q, hQ, haQ, hw⟩ := emittedAt_iff.mp hem
  obtain ⟨ha, hit, _, hi⟩ := head_cast_sends hv hQ haQ
  have hpart : k ∈ q.heads.participants := by
    rcases holdsOrEquivocates_iff.mp (regular_holds_early hv svc (hit.symm ▸ hw) ha hy hq hk hslot
      hg hb (by rw [hslot] at hi; linarith)) with ha | ⟨a', ha', _, _, _, _, _, hsign, _⟩
    · exact Finset.mem_image.mpr ⟨a, ha, has⟩
    · exact Finset.mem_image.mpr ⟨a', ha', hsign.trans has⟩
  have hon : r.2.point.HonestAt (r.2.key k) (evtTime r j) := hr.1
  exact Finset.mem_map.mpr ⟨k, Finset.mem_sdiff.mpr ⟨hpart, by simpa [F] using hon⟩, rfl⟩

/-- Resolve a regular tally's support using the ready majority at the HEAD duty,
with faults charged at the regular tally. -/
theorem regular_selection_supporter_emitted (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (svc : ACService r g b) {σ : Nat} (hg : g ≤ 4 * r.1.ΔAC * σ)
    {c : Time} (hc : 5 * r.1.ΔAC ≤ c + 1)
    (budget : ∀ s : Nat, σ ≤ s → let t := 4 * r.1.ΔAC * s + r.1.ΔAC
      let d := 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
      let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
      d ≤ r.2.horizon → (r.2.sel (.c1 s)).Nonempty → (r.2.point.faultyAt d ∩ K).card <
        ((r.2.point.retain d).readyAt c t ∩ K).card)
    {y : V} {j p : Nat} {x : Node}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)} (hσ : σ ≤ q.slot) (hq : q ∈ tallyDelta e)
    (hk : q.kind = .regular)
    (hx : Confirmation.getConfirmation q.frame q.slot q.heads = some x)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hb : evtTime r j ≤ b) :
    ∃ w i k a, HonestHeadAt r w i k a ∧ EmittedAt r a i ∧ i < j ∧
      a.slot = q.slot ∧ RunExtends r x a.target := by
  have hqr := (mem_talliesAt_iff hv).mpr ⟨p, e, he, hq⟩
  have h : SlotRead r y j q q.slot x :=
    ⟨(Family.regular_event hv y hqr hk).1, hy, hqr, rfl, Compat.confirms_iff.mpr (.inl ⟨hk, hx⟩)⟩
  have ht := ((tallyRead_timing hv h.lt hqr).1 hk).1
  obtain ⟨a, i, hij, hem, has, hax⟩ := h.supporter hv (fun h => nomatch hk.symm.trans h) fun _ =>
    regular_margin_of_ready_casts hv svc hc hqr hk (hg.trans (slotStart_le hσ)) hy hb
      (ht.symm ▸ budget q.slot hσ (ht ▸ (evtTime_bounds hv h.lt).2) (headSeats_nonempty hv y _))
  obtain ⟨Q, hQ, ha, hw⟩ := emittedAt_iff.mp hem
  obtain ⟨k, hp⟩ := honestHeadAt_of_recorded hv hQ ha hw
  refine ⟨_, i, k, a, hp, hem, lt_of_le_of_ne hij ?_, has, hax⟩
  rintro rfl
  have h1 : evtTime r i ≤ _ := (emittedAt_time hv hem).2
  rw [ht, has] at h1
  linarith [r.1.ΔAC_pos]

private theorem sleepy_regular_supporter (sleepy : SleepyFrom r st) {b : Time}
    (svc : ACService r st.gst b) {y : V} {j p : Nat} {x : Node}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)} (hσ : st.slot ≤ q.slot) (hq : q ∈ tallyDelta e)
    (hk : q.kind = .regular)
    (hx : Confirmation.getConfirmation q.frame q.slot q.heads = some x)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hb : evtTime r j ≤ b) :
    ∃ w i k a, HonestHeadAt r w i k a ∧ EmittedAt r a i ∧ i < j ∧
      a.slot = q.slot ∧ RunExtends r x a.target := by
  refine regular_selection_supporter_emitted sleepy.clean.1 svc sleepy.start.gst
    (c := (epbsSystem ep V).cDur (epbsContract ep) r)
    (by linarith [r.1.ΔAC_pos, twelve_le_cDur (r := r)]) ?_ he hℓ hσ hq hk hx hy hb
  intro s hs t d K hh hne
  dsimp only [d] at hh
  have hvote : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon := by
    linarith [r.1.ΔAC_pos]
  simpa only [min_eq_left hh] using
    (sleepy_committee_budget sleepy (r.2.key hne.choose) hs hvote).1

/-- Same-slot selections agree at their actual calls under bounded service and the
optimistic committee budget. The run need not be Sleepy. -/
theorem origins_same_slot (clean : CleanRun r) {g b : Time}
    (svc : ACService r g b) {σ : Nat} (budget : OptimisticCommitteeBudget r σ)
    {s : Nat} (hσ : σ ≤ s) (hg : g ≤ 4 * r.1.ΔAC * s) {x z : Node}
    (hx : OriginBy r b s x) (hz : OriginBy r b s z) :
    CompatibleNodes r x z := by
  obtain ⟨v, i, p, _, ti, hv, hx⟩ := hx
  obtain ⟨w, j, k, _, tj, hw, hz⟩ := hz
  obtain ⟨hi, q, hq, hqs, hx⟩ := hx.read clean.1
  obtain ⟨hj, Q, hQ, hQs, hz⟩ := hz.read clean.1
  have h : SlotRead r v i q s x := ⟨hi, hv, hq, hqs, hx⟩
  have h' : SlotRead r w j Q s z := ⟨hj, hw, hQ, hQs, hz⟩
  refine nodesComparable_iff.mp (h.comparable clean.1 clean.2 h' (h.relayed_at_call clean.1 svc hg
    h' tj) (h'.relayed_at_call clean.1 svc hg h ti) fun k k' => ?_)
  obtain ⟨h1, h2⟩ := (tallyRead_timing clean.1 hi hq).2 k
  obtain ⟨-, h2'⟩ := (tallyRead_timing clean.1 hj hQ).2 k'
  rw [hqs] at h1 h2
  rw [hQs] at h2'
  exact ⟨_, le_max_left _ _, le_max_right _ _, budget s _ hσ (h1.trans (le_max_left _ _))
    (max_le (evtTime_bounds clean.1 hi).2 (evtTime_bounds clean.1 hj).2) (max_le h2.le h2'.le)
    (headSeats_nonempty clean.1 v s)⟩

open Classical in
/-- The exact optimistic selection has an honest supporting HEAD from its own
slot. Its emitting event is no later than the selection event. -/
theorem optimistic_selection_supporter_emitted (hv : (epbsSystem ep V).Valid r)
    {σ : Nat} (budget : OptimisticCommitteeBudget r σ)
    {y : V} {j p s : Nat} (hσ : σ ≤ s) {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} (hu : OptimisticInput e ℓ (evtTime r j) U)
    (hs : s = (Family.params (Reads.atCut r y j)).slot (evtTime r j))
    (hx : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    ∃ w i k a, HonestHeadAt r w i k a ∧ EmittedAt r a i ∧ i ≤ j ∧
      a.slot = s ∧ RunExtends r x a.target := by
  have hsc : SlottedConfirmation r y j p s x :=
    slottedConfirmation_iff.mpr ⟨e, he, ℓ, hℓ, .inr ⟨hs, U, hu, hx⟩⟩
  have hq := (mem_talliesAt_iff hv).mpr
    ⟨p, e, he, by rw [tallyDelta_eq]; exact selection_tally_at_call hv he hℓ hu hx⟩
  have h : SlotRead r y j _ s x :=
    ⟨hsc.event_lt_length, hy, hq, hs.symm, Compat.confirms_iff.mpr (.inr ⟨rfl, _, _, hx⟩)⟩
  obtain ⟨h1, h2⟩ := (tallyRead_timing hv h.lt hq).2 rfl
  obtain ⟨a, i, hij, hem, has, hax⟩ := h.supporter hv (fun _ => budget s _ hσ (h.slot ▸ h1)
    (evtTime_bounds hv h.lt).2 (h.slot ▸ h2.le) (headSeats_nonempty hv y s)) nofun
  obtain ⟨Q, hQ, ha, hw⟩ := emittedAt_iff.mp hem
  obtain ⟨k, hk⟩ := honestHeadAt_of_recorded hv hQ ha hw
  exact ⟨_, i, k, a, hk, hem, hij, has, hax⟩

open Classical in
/-- An optimistic supporter predates the cast's event if the writer predates it,
or if the writer's view does not yet include the cast's own ballot. The writer
and caster can differ, and the fault budget is charged at the writer's time. -/
theorem optimistic_supporter_before_cast (hv : (epbsSystem ep V).Valid r)
    {σ : Nat} (budget : OptimisticCommitteeBudget r σ)
    {y : V} {i j : Nat} {q : Tally (Fintype.card V)} (hσ : σ ≤ q.slot)
    (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .optimistic)
    (hy : r.2.point.HonestAt y (evtTime r i)) {x : Node}
    (hx : Compat.Confirms (Family.params (Reads.atCut r y i)) q x)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hij : i ≤ j)
    (hOwn : i = j → a ∉ q.heads.support) :
    ∃ b k, k < j ∧ EmittedAt r b k ∧ b.slot = q.slot ∧ RunExtends r x b.target := by
  have hi := hij.trans_lt (emittedAt_lt_length hv ha)
  obtain ⟨h1, h2⟩ := (tallyRead_timing hv hi hq).2 hk
  obtain ⟨hS, hm⟩ := optimistic_quorum (r := r) hk hx
  obtain ⟨b, k, hki, hb, hbs, hbx, hsup, _⟩ := optimistic_supporter_emitted hv hi hy hq hk le_rfl
    (budget q.slot _ hσ h1 (evtTime_bounds hv hi).2 h2.le (headSeats_nonempty hv y _)) hS hm
  refine ⟨b, k, ?_, hb, hbs, hbx⟩
  by_contra! hkj
  -- otherwise both are emitted at the cast's event, so the supporter is the cast's own ballot
  obtain rfl : k = j := by omega
  obtain rfl : i = k := by omega
  obtain ⟨Q, hQ, hQa, _⟩ := emittedAt_iff.mp ha
  obtain ⟨R, hR, hRb, _⟩ := emittedAt_iff.mp hb
  obtain ⟨ev, hev, _⟩ := cast_event r hv hQ hQa
  have hslot : b.slot = a.slot := le_antisymm
    (not_lt.mp fun h => (emitted_lt_of_slot_lt hv ha hb h).false)
    (not_lt.mp fun h => (emitted_lt_of_slot_lt hv hb ha h).false)
  exact hOwn rfl (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a i i hb ha
    (r.2.key.injective ((castNode hR hev).symm.trans (castNode hQ hev))) hslot ▸ hsup)

/-- Every optimistic tally strictly before the emitting tally omits that cast's
ballot. The unique emission index identifies the same pre-cast replay for any lookup, and the
voting guard of the cut keeps every earlier emission of the caster. -/
theorem own_head_absent_of_tally_lt (hv : (epbsSystem ep V).Valid r)
    {y : V} {j i i' : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    {Q q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hQ : (Reads.talliesAt r y j)[i]? = some Q) (hQa : Q.emittedHead = some a)
    (hq : (Reads.talliesAt r y j)[i']? = some q) (hlt : i' < i)
    (hk : q.kind = .optimistic) : a ∉ q.heads.support := by
  have hQm := List.mem_of_getElem? hQ
  obtain ⟨A, n, -, -, -, -, huniq, hpool, hL, hguard, hsource⟩ :=
    walkInput_of_head_cast_emit_order r hv hQm hQa
  obtain rfl := huniq i Q hQ (by simp [hQa])
  obtain rfl := emitted_signer_key hv hQm hQa
  obtain ⟨_, _, hslot, _, _⟩ := walkInput_of_head_cast r hv hQm hQa
  obtain ⟨⟨-, hj, -⟩, htime, -⟩ := head_cast_sends hv hQm hQa
  intro ha
  obtain ⟨u, hu⟩ := hpool i' q hq hlt hk a ha
  have hguard' : A.voted < (a.slot : Int) := by rwa [hslot]
  have hsrc := hsource (a, u) hu
  rw [← htime] at hsrc
  obtain ⟨k, hkj, hak⟩ :=
    pre_cast_supporter_emitted_earlier hv hj hy hguard' (hsrc.imp (fun hu => ⟨u, hu⟩) id)
  obtain ⟨p, hp, hpa, _⟩ := emittedAt_iff.mp hak
  have kept (m : Nat) (hm : k + 1 ≤ m) :
      p ∈ (Reads.atCut r (r.2.key a.signer) m).node.ac.tallies := by
    induction m, hm using Nat.le_induction with
    | base => exact List.mem_of_mem_take (List.mem_reverse.mp hp)
    | succ m _ ih =>
      obtain ⟨qs, h, _⟩ := Compat.wMoved_iff.mp (wMoved_atCut_succ (r := r) _ (j := m))
      exact h ▸ List.mem_append_right qs ih
  have hprior := (Compat.emitOnce_iff.mp (emitOnce_atCut hv _ j hj.le)).2.1 p
    (kept j hkj) a hpa
  exact not_le_of_gt hguard' (hprior.trans hL)

/-- A selection's honest supporting cast is in the event prefix of the selection. -/
theorem SlottedConfirmation.sleepy_supporter_index (sleepy : SleepyFrom r st) {b : Time}
    (service : ACService r st.gst b) {y : V} {j p s : Nat} (hσ : st.slot ≤ s) {x : Node}
    (hy : r.2.point.HonestAt y (evtTime r j)) (ht : evtTime r j ≤ b)
    (hx : SlottedConfirmation r y j p s x) :
    ∃ w i k v, HonestHeadAt r w i k v ∧ EmittedAt r v i ∧ i ≤ j ∧ v.slot = s ∧
      RunExtends r x v.target := by
  obtain ⟨e, he, ℓ, hℓ, hx⟩ := slottedConfirmation_iff.mp hx
  rcases hx with ⟨q, hq, hk, hs, hx⟩ | ⟨hs, U, hu, hx⟩
  · obtain ⟨w, i, k, a, ha, hem, hij, has, hext⟩ :=
      sleepy_regular_supporter sleepy service he hℓ (hs.symm ▸ hσ) ((tallyDelta_eq e).symm ▸ hq)
        hk hx hy ht
    exact ⟨w, i, k, a, ha, hem, hij.le, has.trans hs, hext⟩
  · exact optimistic_selection_supporter_emitted sleepy.clean.1
      (sleepy_optimistic_committee_budget sleepy) hσ hy he hℓ hu hs hx

/-- Both confirmation paths select below an actual honest HEAD of their own slot. -/
theorem SlottedConfirmation.sleepy_supporter (sleepy : SleepyFrom r st) {b : Time}
    (service : ACService r st.gst b) {y : V} {j p s : Nat} (hσ : st.slot ≤ s) {x : Node}
    (hy : r.2.point.HonestAt y (evtTime r j)) (ht : evtTime r j ≤ b)
    (hx : SlottedConfirmation r y j p s x) :
    ∃ w i k v, HonestHeadAt r w i k v ∧ EmittedAt r v i ∧ evtTime r i ≤ evtTime r j ∧ v.slot = s ∧
      RunExtends r x v.target := by
  obtain ⟨w, i, k, v, ha, hem, hij, hs, hext⟩ := sleepy_supporter_index sleepy service hσ hy ht hx
  exact ⟨w, i, k, v, ha, hem, evtTime_mono sleepy.clean.1 hij hx.event_lt_length, hs,
    hext⟩

/-- **A node that an honest validator confirmed from the start on**, at a slot `s`, or the block of
the start at its slot. -/
def OriginFrom (r : (epbsSystem ep V).Run) (st : Start) (s : Nat) (x : Node) : Prop :=
  st.slot ≤ s ∧ (OriginBy r r.2.horizon s x ∨ s = st.slot ∧ x = st.node)

/-- **A node confirmed from the start on before event `n`**, or the block of the start. -/
def EventFrom (r : (epbsSystem ep V).Run) (st : Start) (n : Nat) (x : Node) : Prop :=
  x = st.node ∨ ∃ y i p s, i < n ∧ r.2.point.HonestAt y (evtTime r i) ∧ st.slot ≤ s ∧
    SlottedConfirmation r y i p s x

theorem originFrom_iff {s : Nat} {x : Node} : OriginFrom r st s x ↔
    st.slot ≤ s ∧ (OriginBy r r.2.horizon s x ∨ s = st.slot ∧ x = st.node) := by rfl

theorem eventFrom_iff {n : Nat} {x : Node} : EventFrom r st n x ↔ x = st.node ∨
    ∃ y i p s, i < n ∧ r.2.point.HonestAt y (evtTime r i) ∧ st.slot ≤ s ∧
      SlottedConfirmation r y i p s x := by rfl

theorem OriginFrom.slot_le {s : Nat} {x : Node} (h : OriginFrom r st s x) : st.slot ≤ s := h.1

theorem OriginFrom.start : OriginFrom r st st.slot st.node := ⟨le_rfl, .inr ⟨rfl, rfl⟩⟩

theorem EventFrom.start {n : Nat} : EventFrom r st n st.node := .inl rfl

/-- Directed vote carry restricted to emissions in the strict engine prefix. Origins
remain horizon-bounded: a regular selection can occur after a successor has cast. -/
def VotesBefore (r : (epbsSystem ep V).Run) (st : Start) (j : Nat) : Prop :=
  ∀ s x, OriginFrom r st s x → ∀ y i p a, i < j →
    HonestHeadAt r y i p a → s < a.slot → RunExtends r x a.target

theorem VotesBefore.extends {j s : Nat} (votes : VotesBefore r st j) {x : Node}
    (hx : OriginFrom r st s x) {y : V} {i p : Nat} {a : HeadVote (Fintype.card V)}
    (hi : i < j) (ha : HonestHeadAt r y i p a) (hs : s < a.slot) : RunExtends r x a.target :=
  votes s x hx y i p a hi ha hs

/-- Every origin has a supporting HEAD of its slot strictly before a HEAD of a later slot. A regular
confirmation can be recorded after that HEAD; its supporter is still in the older slot's voting
window. The block of the start is supported by a ready seat of its slot. -/
theorem OriginFrom.supporter_before_later_cast (sleepy : SleepyFrom r st)
    (service : ACService r st.gst r.2.horizon) {s j : Nat} {x : Node}
    (hx : OriginFrom r st s x) {a : HeadVote (Fintype.card V)}
    (ha : EmittedAt r a j) (hs : s < a.slot) :
    ∃ u n m b, n < j ∧ HonestHeadAt r u n m b ∧ EmittedAt r b n ∧ b.slot = s ∧
      RunExtends r x b.target := by
  have hv := sleepy.clean.1
  obtain ⟨hσ, ⟨y, i, p, _, ht, hy, hx⟩ | ⟨rfl, rfl⟩⟩ := hx
  · obtain ⟨u, n, m, b, hb, hem, _, hbs, hxb⟩ :=
      hx.sleepy_supporter_index sleepy service hσ hy ht
    exact ⟨u, n, m, b, emitted_lt_of_slot_lt hv hem ha (hbs ▸ hs), hb, hem, hbs, hxb⟩
  · have hj := emittedAt_lt_length hv ha
    have hh := (evtTime_bounds hv hj).2
    have hlo : _ ≤ evtTime r j := (emittedAt_time hv ha).1
    have hle := slotStart_le (E := r.1) (Nat.succ_le_of_lt hs)
    push_cast at hle
    have hsH : 4 * r.1.ΔAC * st.slot + r.1.ΔAC ≤ r.2.horizon := by linarith [r.1.ΔAC_pos]
    obtain ⟨S, -, hcard, hS⟩ := sleepy_counted_casts sleepy (r.2.key a.signer) le_rfl hsH
    obtain ⟨k, hk⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hcard)
    obtain ⟨-, b, n, hb, -, hbs⟩ := hS k hk
    obtain ⟨q, hq, hqb, hw⟩ := emittedAt_iff.mp hb
    obtain ⟨m, hm⟩ := honestHeadAt_of_recorded hv hq hqb hw
    exact ⟨_, n, m, b, emitted_lt_of_slot_lt hv hb ha (hbs ▸ hs), hm, hb, hbs,
      sleepy.start.votes b n hb hbs⟩

/-- **Origins of one slot are compatible.** -/
theorem OriginFrom.same_slot (sleepy : SleepyFrom r st) (service : ACService r st.gst r.2.horizon)
    (hne : (HonestBlocks r).Nonempty) {s : Nat} {x z : Node} (hx : OriginFrom r st s x)
    (hz : OriginFrom r st s z) : CompatibleNodes r x z := by
  -- a confirmation of the start's slot has a supporter of that slot, which extends the start
  have mixed {x : Node} (hx : OriginBy r r.2.horizon st.slot x) : CompatibleNodes r x st.node := by
    obtain ⟨y, i, p, _, ht, hy, hx⟩ := hx
    obtain ⟨_, n, _, b, _, hem, _, hbs, hxb⟩ :=
      hx.sleepy_supporter_index sleepy service le_rfl hy ht
    exact run_extends_total sleepy.clean hxb (sleepy.start.votes b n hem hbs)
  obtain ⟨hσ, hx | ⟨rfl, rfl⟩⟩ := hx
  · obtain ⟨-, hz | ⟨rfl, rfl⟩⟩ := hz
    · exact origins_same_slot sleepy.clean service (sleepy_optimistic_committee_budget sleepy) hσ
        (sleepy.start.gst.trans (slotStart_le hσ)) hx hz
    · exact mixed hx
  · obtain ⟨-, hz | ⟨-, rfl⟩⟩ := hz
    · exact (mixed hz).symm
    · exact Or.inl ⟨hne.choose, hne.choose_spec, .refl⟩

/-- Use the retained root of an honest HEAD to ground the left endpoint of the refined run path. -/
theorem genesis_le_of_emitted_target (hv : (epbsSystem ep V).Valid r)
    {j : Nat} {a : HeadVote (Fintype.card V)} (he : EmittedAt r a j)
    {x : Node} (hxa : RunExtends r x a.target) :
    RunExtends r ⟨ep.genesisRoot, .pending⟩ x := by
  obtain ⟨T, hT, hTr, _⟩ := emitted_target_slot_le hv he
  have hT := honestBlocks_of_cut hv (emittedAt_honestCut hv he) hT
  obtain ⟨D, hD, hline⟩ := hxa
  obtain ⟨X, hX, hXr⟩ := root_of_extends_left ⟨T, hT, hTr⟩ hline
  obtain ⟨v, k, t, hk, ht0, htk, hh, hXk⟩ := hX
  have hkt : r.2.cutTime k ≤ t := by
    cases k with
    | zero => exact ht0
    | succ k => exact htk k (Nat.lt_succ_self k)
  have hcut : HonestCut r v k := ⟨hk, honestAt_of_le hkt hh⟩
  have hsplit := split_extends (Φ := ⟨HonestBlocks r, D, ∅⟩) (honestBlocks_of_cut hv hcut hXk)
    .pending x.status (by simp)
  rw [hXr] at hsplit
  exact (genesis_le_store hv hcut hXk).trans ⟨D, hD, hXr ▸ hsplit⟩

/-- Compare a higher-label optimistic selection using only the vote line already
proved before the cast. Unlike pairwise event safety, this also covers a selection
in the cast's own event, if its support excludes the current emission. -/
theorem compatible_of_optimistic_before_cast (sleepy : SleepyFrom r st)
    {j s : Nat} (votes : VotesBefore r st j) {x : Node} (hx : OriginFrom r st s x)
    {y : V} {i : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i)
    (hk : q.kind = .optimistic) (hs : s < q.slot) (hy : r.2.point.HonestAt y (evtTime r i))
    {z : Node} (hz : Compat.Confirms (Family.params (Reads.atCut r y i)) q z)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hij : i ≤ j)
    (hOwn : i = j → a ∉ q.heads.support) : CompatibleNodes r x z := by
  obtain ⟨b, k, hkj, hb, hbslot, hzb⟩ :=
    optimistic_supporter_before_cast sleepy.clean.1 (sleepy_optimistic_committee_budget sleepy)
      (hx.1.trans hs.le) hq hk hy hz ha hij hOwn
  obtain ⟨Q, hQ, hQb, hw⟩ := emittedAt_iff.mp hb
  obtain ⟨p, hp⟩ := honestHeadAt_of_recorded sleepy.clean.1 hQ hQb hw
  exact run_extends_total sleepy.clean (votes s x hx _ k p b hkj hp (hbslot ▸ hs)) hzb

/-- **An origin and a node confirmed before a cut are compatible**, if the origin has a supporting
HEAD before the cut. The supporting HEAD of the confirmed node is bounded by the selection's event
index, not just its wall-clock time. -/
theorem compatible_of_origin_votesBefore (sleepy : SleepyFrom r st)
    (service : ACService r st.gst r.2.horizon) {j s : Nat} (votes : VotesBefore r st j)
    {x z : Node} (ox : OriginFrom r st s x)
    (supportBefore : ∃ u n m a, n < j ∧ HonestHeadAt r u n m a ∧ EmittedAt r a n ∧ a.slot = s ∧
      RunExtends r x a.target)
    (hz : EventFrom r st j z) : CompatibleNodes r x z := by
  have hv := sleepy.clean.1
  obtain ⟨u, n, m, a, hn, ha, -, hs, hxa⟩ := supportBefore
  have hne : (HonestBlocks r).Nonempty := let ⟨F, hF, _⟩ := hxa; ⟨F, hF⟩
  -- the slot of `z`, and its supporting HEAD if that slot is after the origin's
  obtain ⟨t, oz, hsup⟩ : ∃ t, OriginFrom r st t z ∧ (s < t → ∃ u n m a, n < j ∧
      HonestHeadAt r u n m a ∧ a.slot = t ∧ RunExtends r z a.target) := by
    rcases hz with rfl | ⟨w, k, q, t, hkj, hw, hσ, hz⟩
    · exact ⟨st.slot, ⟨le_rfl, .inr ⟨rfl, rfl⟩⟩, fun h => absurd ox.1 (not_le.mpr h)⟩
    · have hk := hz.event_lt_length
      have ht_z := (evtTime_bounds hv hk).2
      refine ⟨t, ⟨hσ, .inl ⟨w, k, q, hk, ht_z, hw, hz⟩⟩, fun _ => ?_⟩
      obtain ⟨u, n, m, a, ha, _, hn, hs, hza⟩ :=
        hz.sleepy_supporter_index sleepy service hσ hw ht_z
      exact ⟨u, n, m, a, hn.trans_lt hkj, ha, hs, hza⟩
  rcases lt_trichotomy s t with hst | rfl | hts
  · obtain ⟨u, n, m, a, hn, ha, hs, hza⟩ := hsup hst
    exact run_extends_total sleepy.clean (votes s x ox u n m a hn ha (hs ▸ hst)) hza
  · exact ox.same_slot sleepy service hne oz
  · exact run_extends_total sleepy.clean hxa (votes t z oz u n m a hn ha (hs ▸ hts))

/-- A regular success in the cast's event is a logged selection even when vetoed.
Its supporting HEAD comes from before that event. -/
private theorem compatible_of_regular_at_cast (sleepy : SleepyFrom r st)
    (service : ACService r st.gst r.2.horizon) {j s : Nat} (votes : VotesBefore r st j)
    {x : Node} (hx : OriginFrom r st s x)
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    (hk : q.kind = .regular) (hy : r.2.point.HonestAt y (evtTime r j))
    {z : Node} (hz : Confirmation.getConfirmation q.frame q.slot q.heads = some z)
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a j) (hs : s < a.slot) :
    CompatibleNodes r x z := by
  have hv := sleepy.clean.1
  obtain ⟨p, e, he, hqe⟩ := (mem_talliesAt_iff hv).mp hq
  obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac he hqe
  have hsel := SlottedConfirmation.of_regular he hℓ (tallyDelta_eq e ▸ hqe) hk rfl hz
  have hj := hsel.event_lt_length
  have ht := (evtTime_bounds hv hj).2
  -- the regular tally of the cast's event is of the slot before the cast's
  have hσ : s ≤ q.slot := by
    have h1 := ((tallyRead_timing hv hj hq).1 hk).1
    have h2 : _ ≤ evtTime r j := (emittedAt_time hv ha).1
    by_contra! hlt
    have h3 := slotStart_le (E := r.1) (show q.slot + 2 ≤ a.slot by omega)
    push_cast at h3
    linarith [r.1.ΔAC_pos]
  rcases hσ.lt_or_eq with hlt | rfl
  · obtain ⟨u, n, k, b, hb, _, hn, hbs, hzb⟩ :=
      sleepy_regular_supporter sleepy service he hℓ (hx.1.trans hσ) hqe hk hz hy ht
    exact run_extends_total sleepy.clean (votes s x hx u n k b hn hb (hbs ▸ hlt)) hzb
  · obtain ⟨_, _, _, _, _, _, _, _, F, hF, _⟩ := hx.supporter_before_later_cast sleepy service ha hs
    exact hx.same_slot sleepy service ⟨F, hF⟩ ⟨hx.1, .inl ⟨y, j, p, hj, ht, hy, hsel⟩⟩

/-- Compare every tally strictly before the emitting tally against the older origin,
using only votes from the strict event prefix. -/
theorem compatible_of_tally_at_cast (sleepy : SleepyFrom r st)
    (service : ACService r st.gst r.2.horizon) {j s i i' : Nat} (votes : VotesBefore r st j)
    {x : Node} (hx : OriginFrom r st s x)
    {y : V} (hy : r.2.point.HonestAt y (evtTime r j))
    {Q : Tally (Fintype.card V)} (hQi : (Reads.talliesAt r y j)[i]? = some Q)
    {a : HeadVote (Fintype.card V)} (hQa : Q.emittedHead = some a) (hs : s < a.slot)
    {q : Tally (Fintype.card V)} (hqi : (Reads.talliesAt r y j)[i']? = some q)
    (hlt : i' < i) {z : Node}
    (hz : Compat.Confirms (Family.params (Reads.atCut r y j)) q z) : CompatibleNodes r x z := by
  have hv := sleepy.clean.1
  have hQ := List.mem_of_getElem? hQi
  have hq := List.mem_of_getElem? hqi
  obtain ⟨-, htime, -⟩ := head_cast_sends hv hQ hQa
  obtain rfl := emitted_signer_key hv hQ hQa
  have ha : EmittedAt r a j := emittedAt_iff.mpr ⟨Q, hQ, hQa, htime ▸ hy⟩
  rcases Compat.confirms_iff.mp hz with ⟨hk, hreg⟩ | ⟨hk, -⟩
  · exact compatible_of_regular_at_cast sleepy service votes hx hq hk hy hreg ha hs
  · have hqt : q.time = evtTime r j := (tally_frame_retained r.2 hv _ j q hq).1
    have hqs := (AC.optTally_iff.mp (Family.optimistic_event hv _ hq hk)).1
    rw [hqt, htime, (cast_times hv hQ hQa (by omega)).1] at hqs
    exact compatible_of_optimistic_before_cast sleepy votes hx hq hk (hqs ▸ hs) hy hz ha le_rfl
      (fun _ => own_head_absent_of_tally_lt hv hy hQi hQa hqi hlt hk)

/-- **Nodes confirmed before a cut are compatible**, given the vote carry before the cut. -/
theorem eventSafety_of_votesBefore (sleepy : SleepyFrom r st)
    (service : ACService r st.gst r.2.horizon) (hne : (HonestBlocks r).Nonempty)
    {j : Nat} (votes : VotesBefore r st j) {x z : Node}
    (hx : EventFrom r st j x) (hz : EventFrom r st j z) : CompatibleNodes r x z := by
  have key {x z : Node} (hx : EventFrom r st j x) (hxs : x ≠ st.node) (hz : EventFrom r st j z) :
      CompatibleNodes r x z := by
    obtain ⟨y, i, p, s, hij, hy, hσ, hx⟩ := hx.resolve_left hxs
    have hi := hx.event_lt_length
    have ht := (evtTime_bounds sleepy.clean.1 hi).2
    obtain ⟨u, n, m, a, ha, hem, hn, hs, hxa⟩ :=
      hx.sleepy_supporter_index sleepy service hσ hy ht
    exact compatible_of_origin_votesBefore sleepy service votes
      ⟨hσ, .inl ⟨y, i, p, hi, ht, hy, hx⟩⟩ ⟨u, n, m, a, hn.trans_lt hij, ha, hem, hs, hxa⟩ hz
  by_cases hxs : x = st.node
  · by_cases hzs : z = st.node
    · rw [hxs, hzs]
      exact Or.inl ⟨hne.choose, hne.choose_spec, .refl⟩
    · exact (key hz hzs hx).symm
  · exact key hx hxs hz

/-- Induct on the event index. The cast step receives directed carry only for older emissions, so it
cannot use the current cast as support. -/
theorem votesBefore_of_cast_step
    (step : ∀ j, VotesBefore r st j → ∀ s x, OriginFrom r st s x → ∀ y p a,
      HonestHeadAt r y j p a → s < a.slot → RunExtends r x a.target) :
    ∀ j, VotesBefore r st j := by
  intro j
  induction j with
  | zero =>
    intro _ _ _ _ _ _ _ hi
    exact (Nat.not_lt_zero _ hi).elim
  | succ j ih =>
    intro s x hx y i p a hi ha hs
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with h | heq
    · exact ih s x hx y i p a h ha hs
    · subst i
      exact step j ih s x hx y p a ha hs

private def LockOrigins (r : (epbsSystem ep V).Run) (y : V) (j p : Nat) (ls : List Lock) : Prop :=
  ∀ l ∈ ls, (∃ k ∈ (Reads.atCut r y j).node.ac.locks, k.slot = l.slot ∧
      RunExtends r l.target k.target) ∨
    ∃ q < p, ∃ x, SlottedConfirmation r y j q l.slot x ∧ RunExtends r l.target x

private theorem lock_origins_steps (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hh : HonestCut r y (j + 1)) :
    LockOrigins r y j 0 (Reads.atCut r y j).node.ac.locks ∧
      ∀ p e, (eventLog r y j)[p]? = some e → LockOrigins r y j p e.acPre.locks →
        LockOrigins r y j (p + 1) e.acPost.locks := by
  obtain ⟨hr, hb, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))
  have hne : (HonestBlocks r).Nonempty :=
    ⟨_, honestBlocks_of_cut hv hh (Goldilocks.Store.cache_invariants _ _ _ _ hr).1⟩
  have refl (x : Node) : RunExtends r x x := ⟨_, hne.choose_spec, .refl⟩
  refine ⟨fun l hl => Or.inl ⟨l, hl, rfl, refl _⟩, fun p e he hpre l hl => ?_⟩
  -- the lock was held before the call, below its old target, or is a confirmation of the call
  obtain ⟨k, hk, hks, hlk⟩ | ⟨x, hx, hlx⟩ :
      (∃ k ∈ e.acPre.locks, k.slot = l.slot ∧ RunExtends r l.target k.target) ∨
        ∃ x, SlottedConfirmation r y j p l.slot x ∧ RunExtends r l.target x := by
    cases hc : e.cut with
    | fg f =>
      exact Or.inl ⟨l, eventLog_fg_locks (List.mem_of_getElem? he) hc ▸ hl, rfl, refl _⟩
    | ac ℓ =>
      have hfr := acCall_frame_eq_replay he hc
      have lift {a b : Node} (h : Extends (eraseFrame ℓ.frame) a b) : RunExtends r a b :=
        runExtends_of_erase (hfr ▸ fun _ h => fgBeforeCall_honestBlocks hv hh.1 hh.2 h.1) hne h
      have hanch (x : Node) (hx : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = x.root) :
          Extends (eraseFrame ℓ.frame) ⟨(eraseFrame ℓ.frame).F.root, .pending⟩ x := by
        rw [hfr] at hx ⊢
        have hsub := (fgBeforeCall_tree_bounds (r := r) y j p).2
        exact AC.erase_anchored (boundTree_iff.mpr fun C hC P hP =>
          boundTree_iff.mp hb C (hsub hC) P (hsub hP)) _ hx
      exact (lock_writer_at_call_slotted hv he hc hl hanch).imp
        (fun ⟨k, hk, hks, h⟩ => ⟨k, hk, hks, lift h⟩) fun ⟨x, hx, h⟩ => ⟨x, hx, lift h⟩
  · rcases hpre k hk with ⟨k', hk', hk's, hkk'⟩ | ⟨q, hq, x, hx, hkx⟩
    · exact Or.inl ⟨k', hk', hk's.trans hks, hlk.trans hkk'⟩
    · exact Or.inr ⟨q, Nat.lt_succ_of_lt hq, x, hks ▸ hx, hlk.trans hkx⟩
  · exact Or.inr ⟨p, Nat.lt_succ_self p, x, hx, hlx⟩

private theorem lock_origins_in_event (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hh : HonestCut r y (j + 1)) :
    LockOrigins r y j (eventLog r y j).length (Reads.atCut r y (j + 1)).node.ac.locks ∧
      ∀ p e, (eventLog r y j)[p]? = some e → LockOrigins r y j p e.acPre.locks :=
  let ⟨h0, step⟩ := lock_origins_steps hv hh
  eventLog_locks_forward h0 step

/-- A lock in the pre-state of entry `p` traces to the start of the event or to a confirmation
at a strictly earlier entry of that event. A write inside entry `p` does not count. -/
theorem entry_lock_origin (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    (hh : HonestCut r y (j + 1)) {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : (eventLog r y j)[p]? = some e) {l : Lock} (hl : l ∈ e.acPre.locks) :
    (∃ k ∈ (Reads.atCut r y j).node.ac.locks, RunExtends r l.target k.target) ∨
      ∃ q < p, ∃ x, ConfirmedEvent r y j q x ∧ RunExtends r l.target x :=
  ((lock_origins_in_event hv hh).2 p e he l hl).imp (fun ⟨k, hk, _, h⟩ => ⟨k, hk, h⟩)
    fun ⟨q, hq, x, hx, h⟩ => ⟨q, hq, x, confirmedEvent_iff_exists_slot.mpr ⟨_, hx⟩, h⟩

/-- **Every lock held at an honest cut has a writing confirmation of its own slot, and a lock of
that slot held at the end of the writing event**: following the lock back through the events that
carried it (slot preserved), it is below a lock `L` of its slot held at the cut after the event
`i'` where it was written, and `L` is below the output of a confirmation, regular or optimistic,
by the same node at `i'`, whose slot is the lock's. -/
theorem lockOrigin_slotted_held_atCut (hv : (epbsSystem ep V).Valid r) {y : V} :
    ∀ i, HonestCut r y i → ∀ l ∈ (Reads.atCut r y i).node.ac.locks,
      ∃ i' < i, ∃ p w, SlottedConfirmation r y i' p l.slot w ∧
        ∃ L ∈ (Reads.atCut r y (i' + 1)).node.ac.locks, L.slot = l.slot ∧
          RunExtends r l.target L.target ∧ RunExtends r L.target w := by
  intro i
  induction i with
  | zero => exact fun _ _ => nofun
  | succ j ih =>
    intro hh l hl
    rcases (lock_origins_in_event hv hh).1 l hl with ⟨k, hk, hks, hdown⟩ | ⟨p, _, x, hx, hdown⟩
    · obtain ⟨i', hi', p, w, hw, L, hL, hLs, hkL, hLw⟩ :=
        ih (honestCut_of_le hv (Nat.le_succ j) hh) k hk
      exact ⟨i', hi'.trans (Nat.lt_succ_self j), p, w, hks ▸ hw, L, hL, hLs.trans hks,
        hdown.trans hkL, hLw⟩
    · have ⟨F, hF, _⟩ := hdown
      exact ⟨j, Nat.lt_succ_self j, p, x, hx, l, hl, rfl, ⟨F, hF, .refl⟩, hdown⟩

/-- **Every lock held at an honest cut has a writing confirmation of its own slot**
(`lockOrigin_slotted_held_atCut` without the held lock). -/
theorem lockOrigin_slotted_atCut (hv : (epbsSystem ep V).Valid r) {y : V} :
    ∀ i, HonestCut r y i → ∀ l ∈ (Reads.atCut r y i).node.ac.locks,
      ∃ i' < i, ∃ p w, SlottedConfirmation r y i' p l.slot w ∧ RunExtends r l.target w :=
  fun i hi l hl =>
    let ⟨i', hi', p, w, hw, _, _, _, hlL, hLw⟩ := lockOrigin_slotted_held_atCut hv i hi l hl
    ⟨i', hi', p, w, hw, hlL.trans hLw⟩

/-- A lock at an honest cut lies below an earlier confirmation of an honest node. -/
private theorem cut_lock_event (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    (hi : HonestCut r y i) {l : Lock} (hl : l ∈ (Reads.atCut r y i).node.ac.locks) :
    ∃ x, EventWithin r i x ∧ RunExtends r l.target x :=
  let ⟨j, hj, p, x, hx, h⟩ := lockOrigin_slotted_atCut hv i hi l hl
  ⟨x, ⟨y, j, p, hj, (honestCut_of_le hv hj hi).2, confirmedEvent_iff_exists_slot.mpr ⟨_, hx⟩⟩, h⟩

/-- Every stored lock at an honest cut lies below an earlier confirmation, or is genesis.
The target retains its refined status. -/
theorem cut_locks_anchored (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    (hi : HonestCut r y i) {l : Lock} (hl : l ∈ (Reads.atCut r y i).node.ac.locks) :
    Anchored r i l.target := Or.inr (cut_lock_event hv hi hl)

private theorem LockOrigins.anchored (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    (hh : HonestCut r y (j + 1)) {ls : List Lock} (h : LockOrigins r y j p ls) {l : Lock}
    (hl : l ∈ ls) : Anchored r (j + 1) l.target := by
  right
  rcases h l hl with ⟨k, hk, _, hlk⟩ | ⟨q, _, x, hx, hlx⟩
  · obtain ⟨x, ⟨w, i, q, hi, hw, hx⟩, hkx⟩ :=
      cut_lock_event hv (honestCut_of_le hv (Nat.le_succ j) hh) hk
    exact ⟨x, ⟨w, i, q, hi.trans (Nat.lt_succ_self j), hw, hx⟩, hlk.trans hkx⟩
  · exact ⟨x, ⟨y, j, q, Nat.lt_succ_self j, hh.2, confirmedEvent_iff_exists_slot.mpr ⟨_, hx⟩⟩, hlx⟩

/-- Every lock in a logged pre-state is anchored by the containing honest event cut. -/
theorem entry_locks_anchored (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    (hh : HonestCut r y (j + 1)) {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : (eventLog r y j)[p]? = some e) {l : Lock} (hl : l ∈ e.acPre.locks) :
    Anchored r (j + 1) l.target :=
  ((lock_origins_in_event hv hh).2 p e he).anchored hv hh hl

/-- An honest row of a tick names an entry below a lock of the state that its attest duty reads, of
a slot at most two before the row's. -/
private theorem row_below_source_lock (clean : CleanRun r) {j : Nat}
    {w : V} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt w j t) (ho : o ∈ r.2.releasesAt j)
    {a : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg a))
    (hh : r.2.point.HonestAt w (evtTime r j)) :
    r.2.events[j]? = some (.tick w t) ∧ HonestCut r w (j + 1) ∧
      ∃ pre p l, LockOrigins r w j p (Family.tickPre r w j t pre).1.st.node.ac.locks ∧
        l ∈ (Family.tickPre r w j t pre).1.st.node.ac.locks ∧
        (Family.params (Family.tickPre r w j t pre).1.st).slot t ≤ l.slot + 2 ∧
        RunExtends r ⟨a.T, .pending⟩ l.target := by
  have hv := clean.1
  obtain ⟨pre, post, hds, he, haw, l, hl, -, hls, E, hE, hEr, -, X, -, hXr, hEX⟩ :=
    attest_source_lock r hs ho hm
  have hcut : HonestCut r w (j + 1) := ⟨(List.getElem?_eq_some_iff.mp he).1, hh⟩
  have hsub : (Family.tickPre r w j t pre).1.st.node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => honestBlocks_of_cut hv hcut (tickPre_store_sub hv he haw hds h)
  have hrow := runExtends_pending_of_anc (honestChildBinds_iff.mpr
    (honestChildBinds_of_run hv clean.2)) (hsub hE) (Goldilocks.Anc.mono hsub hEX) l.target.status
  rw [hEr, hXr] at hrow
  obtain ⟨h0, step⟩ := lock_origins_steps hv hcut
  obtain ⟨p, hpre⟩ := tickPre_locks_forward he haw hds h0 step
  exact ⟨he, hcut, pre, p, l, hpre, hl, hls, hrow⟩

/-- An honest row names an entry below genesis or below a confirmation in the prefix
ending with the release event. Keep the confirmation witness for relaying the line. -/
theorem attestation_source_at_honest_release (clean : CleanRun r) {j : Nat}
    {w : V} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt w j t) (ho : o ∈ r.2.releasesAt j)
    {a : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg a))
    (hh : r.2.point.HonestAt w (evtTime r j)) :
    RunExtends r ⟨a.T, .pending⟩ ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ c, EventWithin r (j + 1) c ∧ RunExtends r ⟨a.T, .pending⟩ c := by
  obtain ⟨_, hcut, _, _, l, horig, hl, _, hrow⟩ := row_below_source_lock clean hs ho hm hh
  rcases horig.anchored clean.1 hcut hl with hg | ⟨c, hc, hlc⟩
  · exact Or.inl (hg ▸ hrow)
  · exact Or.inr ⟨c, hc, hrow.trans hlc⟩

theorem EventFrom.mono {n m : Nat} {x : Node} (h : EventFrom r st n x) (hnm : n ≤ m) :
    EventFrom r st m x :=
  h.imp_right fun ⟨y, i, p, s, hi, hy, hs, hx⟩ => ⟨y, i, p, s, hi.trans_le hnm, hy, hs, hx⟩

/-- **A lock that can still be live after the start is below a node confirmed from the start
on.** -/
theorem lock_from (hv : (epbsSystem ep V).Valid r) (start : StartsAt r st) {y : V} {i : Nat}
    (hi : HonestCut r y i) {l : Lock} (hl : l ∈ (Reads.atCut r y i).node.ac.locks)
    (hlive : st.slot < l.slot + ep.k) : ∃ c, EventFrom r st i c ∧ RunExtends r l.target c := by
  rcases Nat.lt_or_ge l.slot st.slot with h | h
  · exact ⟨_, .inl rfl, start.locks y i hi l hl h hlive⟩
  · obtain ⟨j, hj, p, w, hw, hlw⟩ := lockOrigin_slotted_atCut hv i hi l hl
    exact ⟨w, .inr ⟨y, j, p, l.slot, hj, (honestCut_of_le hv hj hi).2, h, hw⟩, hlw⟩

/-- **An honest finality vote above the start's height names a block below a node confirmed from the
start on**, in the prefix ending with the release event. -/
theorem attestation_source_from (clean : CleanRun r) (start : StartsAt r st) {j : Nat}
    {w : V} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt w j t) (ho : o ∈ r.2.releasesAt j)
    {a : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg a)) (hh : st.height < a.h)
    (hw : r.2.point.HonestAt w (evtTime r j)) :
    ∃ c, EventFrom r st (j + 1) c ∧ RunExtends r ⟨a.T, .pending⟩ c := by
  have hv := clean.1
  rcases lt_or_ge (evtTime r j) (4 * r.1.ΔAC * (st.slot + 1 : Nat)) with hlt | hge
  · obtain ⟨he', -, haw', hsel, pre', post', hds', hatt⟩ :=
      FGProjection.RunCuts.released_fg_attest r.2 hs ho hm
    exact ⟨_, .inl rfl, start.rows w j a
      (signAt_of_attestsAt he' haw' hsel hds' hatt) hw hh hlt⟩
  obtain ⟨he, hcut, pre, _, l, horig, hl, hls, hrow⟩ := row_below_source_lock clean hs ho hm hw
  have hte : evtTime r j = t := evtTime_of_getElem he
  have hslot : st.slot + 1 ≤ l.slot + 2 := by
    have h := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Family.tickPre r w j t pre).1.st)
      (hte ▸ evtTime_nonneg hv j) ((st.slot + 1 : Nat) : Int)).mp (hte ▸ hge)
    exact le_trans (by exact_mod_cast h) hls
  have hk2 := ep.two_le_k
  rcases horig l hl with ⟨k, hk, hks, hlk⟩ | ⟨q, -, x, hx, hlx⟩
  · obtain ⟨c, hc, hkc⟩ :=
      lock_from hv start (honestCut_of_le hv (Nat.le_succ j) hcut) hk (by omega)
    exact ⟨c, hc.mono (Nat.le_succ j), hrow.trans (hlk.trans hkc)⟩
  · have hσ : st.slot ≤ l.slot := by
      by_contra! h
      have h1 := slotStart_le (E := r.1) (Nat.succ_le_of_lt h)
      have h2 := (slottedConfirmation_time hv hx).2
      push_cast at h1 h2 hge
      rcases h2 with h2 | h2 <;> linarith [r.1.ΔAC_pos]
    exact ⟨x, .inr ⟨w, j, q, l.slot, Nat.lt_succ_self j, hw, hσ, hx⟩, hrow.trans hlx⟩

/-- An attestation above the start's height released before the cast names a PENDING node comparable
with the exact origin status. The release index, not its timestamp, puts every lock
writer of the attest-time state in the strict cast prefix. -/
theorem compatible_of_attestation_before_cast (clean : CleanRun r) (start : StartsAt r st)
    {x : Node} {N j : Nat} (hP : ∀ c, EventFrom r st N c → CompatibleNodes r x c)
    {w : V} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt w j t) (ho : o ∈ r.2.releasesAt j)
    {a : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg a)) (hh : st.height < a.h)
    (hjN : j < N) (hw : r.2.point.HonestAt w (evtTime r j)) :
    CompatibleNodes r x ⟨a.T, .pending⟩ := by
  obtain ⟨c, hc, hrc⟩ := attestation_source_from clean start hs ho hm hh hw
  rcases hP c (hc.mono hjN) with hxc | hcx
  · exact run_extends_total clean hxc hrc
  · exact Or.inr (hrc.trans hcx)

/-- A read covers a prefix if FG has already finalized past it, or if both local
inputs to the confirmed read cover it above the frame root. -/
def ReadCoversAt (r : (epbsSystem ep V).Run) (y : V) (i : Nat) (x : Node) : Prop :=
  let L := Reads.atCut r y i
  let Φ := Goldilocks.Node.frame L.node
  RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
    (Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      Extends Φ x (headReadAtCut r y i))

theorem readCoversAt_iff {y : V} {i : Nat} {x : Node} : ReadCoversAt r y i x ↔
    let L := Reads.atCut r y i
    let Φ := Goldilocks.Node.frame L.node
    RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
      (Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
        Extends Φ x (headReadAtCut r y i)) := by rfl

/-- This is the local half of directional extension: a covered prefix lies below the
actual refined read. Establishing cover at the later ready cut is a separate obligation. -/
theorem read_extends_of_cover (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {x : Node}
    (hy : HonestCut r y i) (hx : ReadCoversAt r y i x) :
    RunExtends r x (confirmedReadAtCut r y i) := by
  let L := Reads.atCut r y i
  let Φ := Goldilocks.Node.frame L.node
  let f : Node := ⟨Φ.F.root, .pending⟩
  let good := fun z => Extends Φ f z ∧ Extends Φ z L.node.ac.latestConfirmed ∧
    Extends Φ z (headReadAtCut r y i)
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have ht := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hTree : Φ.tree.Finite := ht.1.subset fun _ hb => hb.1
  have hRoot : Set.InjOn Goldilocks.Block.root Φ.tree :=
    fun _ hB _ hC hEq => ht.2.1.1 hB.1 hC.1 hEq
  have hF : Φ.F ∈ Φ.tree := ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  have hsub : Φ.tree ⊆ HonestBlocks r := fun _ hB => honestBlocks_of_cut hv hy hB.1
  have lift {a b : Node} (h : Extends Φ a b) : RunExtends r a b :=
    ⟨Φ.F, hsub hF, extends_mono (Ψ := ⟨HonestBlocks r, Φ.F, ∅⟩) hsub h⟩
  change RunExtends r x ((Confirmation.deepest Φ good).getD f)
  rcases hx with hx | hx
  · apply hx.trans
    cases h : Confirmation.deepest Φ good with
    | none => exact lift .refl
    | some m => exact lift (Confirmation.deepest_spec h).1.1
  · have hx : good x := hx
    obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree hx
      (fun _ hz => root_of_extends ⟨Φ.F, hF, rfl⟩ hz.1)
    rw [hm]
    exact lift (Confirmation.extends_deepest hTree hRoot hm hx
      (extends_total hRoot hx.2.1 (Confirmation.deepest_spec hm).1.2.1))

end Consensus.EpbsGoldilocks

end
