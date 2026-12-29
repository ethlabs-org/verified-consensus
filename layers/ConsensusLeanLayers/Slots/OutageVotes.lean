module
public import ConsensusLeanLayers.Slots.TodayRunCorrect
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
import ConsensusLeanLayers.Check.TodayCallsOutage
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayBlocks
import ConsensusLeanLayers.Slots.TodayProof
import ConsensusLeanLayers.Slots.TodayRunAssumed
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunFew
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunHealthySlots
import ConsensusLeanLayers.Slots.TodayRunReadSafe
import ConsensusLeanLayers.Slots.TodayRunVote
import ConsensusLeanLayers.Slots.TodayVoting
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Members
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.CommitteeVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Chains
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks: during an outage nodes vote only for what was read before it

`votes_keep_stable`: a ready user reads a transaction at time `T`, in some block. Then a node that
is honest and awake throughout the run votes during the outage only for this block or for blocks
that extend it. The certified `persists` says what users read once the outage is over. This is about
the votes while it lasts.

* The outage is that of the certified statement: `T` is at least `4 k + 6` delays before it.
* `votes_keep_stable_any` says the same for any quorum rule under which the faulty validators alone
  are never a quorum. A changing validator set has such a rule.
* It is about nodes that are awake throughout. It says nothing of a node that wakes up during the
  outage. Such a node has none of the locks that hold the others.

The proof takes the slot of the vote as the last one that the outage reaches. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain Optimistic.Link Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

/-- **The slots up to a vote during an outage.** Slot `m` is the last whose votes arrive before it,
and slot `s` is that of the vote. Whoever votes in between was awake in the `k + 1` slots up to `m`,
and so holds the locks. -/
private theorem outage_until [Ordered S rho hn] (hc : Faithful S rho on) {T b₀ b₁ : Time}
    (h : Outage (goldilocksSleepyAdvert S) rho T b₀ b₁) {c η : Time}
    (eη : η = delays rho (goldilocksSleepyAdvert S).params.η)
    (ec : c = max (delays rho (goldilocksSleepyAdvert S).params.catchUp) (η - 1)) {T₀ s : Nat}
    (hT₀ : time E T₀ ≤ T) (hs₀ : b₀ ≤ time E (4 * s + 1)) (hs₁ : time E (4 * s) < b₁)
    (hz : time E (4 * s) ≤ rho.horizon) :
    ∃ m, T₀ / 4 + 1 + S.k ≤ m ∧ m < s ∧ s ≤ m + S.k ∧
      (∀ i < m, (outcomeOf on (run S rho hn c (5 * E.ΔAC) η on)).good i) ∧
      (outcomeOf on (run S rho hn c (5 * E.ΔAC) η on)).onTime m ∧
      ∀ q, m < q → q ≤ s → ∀ x ∈ (today S rho c (5 * E.ΔAC) η).voters q, ∀ i, m ≤ i + S.k →
        i ≤ m → i + 1 < q → x ∈ (run S rho hn c (5 * E.ΔAC) η on).upTo i 6 := by
  have hΔ := E.ΔAC_pos
  have hk := S.two_le_k
  obtain ⟨⟨h0, hT, h01, hb⟩, hnet, -, hK⟩ := h
  change T + ((4 * S.k + 6 : Nat) : Time) * E.ΔAC ≤ b₀ at hT
  have hη : η = ((8 * S.k + 6 : Nat) : Time) * E.ΔAC := eη
  have hη2 : 22 * E.ΔAC ≤ η := by
    rw [hη]
    exact Int.mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 22 ≤ 8 * S.k + 6)) hΔ.le
  have hη0 : 0 < η := by linarith
  obtain ⟨h1, h2, h3⟩ := owed (c := c) (W := 5 * E.ΔAC) (η := η) hc (by linarith)
    (((by linarith [catch_up (rho := rho)] : _ ≤ _).trans (le_max_left _ _)).trans ec.ge)
  have hb₀ : time E (T₀ + (4 * S.k + 6)) ≤ b₀ := by
    refine le_trans ?_ hT
    unfold time at hT₀ ⊢
    push_cast at hT₀ ⊢
    linarith
  obtain ⟨m, e, m1, m2, e1, hme, hek, -⟩ := outage_slots hk ((time_le (by omega)).trans hb₀) h01 hb
  have h6 := time_lt (hb₀.trans_lt m2)
  have h7 := time_lt ((m1.trans hs₀).trans_lt (time_lt_succ _))
  have h8 := time_lt (hs₁.trans_le e1)
  have reach : ∀ q ≤ 4 * s, time E q ≤ rho.horizon := fun q hq => (time_le hq).trans hz
  have committee : ∀ δ, 0 ≤ δ → δ ≤ η → rho.point.SleepyIn
      (fun t => Today.watched S rho (max 0 (t - δ))) (1 / 2) η c (5 * E.ΔAC) 0 rho.horizon := by
    have := hK
    rw [watched_eq] at this
    subst ec eη
    exact this
  have long : ((4 * (S.k + S.k) + 2 : Nat) : Time) * E.ΔAC ≤ c := by
    rw [ec]
    refine le_trans ?_ (le_max_right _ _)
    have : ((4 * (S.k + S.k) + 2 : Nat) : Time) * E.ΔAC + E.ΔAC ≤ η := by
      rw [hη, ← add_one_mul]
      exact Int.mul_le_mul_of_nonneg_right (by push_cast; linarith) hΔ.le
    linarith [Int.add_one_le_iff.2 hΔ]
  obtain ⟨O, -⟩ := World.outageMapped (w := today S rho c (5 * E.ΔAC) η) S.k S.k (1 / 2) b₀ b₁
    le_rfl hη0 (by change 0 ≤ 5 * E.ΔAC; linarith) h1 h2 h3 hnet committee
      (fun q _ => Finset.card_pos.1 (someone (hn := hn) hc c (5 * E.ΔAC) η q)) long
        m e hk hme hek m1 e1
  refine ⟨m, by omega, by omega, by omega, fun i hi => ?_, ?_, fun q q1 q2 x hx i i1 i2 i3 => ?_⟩
  · exact (goodReadWith c (5 * E.ΔAC) η hc i (reach _ (by omega))).2.2
      (O.before i hi (reach _ (by omega)))
  · exact (goodReadWith c (5 * E.ΔAC) η hc m (reach _ (by omega))).2.1 (O.last (reach _ (by omega)))
  · exact ((goodReadWith c (5 * E.ΔAC) η hc i (reach _ (by omega))).1 6 le_rfl
      (reach _ (by omega))).ge (World.voter_stayed (w := today S rho c (5 * E.ΔAC) η)
        (by change 0 ≤ 5 * E.ΔAC; linarith) hη0 long (reach (4 * q + 0) (by omega)) hx (by omega)
          i1 i2 i3)

/-- **All voters vote for what a user was shown before the outage**, without optimistic
confirmation. -/
private theorem votes_off [Ordered S rho hn] (hc : Faithful S rho) {c η : Time}
    (H : Based S rho hn c (5 * E.ΔAC) η) (few : ∀ s, 2 * (reached (run S rho hn c (5 * E.ΔAC) η)
      s).ncard < (↑((today S rho c (5 * E.ΔAC) η).committee s) : Set V).ncard)
    {v : V} {τ : Time} {T₀ j₀ k₀ i₀ m s : Nat} (hm : T₀ / 4 + 1 + S.k ≤ m)
    (R : Asks S rho hn c (5 * E.ΔAC) η v τ T₀ j₀ k₀ i₀) (h1 : m < s) (h2 : s ≤ m + S.k)
    (good : ∀ i < m, (run S rho hn c (5 * E.ΔAC) η).outcome.good i)
    (last : (run S rho hn c (5 * E.ΔAC) η).outcome.onTime m)
    (stayed : ∀ q, m < q → q ≤ s → ∀ x ∈ (today S rho c (5 * E.ΔAC) η).voters q, ∀ i, m ≤ i + S.k →
        i ≤ m → i + 1 < q → x ∈ (run S rho hn c (5 * E.ΔAC) η).upTo i 6) :
    ∀ x ∈ (today S rho c (5 * E.ΔAC) η).voters s,
      tip S rho hn v k₀ τ ≤ ⟨(today S rho c (5 * E.ΔAC) η).vote s x⟩ := by
  have hj := R.reader.slot
  have hC := H.shown R fun i hi => good i (by omega)
  obtain ⟨_, hq⟩ := H.backed
  obtain ⟨Z, hZ⟩ := exists_within (E := E) hc.valid.horizon_nonneg
  have O : (trim (run S rho hn c (5 * E.ΔAC) η)).outcome.Outage S.k S.k m s :=
    ⟨fun i hi => trim_slot (good i hi), trim_timely last, ⟨h1, h2⟩, S.two_le_k, stayed⟩
  exact (TodayCalls.outage_reads (params (E := E) S hn).two_le_k (params (E := E) S hn).two_le_c
    H.valid (trim_follows H.follows) (trim_signed hq) (N := s + Z) (fun x t ht => by
      have h := no_more hc H.follows (N := s + Z) (hZ.2.trans_le (time_le (by omega))) x t ht
      rw [← trim_at] at h
      exact h)
      (fun q _ => few q) (fun q => (someone (hn := hn) hc c (5 * E.ΔAC) η q).trans_eq
        (Set.ncard_coe_finset _).symm) O (by change j₀ + S.k + 1 ≤ m; omega) hC (j := s) (by omega)
          (by omega) (by omega) fun i a b => absurd a (by omega)).1

/-- **All voters vote for what a user was shown before the outage**, with optimistic
confirmation. -/
private theorem votes_on [Ordered S rho hn] (hc : Faithful S rho true) (hF : NoneAlone S rho hn)
    {c η : Time} (hη : 2 * E.ΔAC ≤ η) (few : ∀ s, 2 * (reached (run S rho hn c (5 * E.ΔAC) η true)
      s).ncard < (↑((today S rho c (5 * E.ΔAC) η).committee s) : Set V).ncard)
    {v : V} {τ : Time} {T₀ j₀ k₀ i₀ m s : Nat} (hm : T₀ / 4 + 1 + S.k ≤ m)
    (R : Asks S rho hn c (5 * E.ΔAC) η v τ T₀ j₀ k₀ i₀ true) (h1 : m < s) (h2 : s ≤ m + S.k)
    (good : ∀ i < m, (outcomeOf true (run S rho hn c (5 * E.ΔAC) η true)).good i)
    (last : (outcomeOf true (run S rho hn c (5 * E.ΔAC) η true)).onTime m)
    (stayed : ∀ q, m < q → q ≤ s → ∀ x ∈ (today S rho c (5 * E.ΔAC) η).voters q, ∀ i, m ≤ i + S.k →
        i ≤ m → i + 1 < q → x ∈ (run S rho hn c (5 * E.ΔAC) η true).upTo i 6) :
    ∀ x ∈ (today S rho c (5 * E.ΔAC) η).voters s,
      tip S rho hn v k₀ τ ≤ ⟨(today S rho c (5 * E.ΔAC) η).vote s x⟩ := by
  have hΔ := E.ΔAC_pos
  have hW : 4 * E.ΔAC ≤ 5 * E.ΔAC := by linarith
  have hV := textValid (hn := hn) hc
  have hf := engineFollows (hn := hn) (c := c) hc hW (.inr hη)
  have ha := assumed (hn := hn) (c := c) (η := η) hc hW
  have hq := trim_backed (nodesBacked (c := c) (W := 5 * E.ΔAC) (η := η) hc hF hW)
  have k2 := (params (E := E) S hn).two_le_k
  have c2 := (params (E := E) S hn).two_le_c
  have D := sure_start k2 c2 hV (trim_follows hf) (trim_assumed ha) hq fun s _ => few s
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  have runs := (Optimistic.quickNodesRun _ _ _ _ _ _ (trimmed S rho hn c (5 * E.ΔAC) η) _ _ _
    k2 c2 hV (trim_follows hf) (trim_assumed ha) hq).1
  have O : (Oc (trimmed S rho hn c (5 * E.ΔAC) η)).Outage S.k S.k m s :=
    ⟨fun i hi => trim_good (good i hi), trim_onTime last, ⟨h1, h2⟩, S.two_le_k,
      fun q a b x hx i i1 i2 i3 => .inl (stayed q a b x hx i i1 i2 i3)⟩
  exact D.votes_in_outage runs.toRuns O hm ((R.tip_early hc _).1 le_rfl).1

/-- **Whoever votes during the outage votes for what a ready user was shown before it.** -/
theorem voters_keep (hc : Faithful S rho on) (hF : NoneAlone S rho hn) {T b₀ b₁ : Time}
    (h : Outage (goldilocksSleepyAdvert S) rho T b₀ b₁) {u : V}
    (hu : rho.point.Ready (delays rho (goldilocksSleepyAdvert S).params.catchUp) u T) :
    ∃ _ : Ordered S rho hn, ∃ c, ∀ s, b₀ ≤ time E (4 * s + 1) → time E (4 * s) < b₁ →
      time E (4 * s) ≤ rho.horizon →
        ∀ x ∈ (today S rho c (5 * E.ΔAC) (delays rho (goldilocksSleepyAdvert S).params.η)).voters s,
          (⟨(outputAt S rho hn u ((Consensus.reads rho).endCut T)).root⟩ : Name S rho hn) ≤
            ⟨Today.vote S rho s x⟩ := by
  have o := ordered (hn := hn) hc
  have hΔ := E.ΔAC_pos
  have hk := S.two_le_k
  obtain ⟨η, eη⟩ : ∃ η, η = delays rho (goldilocksSleepyAdvert S).params.η := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ c, c = max (delays rho (goldilocksSleepyAdvert S).params.catchUp) (η - 1) :=
    ⟨_, rfl⟩
  refine ⟨o, c, ?_⟩
  rw [← eη]
  intro s hs₀ hs₁ hz x hx
  have hη2 : 22 * E.ΔAC ≤ η := by
    rw [eη]
    change _ ≤ ((8 * S.k + 6 : Nat) : Time) * E.ΔAC
    exact Int.mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 22 ≤ 8 * S.k + 6)) hΔ.le
  obtain ⟨⟨h0, hT, h01, -⟩, -, -, hK⟩ := id h
  change T + ((4 * S.k + 6 : Nat) : Time) * E.ΔAC ≤ b₀ at hT
  have hTz : T ≤ rho.horizon := by
    have h1 : time E (4 * s + 1) = time E (4 * s) + E.ΔAC := by
      unfold time
      push_cast
      ring
    push_cast at hT
    nlinarith [Int.mul_nonneg (Int.natCast_nonneg S.k) hΔ.le]
  have h19 : 0 ≤ delays rho (goldilocksSleepyAdvert S).params.catchUp :=
    Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le
  rcases lt_or_ge T (time E 4) with h4 | h4
  · have hIT : (Consensus.reads rho).endCut T ≤ rho.events.length := Nat.findGreatest_le _
    rw [show (⟨(outputAt S rho hn u ((Consensus.reads rho).endCut T)).root⟩ : Name S rho hn) = ⊥
      from Name.ext (early_root hc hIT
        (fun hf => hu.1 (rho.point.faultyAt_mono (cutTime_endCut_le S rho h0) hf))
          ((cutTime_endCut_le S rho h0).trans_lt h4))]
    exact bot_le
  obtain ⟨T₀, hT₀⟩ := exists_within (E := E) h0
  have h5 := time_lt (h4.trans_lt hT₀.2)
  obtain ⟨T₀, rfl⟩ : ∃ q, T₀ = q + 1 := ⟨T₀ - 1, by omega⟩
  have hT₁ : time E T₀ ≤ T := time_step (E := E) T₀ ▸ hT₀.1
  obtain ⟨i₀, R⟩ := asks_end (hn := hn) hc c (5 * E.ΔAC) η (by omega) hT₁ hT₀.2 hu catch_up hTz
  rw [outputAt_end hc h0 h19 hTz hu]
  obtain ⟨m, m1, m2, m3, good, last, stayed⟩ := outage_until (hn := hn) hc h eη ec hT₁ hs₀ hs₁ hz
  have few := fun s => few_reached (hn := hn) (c := c) (W := 5 * E.ΔAC) (η := η) hc (by linarith)
    (.inr (by linarith)) (fun t t1 t2 => by
      rw [watched_eq] at hK
      have := hK 0 le_rfl (eη ▸ (by linarith : (0 : Time) ≤ η)) t t1 t2
      dsimp only at this
      rw [sub_zero, max_eq_right t1] at this
      subst ec eη
      exact this) (someone (hn := hn) hc _ _ _) s (time_nonneg _)
  cases on with
  | false =>
    obtain ⟨_, H⟩ := based (hn := hn) (c := c) (W := 5 * E.ΔAC) (η := η) hc hF (by linarith)
      (.inr (by linarith))
    exact votes_off hc H few m1 R m2 m3 good last stayed x hx
  | true => exact votes_on hc hF (by linarith) few m1 R m2 m3 good last stayed x hx

/-- **During an outage a node that is honest and awake throughout votes only for the block in which
a user read a transaction before it, or for blocks that extend it**, for any quorum rule. `X` is
that block, `u` the user and `w` the voter. -/
theorem votes_keep_stable_any (hc : Faithful S rho on) (hF : NoneAlone S rho hn) {T b₀ b₁ : Time}
    (h : Outage (goldilocksSleepyAdvert S) rho T b₀ b₁) {u w : V}
    (hu : rho.point.Ready (delays rho (goldilocksSleepyAdvert S).params.catchUp) u T)
    (hw : ∀ t, rho.point.HonestAt w t ∧ E.awake w t = true) {x : Tx}
    (hx : x ∈ (reads rho).readAt .confirmed u T) :
    ∃ X ∈ ((simTraceAt S rho hn).state (rho.ownKey u)
        (cutMap S rho hn ((reads rho).endCut T))).fg.tree,
      X.root ≠ (S.params (pubOf E) hn).genesisRoot ∧ x ∈ decodeTxs X.input ∧
      ∀ k e, Compose.Growing.HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho) (rho.ownKey w) k e →
        b₀ ≤ (simTraceAt S rho hn).time k → (simTraceAt S rho hn).time k < b₁ →
          AC.VoteExtends ((simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho)) e.msg X := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have h0 : 0 ≤ T := h.1.1
  obtain ⟨o, c, keep⟩ := voters_keep (hn := hn) hc hF h hu
  have hI : (reads rho).endCut T ≤ rho.events.length := Nat.findGreatest_le _
  obtain ⟨est, b1, z1, hout⟩ := output_mem (hn := hn) hc hI (fun hf =>
    hu.1 (rho.point.faultyAt_mono (cutTime_endCut_le S rho h0) hf))
  have hhu := mem_honest S rho (fun hf =>
    hu.1 (rho.point.faultyAt_mono (cutTime_endCut_le S rho h0) hf))
  -- the block of the transaction
  change x ∈ (reads rho).read .confirmed u ((reads rho).endCut T) at hx
  rw [read_eq (hn := hn)] at hx
  obtain ⟨hd, hhd, hx⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hx)
  rw [est] at hhd hout
  obtain ⟨X, hX, hXo, hXg, rfl⟩ := mem_chainTo (reachable hc z1 b1 hhu) hout hhd
  refine ⟨X, hX, hXg, hx, fun k e hk hb₀ hb₁ => ?_⟩
  have hem : e.msg = ⟨rho.ownKey w, e.msg.slot, e.msg.head⟩ := by
    obtain ⟨hhon, ℓ, hcall, hemit⟩ := Compose.Growing.hVoteAt_iff.1 hk
    have h1 := (Compose.Growing.castAt_spec_at (simTraceAt_goldilocksRun S rho hn hv)
      (noCollRun_simTraceAt S rho hn hc.valid hc.digests) hhon ⟨hcall, hemit⟩).1
    rcases hm : e.msg with ⟨a, b, d⟩
    rw [hm] at h1
    exact congrArg (fun a => (⟨a, b, d⟩ : AC.Vote _)) h1
  let η := delays rho (goldilocksSleepyAdvert S).params.η
  obtain ⟨hvote, hrel, t0, t1, -, -⟩ := cast_facts S rho c (5 * E.ΔAC) η hn hv hc.digests hk hem
  have hsent := hrel
  rw [hvote] at hsent
  obtain ⟨hhon, ℓ, hcall, hemit⟩ := Compose.Growing.hVoteAt_iff.1 hk
  have hz := (call_up S rho hn hv ⟨_, Compose.projAC_callAt.1 hcall⟩).2.2
  -- the node is a voter of this slot
  have hmem : w ∈ (today S rho c (5 * E.ΔAC) η).voters e.msg.slot := by
    refine (World.mem_voters _).2 ⟨selected_watched S rho c (5 * E.ΔAC) η hn
      (((Obligations.Growing.voteK S rho).bindsSel_iff rho _).1
        (Obligations.Growing.voteK_bindsSel S rho) _ (rho.ownKey w) |>.1
          (simTraceAt_vote_member S rho hn hv (Obligations.Growing.voteK_bindsSel S rho) _ k e
            ⟨ℓ, hcall, hemit⟩)), ?_, ⟨_, t1, _, .inl rfl, hsent⟩,
            .inr fun t _ _ => (hw t).2⟩
    exact fun hf => (hw _).1 hf
  have hle := keep e.msg.slot (hb₀.trans t1) (t0.trans_lt hb₁) (t0.trans hz) w hmem
  rw [← hvote] at hle
  -- the block of the vote, which the node has
  obtain ⟨⟨Hd, hHd, hroot, -⟩, -⟩ := Compose.Growing.cast_head_fcRoot_at
    (simTraceAt_goldilocksRun S rho hn hv) (noCollRun_simTraceAt S rho hn hc.valid hc.digests) hhon
      ⟨hcall, hemit⟩
  rw [Compose.Growing.frame_of_projAC_at (simTraceAt_goldilocksRun S rho hn hv) hhon hcall] at hHd
  have hk0 := simTraceAt_time_nonneg S rho hn hc.valid k
  have hbe : ∀ i < k, (simTraceAt S rho hn).time i ≤ (simTraceAt S rho hn).time k :=
    fun i hi => simTraceAt_time_mono S rho hn hc.valid hi.le
  rw [show (⟨e.msg.head⟩ : Name S rho hn) = ⟨Hd.root⟩ from Name.ext hroot.symm] at hle
  obtain ⟨A, hA, eA, hAH⟩ := (below_iff hc hk0 hbe hhon hHd.1).1 hle
  have s1 : ((simTraceAt S rho hn).state (rho.ownKey u) (cutMap S rho hn
      ((reads rho).endCut T))).fg.tree ⊆ held S rho hn := fun B hB => ⟨_, _, _, z1, b1, hhu, hB⟩
  have s2 : ((simTraceAt S rho hn).state (rho.ownKey w) k).fg.tree ⊆ held S rho hn :=
    fun B hB => ⟨_, _, _, hk0, hbe, hhon, hB⟩
  obtain rfl := (coherent hc).1 (s2 hA) (s1 hout) eA
  exact ⟨Hd, s2 hHd.1, hroot, (hXo.mono s1).trans (hAH.mono s2)⟩

end Consensus.Layers.Slots.TodayRun

namespace Consensus.Layers.Slots

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open TodayRun

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}

/-- **During an outage a node that is honest and awake throughout votes only for the block in which
a user read a transaction before it, or for blocks that extend it.** `X` is that block, `u` the user
and `w` the voter. -/
theorem votes_keep_stable [S.Stock] (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (hd : ¬ rho.HashCollision) {T b₀ b₁ : Time}
    (h : Outage (goldilocksSleepyAdvert S) rho T b₀ b₁) {u w : V}
    (hu : rho.point.Ready (delays rho (goldilocksSleepyAdvert S).params.catchUp) u T)
    (hw : ∀ t, rho.point.HonestAt w t ∧ E.awake w t = true) {x : Tx}
    (hx : x ∈ (reads rho).readAt .confirmed u T) :
    ∃ X ∈ ((simTraceAt S rho hn).state (rho.ownKey u)
        (cutMap S rho hn ((reads rho).endCut T))).fg.tree,
      X.root ≠ (S.params (pubOf E) hn).genesisRoot ∧ x ∈ decodeTxs X.input ∧
      ∀ k e, Compose.Growing.HVoteAt (simTraceAt S rho hn) (honestKeysAt S rho) (rho.ownKey w) k e →
        b₀ ≤ (simTraceAt S rho hn).time k → (simTraceAt S rho hn).time k < b₁ →
          AC.VoteExtends ((simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho)) e.msg X :=
  have clean : Clean S rho S.optimistic :=
    { valid := hv.toStructuralValid
      signed := hv.unforged
      digests := hd
      quorum := inferInstance
      optimistic := rfl }
  votes_keep_stable_any clean.toFaithful (noneAlone_of_outage clean h) h hu hw hx

end Consensus.Layers.Slots

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.votes_keep_stable_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.votes_keep_stable_any

/-- info: 'Consensus.Layers.Slots.votes_keep_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.votes_keep_stable
end
