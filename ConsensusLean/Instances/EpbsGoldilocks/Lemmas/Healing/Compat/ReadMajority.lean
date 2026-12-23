module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

/-! # An honest regular read counts an honest majority of its participants

`HonestReadMajority` in a drained run. Each seat of slot `s`'s HEAD committee honest at the
horizon casts a slot-`s` HEAD; an honest regular read of slot `s` holds and supports it
(`regular_read_supports_honest_cast`), and holds no other ballot of that seat, since every held
ballot of an honest signer was emitted (`pool_ballot_emitted`) and honest seats emit once per
slot (`honestEmitsOnce_of_run`). Every participant is a seat (`seated_atCut`), and fewer than half
of the seats are faulty by the horizon (`seatHonestMajority_of_healthy`), so the honest seats are
more than half of the participants (stock: Goldilocks/Lemmas/Growing/Healing/Clean/
ResetSuppliers.lean, `honest_votes_carry_reset_at`). -/

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The honest seats are a strict majority of a tally's names.** Let a tally `q` that a node
records at event `i`, after `ts(s) + Δ`, hold only slot-`s` ballots that are pooled or one of a
pooled pair of their signer. If every horizon-honest seat casts and the tally holds and supports
each such cast (or holds two other ballots of its signer), then each of these seats holds exactly
one ballot in it: a horizon-honest signer emits once per slot. Every name is a seat, and fewer
than half of the seats are faulty by the horizon. -/
theorem honest_seats_majority (hv : (epbsSystem ep V).Valid r) {g : Time} (hHl : HealthyFor r g)
    {v : V} {i s : Nat} (hi : i < r.2.events.length) (hg : g ≤ 4 * r.1.ΔAC * s)
    (ht : 4 * r.1.ΔAC * s + r.1.ΔAC < r.2.cutTime (i + 1)) {q : Tally (Fintype.card V)}
    (counts : ∀ b ∈ q.heads.held, b.slot = s ∧
      ((∃ w, (b, w) ∈ (Reads.atCut r v (i + 1)).node.ac.heads) ∨
        ∃ b₁ b₂ : HeadVote (Fintype.card V), b₁ ≠ b₂ ∧ b₁.slot = b.slot ∧ b₂.slot = b.slot ∧
          b₁.signer = b.signer ∧ b₂.signer = b.signer ∧
          (∃ w, (b₁, w) ∈ (Reads.atCut r v (i + 1)).node.ac.heads) ∧
          ∃ w, (b₂, w) ∈ (Reads.atCut r v (i + 1)).node.ac.heads))
    (hcast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s)
    {P : HeadVote (Fintype.card V) → Prop}
    (hsup : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      (a ∈ q.heads.held ∧ a ∈ q.heads.support ∧ P a) ∨ ∃ a₁ ∈ q.heads.held, ∃ a₂ ∈ q.heads.held,
        a₁ ≠ a₂ ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      (r.2.sel (.c1 s)).card < 2 * H.card ∧
      ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
          (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧ P a ∧
          ∃ j < i, EmittedAt r a j := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcutH : r.2.cutTime (i + 1) ≤ r.2.horizon := (evtTime_bounds hv hi).2
  let H := (r.2.sel (.c1 s)).filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have seat : ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
      ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
        (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧ P a ∧ ∃ j < i, EmittedAt r a j := by
    intro k hkH
    obtain ⟨hkS, hkh⟩ := Finset.mem_filter.mp hkH
    obtain ⟨a, j, ha, hak, has⟩ := hcast k hkS hkh
    have pooled : ∀ c : HeadVote (Fintype.card V), c.signer = k → c.slot = s →
        ∀ w, (c, w) ∈ (Reads.atCut r v (i + 1)).node.ac.heads → c = a := by
      intro c hcs hcl w hw
      obtain ⟨j', -, he'⟩ := pool_ballot_emitted hv (i := i + 1) hi hw (by
        rw [hcs]; exact fun hf => hkh (r.2.point.faultyAt_mono hcutH hf))
      exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c a j' j he' ha
        (hcs.trans hak.symm) (hcl.trans has.symm)
    have uniq : ∀ a' ∈ q.heads.held, a'.signer = k → a' = a := by
      intro a' ha' hk'
      obtain ⟨hs', hc⟩ := counts a' ha'
      rcases hc with ⟨w, hw⟩ | ⟨b₁, b₂, h12, hs1', hs2', hg1, hg2, ⟨w₁, hw₁⟩, w₂, hw₂⟩
      · exact pooled a' hk' hs' w hw
      · exact absurd ((pooled b₁ (hg1.trans hk') (hs1'.trans hs') w₁ hw₁).trans
          (pooled b₂ (hg2.trans hk') (hs2'.trans hs') w₂ hw₂).symm) h12
    have hjlt : j < i := by
      by_contra hn
      have hjl := emittedAt_lt_length hv ha
      have h1 := cutTime_le hv (show i + 1 ≤ j + 1 by omega) (by omega)
      have h2 := (emittedAt_time hv ha).2
      rw [has] at h2
      linarith
    rcases hsup a j ha has (hak ▸ hkh) with ⟨hh, hsu, hP⟩ | ⟨a₁, h₁, a₂, h₂, h12, hs1', hs2'⟩
    · exact ⟨hkS, hkh, a, hh, hak, has, hsu, uniq, hP, j, hjlt, ha⟩
    · exact absurd ((uniq a₁ h₁ (hs1'.trans hak)).trans (uniq a₂ h₂ (hs2'.trans hak)).symm) h12
  have hsub : q.heads.participants ⊆ r.2.sel (.c1 s) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hbs, hc⟩ := counts b hb
    rcases hc with ⟨w, hw⟩ | ⟨b₁, -, -, hs1', -, hg1, -, ⟨w₁, hw₁⟩, -⟩
    · exact hbs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv v (i + 1))).2 _ hw
    · rw [← hg1, ← hbs, ← hs1']
      exact (Compat.seated_iff.mp (Compat.seated_atCut hv v (i + 1))).2 _ hw₁
  have hcard := Compat.headCommittee_card hv s
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact lt_min (Fintype.card_pos_iff.mpr ⟨v⟩) ep.headSeats_pos)
  have hSM := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hHl (s := s)
    (max_le (by linarith) (by positivity)) (by linarith)) hne
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := r.2.sel (.c1 s)) (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hle := Finset.card_le_card hsub
  refine ⟨H, fun k hk => ?_, ?_, ?_, seat⟩
  · obtain ⟨-, -, a, ha, hak, -⟩ := seat k hk
    exact Finset.mem_image.mpr ⟨a, ha, hak⟩
  · change q.heads.participants.card < 2 * ((r.2.sel (.c1 s)).filter
      fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon).card
    omega
  · change (r.2.sel (.c1 s)).card < 2 * ((r.2.sel (.c1 s)).filter
      fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon).card
    omega

/-- **The honest seats are a strict majority of an honest walk's views** (`honest_seats_majority`)
when the views hold and support every horizon-honest cast of their slot, with a frame block of its
target root. Every held name of the views counts in the walk's pool (`AC.views_held_counts`). -/
theorem voterView_majority_of_supports (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hHl : HealthyFor r g) {v : V} {i s : Nat} (hi : i < r.2.events.length)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v i) (hk : q.kind = .voter)
    (hs : q.slot = s) (hs1 : 1 ≤ s) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hcast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s)
    (hsup : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a ∈ q.heads.held ∧ a ∈ q.heads.support ∧ ∃ X ∈ q.frame.tree, X.root = a.target.root) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      (r.2.sel (.c1 s)).card < 2 * H.card ∧
      ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
          (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧
          (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧ ∃ j < i, EmittedAt r a j := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  -- the walk: of slot `s + 1`, at most at the event's time, its pool kept after the event
  obtain ⟨-, -, -, hqt, W, hV, -, hWU, -, -⟩ := voter_event hv v hq hk
  obtain ⟨hheads, hslq, -⟩ := AC.voterTally_iff.mp hV
  have hsl : (params (Reads.atCut r v i)).slot q.time = s + 1 := by omega
  have h0 : 0 ≤ q.time := by
    by_contra hn
    have h' : (params (Reads.atCut r v i)).slot q.time = 0 := by
      change Nat.findGreatest
        (fun x => (params (Reads.atCut r v i)).toParams.slotTime x ≤ q.time) q.time.toNat = 0
      rw [Int.toNat_eq_zero.mpr (le_of_lt (not_le.mp hn))]; rfl
    omega
  have hts : 4 * r.1.ΔAC * (s + 1 : Nat) ≤ q.time :=
    (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v i)) h0 ((s + 1 : Nat) : Int)).mpr
      (by rw [hsl])
  have hS4 : (4 * r.1.ΔAC * (s + 1 : Nat) : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    push_cast; ring
  have hqt' : 4 * r.1.ΔAC * s + 4 * r.1.ΔAC ≤ r.2.cutTime (i + 1) := by
    have h : q.time ≤ evtTime r i := hqt
    change _ ≤ evtTime r i
    linarith
  refine honest_seats_majority (v := v) hv hHl hi hg (by linarith) (fun b hb => ?_) hcast
    (fun a j ha has hh => Or.inl (hsup a j ha has hh))
  rw [hheads] at hb
  obtain ⟨hbs, hc⟩ := AC.views_held_counts hb
  refine ⟨by omega, ?_⟩
  rcases hc with hc | ⟨b₁, h₁, b₂, h₂, h12, hs1', hs2', hg1, hg2⟩
  · obtain ⟨⟨_, w⟩, hw, rfl⟩ := List.mem_map.mp hc
    exact Or.inl ⟨w, hWU _ hw⟩
  · obtain ⟨⟨_, w₁⟩, hw₁, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨⟨_, w₂⟩, hw₂, rfl⟩ := List.mem_map.mp h₂
    exact Or.inr ⟨_, _, h12, hs1', hs2', hg1, hg2, ⟨w₁, hWU _ hw₁⟩, w₂, hWU _ hw₂⟩

/-- **`HonestReadMajority` from the honest seats' casts** in a drained run: given that every
seat of slot `s`'s HEAD committee honest at the horizon emits a slot-`s` HEAD, whenever
`g ≤ ts(s-1)` and the freeze `ts(s) + 3Δ` is within `z`. -/
theorem honestReadMajority_of_casts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z)
    (hcast : ∀ s, 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z → ∀ k ∈ r.2.sel (.c1 s),
        r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s) :
    HonestReadMajority r g z := by
  refine honestReadMajority_iff.mpr fun v i q s hi hvh hq hk hs hs1 hg hdz hFB hShape => ?_
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hnet : NetService r g z := hD.reset.net
  have hss : (4 * r.1.ΔAC * (s - 1 : Nat) : Time) ≤ 4 * r.1.ΔAC * s :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s 1) (by linarith)
  have hgs : g ≤ 4 * r.1.ΔAC * s := hg.trans hss
  -- the read: at `ts(s) + 6Δ`, its held ballots pooled after the event
  obtain ⟨-, -, -, hqt, A, hR, -, hAU, -, -⟩ := regular_event hv v hq hk
  obtain ⟨htime, -, -, -, hheldP, -⟩ := AC.regTally_iff.mp hR
  rw [hs] at htime
  have hS6 : (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC : Time) =
      4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by push_cast; ring
  have hqt' : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ r.2.cutTime (i + 1) := by
    have h : q.time ≤ evtTime r i := hqt
    have h' : q.time = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := htime.trans hS6
    change _ ≤ evtTime r i
    linarith
  obtain ⟨H, hH, h, -, hseat⟩ := honest_seats_majority hv hD.healthy hi hgs (by linarith)
    (P := fun _ => True) (fun b hb => by
      obtain ⟨w, hw, hbs⟩ := hheldP b hb
      exact ⟨hbs.trans hs, Or.inl ⟨w, hAU _ hw⟩⟩) (hcast s hs1 hg hdz) (fun a j ha has _ => by
      obtain ⟨q₁, hq₁, he₁, hh₁⟩ := emittedAt_iff.mp ha
      rcases regular_read_supports_honest_cast hv hnc hnet hq₁ he₁ hh₁ has hgs hq hk hs hvh hdz
          (hFB a j ha has) (hShape a j ha has) with
        ⟨hh, hsu⟩ | ⟨a₁, h₁, a₂, h₂, h12, -, -, hs1', hs2', -, -⟩
      · exact Or.inl ⟨hh, hsu, trivial⟩
      · exact Or.inr ⟨a₁, h₁, a₂, h₂, h12, hs1', hs2'⟩)
  refine ⟨H, hH, h, fun k hk => ?_⟩
  obtain ⟨-, -, a, ha, hak, has, hsu, hu, -, j, hj, he⟩ := hseat k hk
  exact ⟨a, ha, hak, has, hsu, hu, j, hj.le, he⟩

/-- **`HonestViewMajorityH` from the honest seats' casts** in a drained run, from
the support of each horizon-honest cast in the walk's views (`voter_view_supports_honest_cast`). -/
theorem honestViewMajorityH_of_casts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z)
    (hcast : ∀ s, 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z → ∀ k ∈ r.2.sel (.c1 s),
        r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s) :
    HonestViewMajorityH r g z := by
  refine honestViewMajorityH_iff.mpr fun v i q s hi hvh hq hk hs hs1 hg hdz hFB hShape => ?_
  have hgs : g ≤ 4 * r.1.ΔAC * s := hg.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.sub_le s 1) (by linarith [r.1.ΔAC_pos]))
  exact voterView_majority_of_supports hv hD.healthy hi hq hk hs hs1 hgs (hcast s hs1 hg hdz)
    fun a j ha has hh => voter_view_supports_honest_cast hv hnc hD.reset.net ha hh hs1 has hgs hq
      hk hs hvh hdz (hFB a j ha has hh) (hShape a j ha has hh)

/-- **`HonestReadMajority` in a drained run**: `honestReadMajority_of_casts` with the honest
seats' casts from `honest_seat_casts` (Healthy's awake clause and `z ≤ horizon`). -/
theorem honestReadMajority_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z) : HonestReadMajority r g z :=
  honestReadMajority_of_casts hv hnc hD (honest_seat_casts hv hD.le_horizon hD.healthy.awake)

/-- **`HonestViewMajorityH` in a drained run**: the target premises at horizon-honest signers
only. -/
theorem honestViewMajorityH_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z) : HonestViewMajorityH r g z :=
  honestViewMajorityH_of_casts hv hnc hD (honest_seat_casts hv hD.le_horizon hD.healthy.awake)

end Consensus.EpbsGoldilocks

end
