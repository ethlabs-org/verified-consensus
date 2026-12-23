module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Read
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HealedMembers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Continuation.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Regimes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.Effective
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Sleepy
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealedSafetyConditional
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HealedSafetyConditional
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.RecordWriters
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.RecordGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LockKeepInterval
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Order
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LocksWF
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Record
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The continued reads after a hand-over

Ready-reader safety of the confirmed output from a time `t₀` through `b ≥ T`, after a hand-over
at `T`, from the seeded invariant (`SeededInvariant`, floors `rL`, `rO`, from `t₁ ≥ t_{r+k}`), with
`t₀ ≥ t₁ + 8Δ`. A ready
read is the reader's effective record: the block named by its record when its frame holds it,
else its finalized block `Σ.F`.

* `effective_record_on_healed_chain_at`: the effective record of a reader honest at a read point
  `t ∈ [t₁, b]` is `Σ.F` or below a result or optimistic selection of label `≥ rO`, written by a
  node honest at its cut, before the read (`SeededInvariant.record`), so it is on the healed chain:
  `Σ.F` is by the cache facts, and an origin of label `≥ rO` written before `b` is a family member.
* `seeded_records_compatible_at` (agreement): two such records are compatible, since the family
  members are pairwise compatible.
* `seeded_effective_record_mono_at` (monotonicity): one reader's effective record only extends
  between two read points from `t₀ ≥ t_{rO+1}` on. Every result or optimistic selection of the
  reader in between is written from `t_{rO+1}` on, so its label is `≥ rO` and it is a family
  member, compatible with the earlier record; so is every later `Σ.F`. The effective record
  survives such an interval (`effective_record_of_interval_at`): a candidate strictly below the
  record is refused by the record update's no-regression guard, and a compatible floor change
  keeps the record's block.
* `seeded_ready_read_record_at`: a ready read from `t_{r+k}` on is the effective record, through
  the head certificate at the read (`read_eq_record_of_current_votes_at`): the live locks and the
  record are on the healed chain; the record is viable and extended by the later votes, or a recent
  optimistic selection whose fast lock is still live, below the anchor.
* `seeded_stale_record_votes_at`: the later honest votes extend a record the reader wrote with a
  label `< rO`, which is below a member of label below the latest view's slot by the record cover at
  a read point a slot earlier (reads from `t₁ + 8Δ` on).
* `continued_safe_on_at`: `ReadySafeOn` from `t₀` through `b`.
* `continued_safe_engine_at`: the engine's confirmed output is `ReadySafe` with catch-up `c + 1`
  from `t₀ + 1`, from the trace form through the horizon; the read point's clock is at most one
  time unit behind its engine cut. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
variable {hold : Time}

variable {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g ΔF : Time}

/-- **The effective record is on the healed chain**: for a reader honest at a read point
`t ∈ [t₁, b]` that has called from `t_{rL−k−3}` on before it, its `Σ.F` is on the healed chain
by the cache facts, and an origin of label `≥ rO`
written before the read is a member of the family. -/
theorem effective_record_on_healed_chain_at {rL rO : Nat} {t₁ b : Time}
    (hinv : SeededInvariant tr H g rL rO t₁ b) {y : Fin sp.n} {n : Nat} {t : Time}
    (ht₁ : t₁ ≤ t) (htb : t ≤ b) (hy : y ∈ H t) (hrp : Regimes.ReadPoint tr n t)
    (hcall : ∃ c < n, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (rL - sp.k - 3 : Nat) ≤ tr.time c) :
    OnHealedChain tr H g rL rO
      ((AC.lookup (Node.frame (tr.state y n)) (tr.state y n).ac.latestConfirmed).getD
        (tr.state y n).fg.F) b := by
  rcases healedRecordCoverAt_iff.1 (hinv.record y n t ht₁ htb hy hrp) with h |
    ⟨x, q, s, C, CV, hx, -, hqt, hs, hC, hRC⟩
  · rw [h]
    exact (hinv.caches y n t ht₁ hrp.1 htb hy hcall).1
  · exact onHealedChain_iff.2 ⟨C, s, HealedOrigin.of_origin hs
      (originWithin_iff.2 ⟨x, q, CV, hx, hqt.trans htb, hC⟩), hRC⟩

/-- **Agreement of the effective records**: the effective records of two readers, each honest at
a read point in `[t₁, b]` and having called from `t_{rL−k−3}` on before it, are compatible
inside the blocks held while honest. -/
theorem seeded_records_compatible_at (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {rL rO : Nat} {t₁ b : Time}
    (hinv : SeededInvariant tr H g rL rO t₁ b) {y z : Fin sp.n} {i j : Nat} {t t' : Time}
    (ht₁ : t₁ ≤ t) (htb : t ≤ b) (hy : y ∈ H t) (hi : Regimes.ReadPoint tr i t)
    (hci : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (rL - sp.k - 3 : Nat) ≤ tr.time c)
    (ht₁' : t₁ ≤ t') (htb' : t' ≤ b) (hz : z ∈ H t') (hj : Regimes.ReadPoint tr j t')
    (hcj : ∃ c < j, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt z c ell ∧
      sp.ts (rL - sp.k - 3 : Nat) ≤ tr.time c) :
    Compatible (tr.HonestBlocksAt H)
      ((AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed).getD
        (tr.state y i).fg.F)
      ((AC.lookup (Node.frame (tr.state z j)) (tr.state z j).ac.latestConfirmed).getD
        (tr.state z j).fg.F) :=
  healed_sources_compatible_at hrun hnc hinv.origins_compatible
    (effective_record_on_healed_chain_at hinv ht₁ htb hy hi hci)
    (effective_record_on_healed_chain_at hinv ht₁' htb' hz hj hcj)

/-- A result or optimistic selection of label `s` is written in `[t_s, t_s + 6Δ]`: a result at
`t_s + 6Δ`, an optimistic selection in its slot `s` (`optimistic_time_at`). -/
private theorem origin_time_bounds (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {x : Fin sp.n} {q s : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hC : AC.ResultAt tr.projAC x q s C CV ∨ AC.OptimisticLockAt tr.projAC x q s C CV) :
    sp.ts s ≤ tr.time q ∧ tr.time q ≤ sp.ts s + 6 * sp.Δ := by
  have hΔ := sp.toParams.hΔ
  rcases hC with ⟨_, ⟨-, -, htq, -⟩, -⟩ | h
  · have htq : tr.time q = sp.ts s + 6 * sp.Δ := htq
    constructor <;> linarith
  · constructor <;> linarith [optimistic_time_at hrun h]

/-- `t_{s+2} = t_s + 8Δ`. -/
private theorem ts_add_two (s : Nat) : sp.ts (s + 2 : Nat) = sp.ts s + 8 * sp.Δ := by
  rw [AC.ts_succ, AC.ts_succ]
  ring

/-- A result or optimistic selection written at or after `t_{rO+1}` has label at least `rO`. -/
private theorem origin_label_ge (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {x : Fin sp.n} {q s rO : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hq : sp.ts (rO + 1 : Nat) ≤ tr.time q)
    (hC : AC.ResultAt tr.projAC x q s C CV ∨ AC.OptimisticLockAt tr.projAC x q s C CV) :
    rO ≤ s := by
  have := (AC.ts_lt_iff sp).1 (show sp.ts (rO + 1 : Nat) < sp.ts (s + 2 : Nat) by
    rw [ts_add_two]
    linarith [(origin_time_bounds hrun hC).2, sp.toParams.hΔ])
  omega

/-- **The effective record only extends** between two read points of one reader from
`t₀ ≥ t_{rO+1}` on, both in `[t₁, b]`. The reader's results and optimistic selections in between
are written from `t_{rO+1}` on, so their labels are `≥ rO` and they are family members; with
every later `Σ.F` they are compatible with the earlier record, which is on the healed chain, so
the effective record survives the interval. -/
theorem seeded_effective_record_mono_at
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {rL rO : Nat} {t₁ t₀ b : Time}
    (hinv : SeededInvariant tr H g rL rO t₁ b) (ht₁ : t₁ ≤ t₀)
    (hdt : sp.ts (rO + 1 : Nat) ≤ t₀) {y : Fin sp.n} {i j : Nat} {t t' : Time}
    (hi : Regimes.ReadPoint tr i t) (hj : Regimes.ReadPoint tr j t') (hij : i ≤ j)
    (htt : t ≤ t') (ht₀ : t₀ ≤ t) (ht'b : t' ≤ b) (hy : y ∈ H t) (hy' : y ∈ H t')
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (rL - sp.k - 3 : Nat) ≤ tr.time c) :
    Anc (tr.HonestBlocksAt H)
      ((AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed).getD
        (tr.state y i).fg.F)
      ((AC.lookup (Node.frame (tr.state y j)) (tr.state y j).ac.latestConfirmed).getD
        (tr.state y j).fg.F) := by
  have ht0' : (0 : Time) ≤ t' :=
    (ts_natCast_nonneg _).trans (hdt.trans (ht₀.trans htt))
  have hO := effective_record_on_healed_chain_at hinv (ht₁.trans ht₀) (htt.trans ht'b) hy hi
    hcall
  refine Obligations.Growing.effective_record_of_interval_at hrun hnc ht0' hj.1 hy' hij
    (Obligations.Growing.effectiveRecordInterval_of_candidates_before_at hrun hnc ht0' hj.1 hy'
      (fun q hiq hqj D s CV hD => ?_) (fun q hiq hqj => ?_)) .refl
  · have hqt' : tr.time q ≤ t' := hj.1 q hqj
    have hqi : sp.ts (rO + 1 : Nat) ≤ tr.time q :=
      hdt.trans (ht₀.trans (hi.2.trans (hrun.time_mono hiq)))
    exact hO.compatible hrun hnc hinv.origins_compatible
      (.of_origin (origin_label_ge hrun hqi hD)
        (originWithin_iff.2 ⟨y, q, CV, hrun.antitone hqt' hy', hqt'.trans ht'b, hD⟩))
  · have hq1 : ∀ k < q + 1, tr.time k ≤ t' := fun k hk => hj.1 k (by omega)
    exact healed_sources_compatible_at hrun hnc hinv.origins_compatible
      (hinv.caches y (q + 1) t' (ht₁.trans (ht₀.trans htt)) hq1 ht'b hy'
        (let ⟨c, hc, h⟩ := hcall; ⟨c, by omega, h⟩)).1 hO

/-- The latest view at a time `t ≥ t_m + 8Δ` is a natural label `L > m` with
`t_L + Δ ≤ t < t_L + 6Δ`. -/
private theorem latest_label_at {A : AC.ACState sp.n} {Φ : AC.Frm sp.n (List (FG.Att sp.n))}
    {t : Time} {m : Nat} (hm : sp.ts m + 8 * sp.Δ ≤ t) :
    ∃ L : Nat, (L : Int) = (AC.latestView sp A Φ t).2 ∧ m < L ∧
      sp.ts L + sp.Δ ≤ t ∧ t < sp.ts L + 6 * sp.Δ := by
  have hΔ := sp.toParams.hΔ
  have ht0 : 0 ≤ t := by linarith [ts_natCast_nonneg (sp := sp) m]
  obtain ⟨hlo, hhi⟩ := (AC.latestView_snd_eq_iff sp (A := A) (Φ := Φ) ht0).1 rfl
  have hmL := (AC.ts_lt_iff sp).1 (show sp.ts m < sp.ts (AC.latestView sp A Φ t).2 by linarith)
  obtain ⟨L, hL⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (AC.latestView sp A Φ t).2 by omega)
  rw [hL] at hlo hhi hmL ⊢
  exact ⟨L, rfl, by omega, by linarith, hhi⟩

/-- Ancestry inside the blocks held while honest, between two blocks of the frame of a node honest
at `t` before a cut `i` whose earlier cuts are at times `≤ t`, is ancestry in the frame. -/
private theorem frame_anc_of_held (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {i : Nat} {t : Time} (ht0 : 0 ≤ t)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) {X Y : AC.Blk sp.n (List (FG.Att sp.n))}
    (hX : X ∈ (Node.frame (tr.state y i)).tree) (hY : Y ∈ (Node.frame (tr.state y i)).tree)
    (h : Anc (tr.HonestBlocksAt H) X Y) : (Node.frame (tr.state y i)).Anc X Y :=
  ProtocolBlocks.Frame.anc_tree_of_anc_U (honestBlocksAt_coherent hrun hnc)
    (frameOK_at hrun ht0 hy hi) (fun _ hB => tree_held_at ht0 hy hi hB.1) hX h hY

/-- **A stale record is extended by the latest view's honest votes**: at a read point `(j, t)`
of a reader honest at `t ≤ b`, with `t_L + Δ ≤ t < t_L + 6Δ`, `t ≥ t₁ + 8Δ` and `t₁ ≥ t_{r+k}`, let
`R` be a record block above `F` that the reader wrote itself at cut `q < j`, as a result or
optimistic selection of a label `s < rO` (`rO = r + k − 1`), and kept since. Every vote of slot `L`
at a time `≤ t` of a node honest at it extends `R`.

The record cover at the earlier read point `t' = t_L − Δ ≥ t₁` (`SeededInvariant.record`), where
the record is still `R` and held, puts `R` below `Σ.F`, which is excluded, or below a member of
label `≥ rO` written by `t'`, so of label `< L`; the honest votes of slot `L` extend that member
(`SeededInvariant.vote_extends`). -/
private theorem seeded_stale_record_votes_at (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {r : Nat} {t₁ b : Time}
    (hinv : SeededInvariant tr H g r (r + sp.k - 1) t₁ b)
    {y : Fin sp.n} {j : Nat} {t : Time} (hrp : Regimes.ReadPoint tr j t)
    (hdt₁ : sp.ts (r + sp.k : Nat) ≤ t₁) (ht₁ : t₁ + 8 * sp.Δ ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
    {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : AC.lookup (Node.frame (tr.state y j)) (tr.state y j).ac.latestConfirmed = some R)
    (hRf : ¬ (Node.frame (tr.state y j)).Anc R (Node.frame (tr.state y j)).F)
    {q s : Nat} {CV : Set (Vote sp.n)} (hqj : q < j)
    (hrest : ∀ m, q < m → m ≤ j → (tr.state y m).ac.latestConfirmed = R.root)
    (hC : AC.ResultAt tr.projAC y q s R CV ∨ AC.OptimisticLockAt tr.projAC y q s R CV)
    (hs : s < r + sp.k - 1) {L : Nat} (hLt : sp.ts L + sp.Δ ≤ t) (hL6 : t < sp.ts L + 6 * sp.Δ)
    {z : Fin sp.n} {q' : Nat} {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H z q' e)
    (hq't : tr.time q' ≤ t) (hes : e.msg.slot = L) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg R := by
  classical
  have hΔ := sp.toParams.hΔ
  have ht0 : (0 : Time) ≤ t := by linarith [ts_natCast_nonneg (sp := sp) (r + sp.k)]
  -- the read point at `t' = t_L − Δ`, after the record's write
  have ht₁' : t₁ ≤ sp.ts L - sp.Δ := by linarith
  have ht't : sp.ts L - sp.Δ ≤ t := by linarith
  have hqt' : tr.time q < sp.ts L - sp.Δ := by
    have := (AC.ts_le_iff sp).2 (show ((s + 2 : Nat) : Int) ≤ (r + sp.k : Nat) by omega)
    rw [ts_add_two] at this
    linarith [(origin_time_bounds hrun hC).2]
  have hex : ∃ k, sp.ts L - sp.Δ ≤ tr.time k := ⟨j, ht't.trans hrp.2⟩
  have hnj := Nat.find_min' hex (ht't.trans hrp.2)
  have hqn : q < Nat.find hex := lt_of_not_ge fun h =>
    ((Nat.find_spec hex).trans (hrun.time_mono h)).not_gt hqt'
  have hcov := hinv.record y _ _ ht₁' (ht't.trans htb) (hrun.antitone ht't hy)
    ⟨fun k hk => (not_le.1 (Nat.find_min hex hk)).le, Nat.find_spec hex⟩
  rw [Obligations.Growing.record_lookup_of_later_at hrun hnc ht0 hrp.1 hy hnj
    ((hrest j hqj le_rfl).trans (hrest _ hqn hnj).symm) hR, Option.getD_some,
    healedRecordCoverAt_iff] at hcov
  rcases hcov with hRF | ⟨x, q₀, s₀, C, DV, hx, -, hq₀t, hs₀, hC₀, hRC⟩
  · exact absurd (frame_anc_of_held hrun hnc ht0 hrp.1 hy (AC.lookup_eq_some hR).1
      (frameOK_at hrun ht0 hy hrp.1).rooted.1 (hRF ▸ F_mono_at hrun ht0 hy hrp.1 hnj)) hRf
  · have hs₀L := (AC.ts_lt_iff sp).1
      (show sp.ts s₀ < sp.ts L by linarith [(origin_time_bounds hrun hC₀).1])
    exact healed_source_votes_at hinv.vote_extends (.of_origin hs₀
      (originWithin_iff.2 ⟨x, q₀, DV, hx, (hq₀t.trans ht't).trans htb, hC₀⟩)) hRC hv
      (hq't.trans htb) (by omega)

/-- **A ready read is the effective record after a hand-over.** At a read point `(j, t)` with
`t ∈ [t₁ + 8Δ, b]`, `t₁ ≥ t_{r+k}`, of a node ready at `t`, the confirmed read is the block named
by the record when the frame holds it, else `Σ.F`.

The latest view at `t` is a label `L ≥ r + k − 1` with `t_L + Δ ≤ t < t_L + 6Δ`; the reset's
windows from `ḡ` and the slot fault bound of the slot committee (`hKB`) give the head certificate
(`read_eq_record_of_current_votes_at`). The live lock blocks and the record's block are on the
healed chain (`SeededInvariant.locks`, `effective_record_on_healed_chain_at`), so the live locks
form a chain and every live candidate is compatible with the record. The record's block `R`, not
at or below `F` and not genesis (which is below `Σ.F`), has a last writer, the reader itself
(`last_record_writer_at`):
* a result, or an optimistic selection of a slot below `L`: viable (`SeededInvariant.viable`) and
  extended by the later honest votes, as a member of the family for a label `≥ rO`
  (`SeededInvariant.vote_extends`), else by `seeded_stale_record_votes_at`;
* an optimistic selection of a slot `≥ L`: its fast lock, of expiry at least its slot plus two,
  is kept to the read, since every call in between is at most one slot later and holds `R` as a
  candidate, so `R` is a live lock block, below the anchor. -/
theorem seeded_ready_read_record_at
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    (hseed : HandoverSeed tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {t₁ b : Time}
    (hsvc : Healing.Growing.ACResetService tr H g ΔF)
    {K : AC.CommitteeDict sp.n} (hK : CommitteeFacts tr H K) (hKB : CommitteeBoundsFrom tr H K r b)
    (hinv : SeededInvariant tr H g r (r + sp.k - 1) t₁ b)
    {y : Fin sp.n} {j : Nat} {t : Time} (hrp : Regimes.ReadPoint tr j t)
    (hdt₁ : sp.ts (r + sp.k : Nat) ≤ t₁) (ht₁₈ : t₁ + 8 * sp.Δ ≤ t) (htb : t ≤ b)
    (hready : Regimes.Growing.ReadyAt tr H (Regimes.catchUp sp) y t) :
    Regimes.readAfter tr y j t =
      (AC.lookup (Node.frame (tr.state y j)) (tr.state y j).ac.latestConfirmed).getD
        (tr.state y j).fg.F := by
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  have ht₁ : t₁ ≤ t := by linarith
  have hdt : sp.ts (r + sp.k : Nat) ≤ t := hdt₁.trans ht₁
  have hy := hready.1
  have ht0 : (0 : Time) ≤ t := (ts_natCast_nonneg _).trans hdt
  have hcallj := seeded_reader_called_at hrun hseed.toHandoverCore hy hdt hrp.2
  obtain ⟨L, hL, hrL, hLt, hL6⟩ := latest_label_at (A := (tr.state y j).ac)
    (Φ := Node.frame (tr.state y j)) ((add_le_add_left hdt₁ _).trans ht₁₈)
  have hga : AC.gbar g ≤ sp.ts L := by
    linarith [hseed.timing.2.2, (AC.ts_le_iff sp).2 (show (r : Int) ≤ L by omega)]
  obtain ⟨hw, hj⟩ := ready_awake_joined_at hrun ht0 hready
  have hrd : ∀ m ≤ j, ∀ k < m, tr.time k ≤ t := fun m hm k hk => hrp.1 k (by omega)
  have hΦm : ∀ m ≤ j, FrameOK (Node.frame (tr.state y m)) :=
    fun m hm => frameOK_at hrun ht0 hy (hrd m hm)
  have hΦ := hΦm j le_rfl
  have hcompΦ {X Y} (hX : X ∈ (Node.frame (tr.state y j)).tree)
      (hY : Y ∈ (Node.frame (tr.state y j)).tree) (hXc : OnHealedChain tr H g r (r + sp.k - 1) X b)
      (hYc : OnHealedChain tr H g r (r + sp.k - 1) Y b) :
      Compatible (Node.frame (tr.state y j)).tree X Y :=
    (healed_sources_compatible_at hrun hnc hinv.origins_compatible hXc hYc).imp
      (frame_anc_of_held hrun hnc ht0 hrp.1 hy hX hY)
      (frame_anc_of_held hrun hnc ht0 hrp.1 hy hY hX)
  have hlocks := hinv.locks y j t ht₁ hrp.1 htb hy
  have hlive : ∀ X ∈ AC.liveLockBlocks sp (tr.state y j).ac.locks (Node.frame (tr.state y j)) t,
      ∀ Y ∈ AC.liveLockBlocks sp (tr.state y j).ac.locks (Node.frame (tr.state y j)) t,
      Compatible (Node.frame (tr.state y j)).tree X Y := fun X hX Y hY =>
    hcompΦ hX.1 hY.1 (hlocks X hX) (hlocks Y hY)
  refine Obligations.Growing.read_eq_record_of_current_votes_at hrun hnc ht0 hy hrp hw hj
    (Healing.Growing.sync_window_at_reset_at hrun hsvc (AC.le_gbar g) ht0)
    (Healing.Growing.catch_window_at_gbar_at hrun hseed.catchRun ht0) hL hga (fun R hR => ?_) hK
    hLt (hKB.slotK L t (by omega) hLt htb hL6.le)
  have hRm := (AC.lookup_eq_some hR).1
  have hRc : OnHealedChain tr H g r (r + sp.k - 1) R b := by
    have h := effective_record_on_healed_chain_at hinv ht₁ htb hy hrp hcallj
    rwa [hR, Option.getD_some] at h
  constructor
  · rintro X (hX | rfl)
    · exact hcompΦ hX.1 hRm (hlocks X hX) hRc
    · exact hcompΦ hΦ.rooted.1 hRm (hinv.caches y j t ht₁ hrp.1 htb hy hcallj).1 hRc
  by_cases hRf : (Node.frame (tr.state y j)).Anc R (Node.frame (tr.state y j)).F
  · exact Or.inl (hRf.trans ((AC.anc_getAnchor hΦ hlive).2 _ (Or.inr rfl)))
  by_cases hgen : R.root = sp.genesisRoot
  · -- genesis is below `Σ.F`
    have hheld := tree_held_at ht0 hy hrp.1
    refine absurd (frame_anc_of_held hrun hnc ht0 hrp.1 hy hRm hΦ.rooted.1 ?_) hRf
    rw [honestAt_eq_genesis hrun (honestBlocksAt_coherent hrun hnc) (hheld hRm.1) hgen]
    exact (honestAt_genesis_anc hrun (hheld hΦ.rooted.1.1)).2
  obtain ⟨q, hqj, ell, hcall, hRq, hrest, hwriter⟩ :=
    Obligations.Growing.last_record_writer_at hrun hnc ht0 hrp.1 hy hR hgen
  have hqt : tr.time q ≤ t := hrp.1 q hqj
  have hyq : y ∈ H (tr.time q) := hrun.antitone hqt hy
  -- a writer of a label below `L`
  have hold : ∀ s CV, (AC.ResultAt tr.projAC y q s R CV ∨
      AC.OptimisticLockAt tr.projAC y q s R CV) → (s : Int) < L →
      R ∈ (Node.frame (tr.state y j)).viableTree (Node.frame (tr.state y j)).tree ∧
        ∀ z q e, HVoteAt tr H z q e → tr.time q ≤ t → e.msg.slot = L →
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg R := by
    refine fun s CV hC hsL => ⟨(hinv.viable y j t ht₁ hrp.1 htb hy hcallj R hRc hRm).resolve_left
      hRf, fun z q' e hv hq't hes => ?_⟩
    by_cases hs : r + sp.k - 1 ≤ s
    · exact hinv.vote_extends R s (.of_origin hs
        (originWithin_iff.2 ⟨y, q, CV, hyq, hqt.trans htb, hC⟩)) z q' e hv (hq't.trans htb)
        (by omega)
    · exact seeded_stale_record_votes_at hrun hnc hinv hrp hdt₁ ht₁₈ htb hy hR hRf hqj hrest hC
        (by omega) hLt hL6 hv hq't hes
  rcases hwriter with ⟨s, CV, hres⟩ | ⟨⟨CV, hop⟩, e, hlock⟩
  · obtain ⟨-, ⟨-, -, htime, -⟩, -⟩ := id hres
    exact Or.inr (hold s CV (Or.inl hres) (hL ▸ Obligations.result_label_lt_latest_of_time ht0
      ((show tr.time q = sp.ts s + 6 * sp.Δ from htime) ▸ hqt)))
  by_cases hsL : ((sp.slot (tr.time q) : Nat) : Int) < L
  · exact Or.inr (hold _ CV (Or.inr hop) hsL)
  -- an optimistic selection of a slot `≥ L`: its fast lock is still stored and live
  left
  set s := sp.slot (tr.time q) with hsdef
  have hframe : ∀ m, q ≤ m → m ≤ j → R ∈ (Node.frame (tr.state y m)).tree :=
    fun m hqm hmj => Obligations.Growing.writer_mem_frame_between_at hrun hnc ht0 hrp.1 hy
      hqm hmj (Compose.Growing.frame_of_projAC_at hrun hyq hcall ▸ hRq).1 hRm
  obtain ⟨c, hcq, hc⟩ := seeded_reader_called_at hrun hseed.toHandoverCore hyq
    ((AC.ts_le_iff_le_slot sp (hrun.time_nonneg q) _).2 (by omega)) le_rfl
  have hnorm : ∀ m, q ≤ m → m ≤ j → (Node.frame (tr.state y m)).viableAncestor R = R :=
    fun m hqm hmj => AC.viableAncestor_self (hΦm m hmj) (hframe m hqm hmj)
      (hinv.viable y m t ht₁ (hrd m hmj) htb hy ⟨c, by omega, hc⟩ R hRc (hframe m hqm hmj)).symm
  rw [Compose.Growing.frame_of_projAC_at hrun hyq hcall, hnorm q le_rfl hqj.le] at hlock
  have hst : ∀ m ≤ j, (tr.upTo t).state y m = tr.state y m :=
    fun m hm => Trace.upTo_state tr y (hrd m hm)
  have he : s + 2 ≤ e := by
    have h := Compose.locksWF_state (hrun.upTo ht0) (hnc.upTo t) hy (q + 1)
    rw [hst (q + 1) hqj] at h
    exact h.floor hlock
  have hslj : ∀ m < j, sp.slot (tr.time m) ≤ sp.slot t :=
    fun m hm => AC.slot_mono sp (hrun.time_nonneg m) (hrp.1 m hm)
  have htL : sp.slot t < L + 2 := by
    by_contra h
    have := (AC.ts_le_iff_le_slot sp ht0 ((L + 2 : Nat) : Int)).2 (by omega)
    rw [ts_add_two] at this
    linarith
  have hl : (⟨R.root, s, true, e⟩ : AC.Lock) ∈ (tr.state y j).ac.locks := by
    have h := Compose.lock_keep_interval_view (hrun.upTo ht0) hy hqj
      (by rw [hst (q + 1) hqj]; exact hlock) (B := R) rfl fun m hqm hmj => by
        have := hslj m hmj
        rw [hst m hmj.le]
        refine ⟨?_, hframe m (by omega) hmj.le, hnorm m (by omega) hmj.le,
          fun _ _ => Or.inl ?_⟩
        · change sp.slot (tr.time m) ≤ e
          omega
        · change ((sp.slot (tr.time m) : Nat) : Int) - 1 ≤ ((s : Nat) : Int)
          omega
    rwa [hst j le_rfl] at h
  refine Obligations.record_below_anchor_of_stored_live_lock hΦ hl hRm rfl ?_ ?_ hlive
  · change sp.slot t ≤ e
    omega
  · rw [hnorm j hqj.le le_rfl]
    exact .refl

/-- Readiness with a longer catch-up implies readiness with a shorter one. -/
private theorem readyAt_of_le {c c' : Time} (hcc : c' ≤ c) {y : Fin sp.n} {t : Time}
    (h : Regimes.Growing.ReadyAt tr H c y t) : Regimes.Growing.ReadyAt tr H c' y t :=
  ⟨h.1, fun τ hτ hτt => h.2 τ (le_trans (max_le_max le_rfl (by linarith)) hτ) hτt⟩

/-- **Ready-reader safety after a hand-over** from `t₀` through `b ≥ T`, for a catch-up
`c ≥ catchUp`: from the seeded invariant from `t₁ ≥ t_{r+k}`, with `t₀ ≥ t₁ + 8Δ`.
A ready read is the effective record (`seeded_ready_read_record_at`); two effective records are
compatible (`seeded_records_compatible_at`), and one reader's only extends
(`seeded_effective_record_mono_at`). -/
theorem continued_safe_on_at
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    (hseed : HandoverSeed tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {t₁ t₀ b : Time}
    (hsvc : Healing.Growing.ACResetService tr H g ΔF)
    {K : AC.CommitteeDict sp.n} (hK : CommitteeFacts tr H K) (hKB : CommitteeBoundsFrom tr H K r b)
    (hinv : SeededInvariant tr H g r (r + sp.k - 1) t₁ b)
    (hdt₁ : sp.ts (r + sp.k : Nat) ≤ t₁) (ht₁₈ : t₁ + 8 * sp.Δ ≤ t₀) {c : Time}
    (hc : Regimes.catchUp sp ≤ c) :
    Regimes.Growing.ReadySafeOn tr H c t₀ b := by
  have ht₁ : t₁ ≤ t₀ := by linarith [sp.toParams.hΔ]
  have hdt' : sp.ts (r + sp.k - 1 + 1 : Nat) ≤ t₀ := by
    have hk := sp.two_le_k
    rw [show r + sp.k - 1 + 1 = r + sp.k by omega]
    exact hdt₁.trans ht₁
  have hread : ∀ {y j t}, Regimes.ReadPoint tr j t → t₀ ≤ t → t ≤ b →
      Regimes.Growing.ReadyAt tr H c y t → Regimes.readAfter tr y j t =
        (AC.lookup (Node.frame (tr.state y j)) (tr.state y j).ac.latestConfirmed).getD
          (tr.state y j).fg.F := fun hrp ht htb hready =>
    seeded_ready_read_record_at hrun hnc hseed hsvc hK hKB hinv hrp hdt₁ (ht₁₈.trans ht) htb
      (readyAt_of_le hc hready)
  have hcall {y j t} (hrp : Regimes.ReadPoint tr j t) (ht : t₀ ≤ t) (hy : y ∈ H t) :=
    seeded_reader_called_at hrun hseed.toHandoverCore hy (hdt₁.trans (ht₁.trans ht)) hrp.2
  refine ⟨fun y z i j t t' hi hj _ _ ht htb ht' htb' hy hz => ?_,
    fun y i j t t' hi hj _ _ hij htt ht htb hy hy' => ?_⟩
  · rw [hread hi ht htb hy, hread hj ht' htb' hz]
    exact seeded_records_compatible_at hrun hnc hinv (ht₁.trans ht) htb hy.1 hi (hcall hi ht hy.1)
      (ht₁.trans ht') htb' hz.1 hj (hcall hj ht' hz.1)
  · rw [hread hi ht (htt.trans htb) hy, hread hj (ht.trans htt) htb hy']
    exact seeded_effective_record_mono_at hrun hnc hinv ht₁ hdt' hi hj hij htt ht htb hy.1 hy'.1
      (hcall hi ht hy.1)

end Consensus.Goldilocks.Compose.Growing

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation
open Blocks Shape Node
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **The engine reads from the trace's ready-reader safety.** If the canonical trace is
`ReadySafeOn` with catch-up `c ≥ 0` from `t₀` through the horizon, the engine's confirmed output is
`ReadySafe` with catch-up `c + 1` from `t₀ + 1`: an engine reader ready at a cut from `t₀ + 1` is
read at the read point of its last own event (`engine_read_point`), whose clock is at most one time
unit behind the cut (`stored_now_ge_cutTime_sub_one`), and ancestry of the reads inside the blocks
held while honest is a prefix of their confirmed chains (`read_prefix`). -/
theorem continued_safe_engine_at (hv : rho.ExecutionValid)
    (hnc : Compose.NoCollRun (digestOf S rho)
      (simTraceAt S rho hn)) {c t₀ : Time}
        (hc : 0 ≤ c)
    (hsafe : Regimes.Growing.ReadySafeOn (simTraceAt S rho hn)
        (honestKeysAt S rho) c t₀
      rho.horizon) :
    (chainTrace rho).ReadySafe (c + 1) .confirmed (t₀ + 1) := by
  have hlag : ∀ v i, (chainTrace rho).InCuts (t₀ + 1) i →
      rho.point.Ready (c + 1) v (rho.cutTime i) →
        t₀ ≤ (stateAt S rho hn v i).now := by
    intro v i hi hr
    have := stored_now_ge_cutTime_sub_one S rho hn hv hi.1 hc hr
    have h2 : t₀ + 1 ≤ rho.cutTime i := hi.2
    linarith
  constructor
  · intro u v i j hi hj hu hv'
    obtain ⟨hrp, h0, hh, hra, hread⟩ :=
      engine_read_point S rho hn hv hc hi.1 hu
    obtain ⟨hrp', h0', hh', hra', hread'⟩ :=
      engine_read_point S rho hn hv hc hj.1 hv'
    rw [hread, hread']
    rcases hsafe.agree _ _ _ _ _ _ hrp hrp' (cutMap_boundary S rho hn _ _)
        (cutMap_boundary S rho hn _ _)
        (hlag _ _ hi hu) hh (hlag _ _ hj hv') hh' hra hra'
        with
      hc | hc
    · exact Or.inl
        (read_prefix S rho hn hv hnc h0 hrp.1 hra.1 h0' hrp'.1 hra'.1 hc)
    · exact Or.inr
        (read_prefix S rho hn hv hnc h0' hrp'.1 hra'.1 h0 hrp.1 hra.1 hc)
  · intro v i j hi hij hj hvi hvj
    obtain ⟨hrp, h0, -, hra, hread⟩ :=
      engine_read_point S rho hn hv hc hi.1 hvi
    obtain ⟨hrp', h0', hh', hra', hread'⟩ :=
      engine_read_point S rho hn hv hc hj.1 hvj
    rw [hread, hread']
    exact read_prefix S rho hn hv hnc h0 hrp.1 hra.1 h0' hrp'.1 hra'.1
      (hsafe.mono _ _ _ _ _ hrp hrp' (cutMap_boundary S rho hn _ _)
        (cutMap_boundary S rho hn _ _)
        (cutMap_mono S rho hn
          (lastOwn_mono S rho v hij))
        (now_mono S rho hn hv v hij) (hlag _ _ hi hvi) hh' hra hra')

end Consensus.Goldilocks.Obligations.Growing

end
