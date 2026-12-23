module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Frontier
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HealedMembers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Continuation.Record
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Continuation.SeedHeld
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LocksWF
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The seeded invariant after a hand-over

The fields of `SleepyInvariantUpTo` relative to the healed family at the floors `(rL, rO)`, for
the states read at times `t ∈ [t₁, b]`:

* `origins_compatible`, `vote_extends`: the healed frontier at every label (`healed_frontier_at`);
* `record`: the record at a read point is `Σ.F` or below an origin of label `≥ rO` written before
  the read (`HealedRecordCoverAt`);
* `caches`: the finalized root `F` is on the healed chain (ancestor form) and compatible with every
  member held in the frame;
* `locks`: every live lock block is on the healed chain, below its holder's own lock write, whose
  label is `≥ rL` after the drain (`lock_write_at`, `drain_live_locks`);
* `sources`: every FG source from `t₁` on is on the healed chain, below the lock write of the live
  fast lock it is the viable ancestor of;
* `viable`: S3 at full reads for every block on the healed chain;
* `seedHeld`: the reset seed is in the frame of every honest call from `t_{rL−k−3}` through `b`
  whose `Σ.F` it extends.

`caches` and `viable` are read at states whose node has called from `t_{rL−k−3}` on before the
read: a stale state from before the reset need not hold the reset seed, and its pre-reset `Σ.J`
is then not compared with the family. A reader honest at a read point from `t_{r+k}` on, or at a
vote cut after the split slot, has such a call (`seeded_reader_called_at`).

`seeded_invariant_of_cover_at` assembles them from the seed, record cover, reset service, counts
through `b ≥ T` and conviction below a third, with `t₁` the later of the cover start and
the drain `t_{r+k}`. Every field is proved: the record cover after `T` (`Continuation/Record`), the
held seed after `T` (`Continuation/SeedHeld`), and the cache facts and the full-read viability
(`Healing/Frontier/Rows`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
variable {hold : Time}

variable {cm : Time → Finset (Fin sp.n)} {βK : ℚ}

/-- **The seeded invariant through `b`**: the `SleepyInvariantUpTo` fields relative to the healed
family at the floors `rL`, `rO`, for the states read at times `t ∈ [t₁, b]`. -/
structure SeededInvariant (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (g : Time)
    (rL rO : Nat) (t₁ b : Time) : Prop where
  /-- S1: any two members of the healed family within `b` are compatible. -/
  origins_compatible : ∀ C s C' s', HealedOrigin tr H g rL rO C s b →
    HealedOrigin tr H g rL rO C' s' b → Compatible (tr.HonestBlocksAt H) C C'
  /-- S2: every honest vote at a time `≤ b` of a slot after a member's label extends it. -/
  vote_extends : ∀ C s, HealedOrigin tr H g rL rO C s b → ∀ y i e, HVoteAt tr H y i e →
    tr.time i ≤ b → s < e.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e.msg C
  /-- The record of a reader honest at a read point `t ∈ [t₁, b]` is its `Σ.F` or below an origin
  of label `≥ rO` written before the read. -/
  record : ∀ y i t, t₁ ≤ t → t ≤ b → y ∈ H t → Regimes.ReadPoint tr i t →
    HealedRecordCoverAt tr H rO y i t
      ((AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed).getD
        (tr.state y i).fg.F)
  /-- The finalized root `F` is on the healed chain and compatible with every member held in
  the frame (state read at `t ∈ [t₁, b]`, of a node that has called from `t_{rL−k−3}` on
  before the read). -/
  caches : ∀ y i t, t₁ ≤ t → (∀ k < i, tr.time k ≤ t) → t ≤ b → y ∈ H t →
    (∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (rL - sp.k - 3 : Nat) ≤ tr.time c) →
    OnHealedChain tr H g rL rO (tr.state y i).fg.F b ∧
      ∀ C s, HealedOrigin tr H g rL rO C s b → C ∈ (Node.frame (tr.state y i)).tree →
        Compatible (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F C
  /-- Every live lock block is on the healed chain (state read at `t ∈ [t₁, b]`). -/
  locks : ∀ y i t, t₁ ≤ t → (∀ k < i, tr.time k ≤ t) → t ≤ b → y ∈ H t →
    ∀ L ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks (Node.frame (tr.state y i)) t,
      OnHealedChain tr H g rL rO L b
  /-- Every FG source of a node honest at its cut, at a time in `[t₁, b]`, is on the healed
  chain. -/
  sources : ∀ y i ℓ C, y ∈ H (tr.time i) → t₁ ≤ tr.time i → tr.time i ≤ b →
    AC.ToFGAt tr.projAC y i ℓ C → OnHealedChain tr H g rL rO C b
  /-- S3 (full reads): a block on the healed chain held in the frame (state read at
  `t ∈ [t₁, b]`, of a node that has called from `t_{rL−k−3}` on before the read) is at or below
  `F` or in the full viable tree. -/
  viable : ∀ y i t, t₁ ≤ t → (∀ k < i, tr.time k ≤ t) → t ≤ b → y ∈ H t →
    (∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (rL - sp.k - 3 : Nat) ≤ tr.time c) →
    ∀ C, OnHealedChain tr H g rL rO C b → C ∈ (Node.frame (tr.state y i)).tree →
      (Node.frame (tr.state y i)).Anc C (Node.frame (tr.state y i)).F ∨
        C ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree
  /-- The reset seed: a high origin written by `b`, in the frame of every honest call at a time in
  `[t_{rL−k−3}, b]` whose `Σ.F` it extends. -/
  seedHeld : ∃ x i j B, Healing.Growing.HighOrigin tr H g x i j B ∧ tr.time i ≤ b ∧
    ∀ y c (ell : ACLabel (goldilocksNode sp)), y ∈ H (tr.time c) →
      tr.projAC.CallAt y c ell → sp.ts (rL - sp.k - 3 : Nat) ≤ tr.time c → tr.time c ≤ b →
      Anc (tr.HonestBlocksAt H) ell.frame.F B → B ∈ ell.frame.tree

variable {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g ΔF : Time}

/-! ### Locks: through the holder's lock write, after the drain -/

/-- The drain of the seed's reset is at `t_{r+k}`. -/
private theorem HandoverSeed.drainTime_eq {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverSeed tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) :
    ∃ a, r = Healing.cleanLabel sp a + sp.k + 2 ∧
      Healing.drainTime sp a = sp.ts (r + sp.k : Nat) := by
  obtain ⟨a, _, -, hr⟩ := hseed.reset
  refine ⟨a, hr, ?_⟩
  rw [Healing.drainTime_eq, hr, Healing.cleanLabel_eq]
  congr 2
  omega

/-- **Live locks from the drain on are on the healed chain**: a live lock block of a node honest
at `t ≥ t_{r+k}` is the viable ancestor of a stored lock block, which is below its holder's own
lock write of the lock's slot (`lock_write_at`); after the drain that slot is `≥ r`
(`drain_live_locks`), so the write is a member. -/
theorem seeded_locks_at
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {T : Time} {r σ : Nat} {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverSeed tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
    {y : Fin sp.n} {i : Nat} {t : Time} (hdt : sp.ts (r + sp.k : Nat) ≤ t)
    (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t) :
    ∀ L ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks (Node.frame (tr.state y i)) t,
      OnHealedChain tr H g r (r + sp.k - 1) L b := by
  obtain ⟨a, hr, hdrain⟩ := hseed.drainTime_eq
  have ht0 : 0 ≤ t := (ts_natCast_nonneg _).trans hdt
  have hU := honestBlocksAt_coherent hrun hnc
  have hwf := Compose.locksWF_state (hrun.upTo ht0) (hnc.upTo _) hy i
  rw [Trace.upTo_state tr y hi] at hwf
  have hΦ := frameOK_at hrun ht0 hy hi
  have hheld := tree_held_at ht0 hy hi
  have hΦU : (Node.frame (tr.state y i)).tree ⊆ tr.HonestBlocksAt H := fun X hX => hheld hX.1
  rintro L ⟨hL, l, hlm, hlL⟩
  have hlab := hr ▸ Healing.drain_live_locks (a := a) hwf (hdrain ▸ hdt) l hlm
  obtain ⟨l₀, hl₀, B₀, hB₀, hB₀r, -, rfl⟩ := hlm
  obtain rfl : L = (Node.frame (tr.state y i)).viableAncestor B₀ :=
    hΦ.coherent.1 hL (AC.viableAncestor_anc hΦ hB₀).1 hlL.symm
  obtain ⟨L₀, hL₀, hL₀r, D, hD, hL₀D⟩ := lock_write_at hrun hnc ht0 hi hy l₀ hl₀
  obtain rfl : B₀ = L₀ := hU.1 (hΦU hB₀) (hheld hL₀) (hB₀r.trans hL₀r.symm)
  exact onHealedChain_iff.2 ⟨D, l₀.slot, .of_lock hlab (hD.mono htb),
    ((AC.anc_viableAncestor _ B₀).mono hΦU).trans hL₀D⟩

/-! ### The seeded invariant -/

/-- **The seeded invariant through `b` from a cover start `t_c`**: from the hand-over seed, the
reset service and the slot counts from `r` through `b ≥ T`, conviction below a third, and the record
cover through `T` from `t_c` on, the seeded invariant at the floors `(r, r + k − 1)` holds from
`t₁ = max t_c t_{r+k}`. The frontier is `healed_frontier_at`; locks and sources go through the
holder's lock write (`seeded_locks_at`, `deep_source_on_healed_chain_at`). -/
theorem seeded_invariant_of_cover_at
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverSeed tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
      (hTb : T ≤ b)
    (hsvc : Healing.Growing.ACResetService tr H g ΔF) (hfail : FaultyFail tr H b)
    (hagree : CertsAgree tr H b) {tc : Time}
    (hcov : ∀ y n t, tc ≤ t → t ≤ T → y ∈ H t → Regimes.ReadPoint tr n t →
      HealedRecordCoverAt tr H (r + sp.k - 1) y n t
        ((AC.lookup (Node.frame (tr.state y n)) (tr.state y n).ac.latestConfirmed).getD
          (tr.state y n).fg.F))
    {K : AC.CommitteeDict sp.n} (hK : CommitteeFacts tr H K)
    (hKB : CommitteeBoundsFrom tr H K r b) :
    SeededInvariant tr H g r (r + sp.k - 1) (max tc (sp.ts (r + sp.k : Nat))) b := by
  have hdt : sp.ts (r + sp.k : Nat) ≤ max tc (sp.ts (r + sp.k : Nat)) := le_max_right _ _
  have h0 {t : Time} (ht : max tc (sp.ts (r + sp.k : Nat)) ≤ t) : 0 ≤ t :=
    (ts_natCast_nonneg _).trans (hdt.trans ht)
  have hF := healed_frontier_at hrun hnc hseed.toHandoverCore hTb hsvc hfail hagree hK hKB
  have hS1 C s C' s' (h : HealedOrigin tr H g r (r + sp.k - 1) C s b)
      (h' : HealedOrigin tr H g r (r + sp.k - 1) C' s' b) :=
    healedOriginsBelow_iff.1 (hF (max s s' + 1)).1 C s C' s' (by omega) (by omega) h h'
  have hcaches y i t (ht : max tc (sp.ts (r + sp.k : Nat)) ≤ t) (hi : ∀ k < i, tr.time k ≤ t) :=
    seeded_caches_of (y := y) hrun hnc hseed.toHandoverCore hfail hagree hTb hS1 (h0 ht) hi
  exact {
    origins_compatible := hS1
    vote_extends := fun C s hC y i e he hib hs =>
      healedVotesBelow_iff.1 (hF e.msg.slot).2 C s hC y i e he hib hs le_rfl
    record := seeded_record_cover_at hrun hnc hseed hTb hsvc hdt
      fun y n t ht => hcov y n t ((le_max_left _ _).trans ht)
    caches := hcaches
    locks := fun y i t ht hi htb hy => seeded_locks_at hrun hnc hseed (hdt.trans ht) hi htb hy
    sources := fun y i ℓ C hy hi hib h => by
      have hfinal := (hcaches y i _ hi (fun _ hk => hrun.time_mono hk.le) hib hy
        (seeded_reader_called_at hrun hseed.toHandoverCore hy (hdt.trans hi) le_rfl)).1
      obtain ⟨a, rfl, hdrain⟩ := hseed.drainTime_eq
      exact deep_source_on_healed_chain_at hrun hnc hy (hdrain ▸ hdt.trans hi) hib hfinal h
    viable := fun y i t ht hi htb hy hcall C hC hCt => seeded_viable_of hrun hnc
      hseed.toHandoverCore hfail hagree hTb hS1 (h0 ht) hi htb hy hcall hC hCt
    seedHeld := seed_held_through_at hrun hnc hseed.toHandoverCore hTb }

end Consensus.Goldilocks.Compose.Growing

end
