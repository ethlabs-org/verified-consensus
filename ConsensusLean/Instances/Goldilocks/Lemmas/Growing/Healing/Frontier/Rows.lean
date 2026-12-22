module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Cache
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Seed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighRowMember
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SeededWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HandoverStock
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SeedCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHighRow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Accountable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.VoteFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.RowSources
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.RowService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.LeftEntry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteRoots
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SeedCall
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LocksWF
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Finality
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Quorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.StoreCache
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee

public section

/-! # The honest rows of a reader after a hand-over

After a hand-over the trees of honest readers still hold FG rows signed before the reset, whose
sources sit on branches that the healed family does not compare. The rows that matter are the
**high** ones, naming an entry of height `≥ H_z + 1`. Each has an honest source below a member of
the healed family written by an honest writer before the signing: before `T` the reset cluster puts
the named entry on the chain of a high origin of the signer (`high_row_source_at`); after `T`,
past the drain, a live lock supplies its write of a label `≥ r`, or a finalized fallback supplies
an earlier quorum row and the induction supplies its writer (`signed_row_lock_member_before_at`).
The signer is honest at the signing and may turn faulty later. For a **low** reader (`h_j ≤ H_z`),
finalized ancestry puts `F` below the reset seed `S`, held from the seed-time call onward.
For a **high** reader, the row
for `J` puts `F` below a healed member. The full and frozen reads use the same viability proof:
above `F`, find a descendant at height `≥ h_max`, or one extending `J` when `h_max ≤ h_j + 1`.

* `sleepyServiceFrom_of_reset`: the reset service with the catch-up is the sleepy service from `ḡ`.
* `seeded_reader_called_at`: a reader honest at `t ≥ t_{r+k}`, read at or before cut `i` with
  `t ≤ time i`, has an AC call before `i` at or after `t_{r−k−3}`.
* `rowsCovered_of`: the entries that the high rows of a reader name are below members
  (`RowsCovered`); `high_justification_member` and `high_crossing_member` are its two uses.
* `seeded_caches_of`, `seeded_viable_of`: the cache facts and the full-read viability of the seeded
  invariant, for a reader with such a call.
* `seeded_vote_frame_of`: the frozen witness at a vote after the split slot. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
variable {hold : Time}

variable {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g ΔF : Time}

/-! ### The service after GST -/

/-- **The catch-up at the node**: a block accepted before `ḡ` by a node honest then is accepted,
before `ḡ + κ`, by a node honest at a call from `ḡ + κ` on whose `Σ.F` it extends. -/
private theorem catch_old_at (hrun : Growing.GoldilocksRun proposer dg H tr ini) {κ : Time}
    (hc : Healing.Growing.CatchRun tr H g κ) {x : Fin sp.n} {i : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hx : x ∈ H (tr.time i)) (hB : tr.AcceptAt x i B)
    (hi : tr.time i < AC.gbar g) {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    (hj : AC.gbar g + κ ≤ tr.time j) (hF : Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F B) :
    ∃ k < j, tr.AcceptAt y k B ∧ tr.time k < AC.gbar g + κ := by
  exact Consensus.Goldilocks.Growing.LocalRun.fgCatchAt hrun.toLocalRun hc hx hB hi hy hj hF

/-- **The reset service with the catch-up is the sleepy service from `ḡ`**: sends and acceptances
from `ḡ ≥ g` are served with the deadline from their own time (`ACResetService.ac_service_at`,
`ACResetService.relay`); a block accepted before `ḡ` is caught up before `ḡ + κ` (`CatchRun`), at
the node and, through the AC block call that follows each acceptance, at its AC projection. -/
theorem sleepyServiceFrom_of_reset (hrun : Growing.GoldilocksRun proposer dg H tr ini) {κ b : Time}
    (hsvc : Healing.Growing.ACResetService tr H g ΔF) (hc : Healing.Growing.CatchRun tr H g κ)
    (hκ : 0 ≤ κ) : SleepyServiceFrom tr H ΔF (AC.gbar g) κ b := by
  have hac := hsvc.ac_service_at hrun (lo := AC.gbar g) (hi := b) (AC.le_gbar g)
  refine ⟨hsvc.deltaF, hκ, hac.message, hac.relay, ?_, ?_, ?_⟩
  · intro x i B hx hB hai y j hy hj _ hdl hF
    have he : max (tr.time i) g = tr.time i := max_eq_left ((AC.le_gbar g).trans hai)
    have h := hsvc.relay x i B hx hB ((AC.le_gbar g).trans hai) y j hy hj (by rw [he]; exact hdl)
      hF
    rwa [he] at h
  · intro x i B hx hB hi y j hy _ hj hF
    exact catch_old_at hrun hc hx hB hi hy hj hF
  · intro x i B hx hB hi y j ℓ hy hcj hj hF
    obtain ⟨k, _, hk, hkt⟩ := Consensus.Goldilocks.Growing.LocalRun.acCatchAt
      hrun.toLocalRun hc hx hB hi hy hcj hj hF
    exact ⟨k, lt_of_not_ge (fun h => (not_le_of_gt hkt) (hj.trans (hrun.time_mono h))), hk, hkt⟩

/-! ### Timing -/

/-- `t_{s+j} = t_s + 4jΔ`. -/
private theorem ts_add (s j : Nat) : sp.ts (s + j : Nat) = sp.ts s + 4 * sp.Δ * j := by
  simp only [ACParams.ts]; push_cast; ring

/-- A fast lock of label `l` is written at a time in `[t_l, t_l + 6Δ]`. -/
private theorem fastLockAt_time (hrun : Growing.GoldilocksRun proposer dg H tr ini) {x : Fin sp.n}
    {i l : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (h : AC.FastLockAt tr.projAC x i l C CV) :
    sp.ts l ≤ tr.time i ∧ tr.time i ≤ sp.ts l + 6 * sp.Δ := by
  have hΔ := sp.toParams.hΔ
  rcases h with ⟨ℓ, C', hu, -⟩ | ⟨ℓ, A, -, hsl, -⟩
  · have ht : tr.time i = sp.ts l + 6 * sp.Δ := hu.2.2.1
    exact ⟨by linarith, ht.le⟩
  · change sp.slot (tr.time i) = l at hsl
    have h1 := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) (l : Int)).2 (by omega)
    have h2 : tr.time i < sp.ts (l + 1 : Nat) := lt_of_not_ge fun hge => by
      have := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).1 hge
      push_cast at this
      omega
    rw [ts_add] at h2
    push_cast at h2
    exact ⟨h1, by linarith⟩

/-- An honest vote of slot `m` is cast in `[t_m, t_{m+1})`. -/
private theorem vote_time (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {i : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H y i e) :
    sp.ts e.msg.slot ≤ tr.time i ∧ tr.time i < sp.ts (e.msg.slot + 1 : Nat) := by
  obtain ⟨hy, ℓ, hc⟩ := hVoteAt_iff.1 hv
  have h := (castAt_spec_at hrun hnc hy hc).2.1
  refine ⟨(AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).2 (by rw [h]), lt_of_not_ge ?_⟩
  intro hge
  have := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).1 hge
  push_cast at this
  omega

/-- The seed's reset, with its lock floor, the seed's call time `t_{r−k−3} = t_{slot a + 2}`
after GST and before `T`, and the drain `t_{r+k}` before `T`. -/
private theorem HandoverCore.reset_timing {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) :
    ∃ a hold, Healing.Growing.ResetPremisesUpTo tr H proposer dg g ΔF a T cm βK hold ∧
      r = Healing.cleanLabel sp a + sp.k + 2 ∧ r - sp.k - 3 = sp.slot a + 2 ∧
      a + sp.Δ < sp.ts (r - sp.k - 3 : Nat) ∧ AC.gbar g < a ∧
      sp.ts (r - sp.k - 3 : Nat) < sp.ts (r + sp.k : Nat) ∧ sp.ts (r + sp.k : Nat) ≤ T ∧
      Healing.drainTime sp a = sp.ts (r + sp.k : Nat) := by
  obtain ⟨a, _, hp, hr⟩ := hseed.reset
  obtain ⟨hσT, hrσ, -⟩ := hseed.timing
  exact ⟨a, _, hp, hr, SleepyKernel.handover_reset_timing hp.cutZ_lt_reset_at hr hσT hrσ⟩

/-! ### The reader's call from the seed's call time -/

/-- **A reader honest at a time `t ≥ t_{r+k}`, read at or before cut `i` with `t ≤ time i`, has an
AC call before `i` from `t_{r−k−3}` on.** The healthy prefix keeps the reader, honest at `t` and
so at every earlier time, awake on `[ḡ, T]`; its tick at `t_{r−k−3} < t_{r+k} ≤ t` is a call, at a
cut before `i`. This covers a read point at `t ≥ t₁` and a vote cut of a slot after the split
slot. -/
theorem seeded_reader_called_at (hrun : Growing.GoldilocksRun proposer dg H tr ini) {T : Time}
    {r σ : Nat} {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {y : Fin sp.n}
      {i : Nat}
    {t : Time} (hy : y ∈ H t) (ht : sp.ts (r + sp.k : Nat) ≤ t) (hti : t ≤ tr.time i) :
    ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c := by
  exact SleepyKernel.seeded_reader_called_at hrun stock_tickCalendar
    (SleepyKernel.handoverCore_stock hseed) hy ht hti

/-! ### The low reader and the reset seed -/

/-- The block of a high origin is in its writer's tree at the write. -/
theorem HighOrigin.mem_tree (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {x : Fin sp.n} {q l : Nat} {S : AC.Blk sp.n (List (FG.Att sp.n))}
    (hS : Healing.Growing.HighOrigin tr H g x q l S) : S ∈ (tr.state x q).fg.tree := by
  have hx := hrun.antitone (le_max_right _ _) hS.1
  obtain ⟨CV, ell, D, hcall, hfl, rfl⟩ := hS.2.2.1
  obtain ⟨ell', hcall', hD⟩ := Healing.fastLock_mem hfl
  obtain rfl : ell = ell' := Option.some.inj (hcall.2.symm.trans hcall'.2)
  obtain ⟨hΦ, -⟩ := frameIn_at hrun hnc hx hcall
  have h := (AC.viableAncestor_anc hΦ hD).1
  have hfr := frame_of_projAC_at hrun hx hcall
  rw [hfr] at h ⊢
  exact h.1

/-- **A low `Σ.F` is below every high origin**: `h_j ≤ H_z` is below the high origin's height, so
agreeing certificates place it (`CertsAgree.F_anc_of_hj_lt`). -/
private theorem low_finalized_below
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hagree : CertsAgree tr H b) {y : Fin sp.n}
    {i : Nat} {t : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (htb : t ≤ b)
    (hlow : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g) {x : Fin sp.n} {q l : Nat}
    {S : AC.Blk sp.n (List (FG.Att sp.n))} (hS : Healing.Growing.HighOrigin tr H g x q l S)
    (hqb : tr.time q ≤ b) :
    Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F S := by
  have hSh := hS.2.2.2
  exact hagree.F_anc_of_hj_lt hrun.toLocalRun (honestBlocksAt_coherent hrun hnc) ht0 htb hi hy
    (hrun.time_nonneg q) hqb (fun _ h => hrun.time_mono h.le)
    (hrun.antitone (le_max_right _ _) hS.1) (HighOrigin.mem_tree hrun hnc hS) (by omega)

/-- **A low reader with a call from `t_{r−k−3}` on holds the reset seed `S`**, a high origin of a
label `< r` written by `T`, with `Σ.F ⪯ S`: at the call at `t_{r−k−3}` before the read, `Σ.F` is
below `S` (finality only grows, and the current `Σ.F` is below `S`), so the seed's holding at
calls puts `S` in the frame there; the tree only grows. -/
theorem low_seed_held_upTo
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
    (hagree : CertsAgree tr H b) (hTb : T ≤ b) {y : Fin sp.n}
      {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) (htb : t ≤ b)
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c)
    (hlow : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g) :
    ∃ x q l S, Healing.Growing.HighOrigin tr H g x q l S ∧ tr.time q ≤ T ∧ l < r ∧
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F S ∧ S ∈ (tr.state y i).fg.tree ∧
      ∃ c < i, tr.time c = sp.ts (r - sp.k - 3 : Nat) ∧ S ∈ (tr.state y c).fg.tree := by
  obtain ⟨a, _, hp, hr, hq, hqa, hga, hqd, hdT, -⟩ := hseed.reset_timing
  have hΔ := sp.toParams.hΔ
  obtain ⟨x, q, l, S, hS, hqa', hqT, hheld⟩ := hp.reset_seed_held_at_call_at
  have hlr : l < r := by
    obtain ⟨CV, -, D, -, hfl, -⟩ := hS.2.2.1
    have h1 := (fastLockAt_time hrun hfl).1
    have h2 : a < sp.ts r := by
      have := ts_le_ts (sp := sp) (show r - sp.k - 3 ≤ r by omega)
      linarith
    by_contra hge
    have := ts_le_ts (sp := sp) (show r ≤ l by omega)
    linarith
  have hFS := low_finalized_below hrun hnc hagree
    ht0 hi hy htb hlow hS (hqT.trans hTb)
  obtain ⟨hSi, hSc⟩ := SleepyKernel.held_seed_at_read hrun stock_tickCalendar
    (SleepyKernel.handoverCore_stock hseed) (SleepyKernel.stock_geometry hrun hnc b)
    (fun _ _ _ hy _ hc => frame_of_projAC_at hrun hy hc)
    (fun y c ell hy hc hlo hi hF => hheld y c ell hy hc (by linarith) hi hF)
    ht0 htb hi hy hcall hFS
  exact ⟨x, q, l, S, hS, hqT, hlr, hFS, hSi, hSc⟩

/-! ### The high rows -/

/-- **The rows above `H_z` that a reader holds are covered**: every row that its signer signed while
honest and that names a held entry of height `≥ H_z + 1` has the entry below a block `C` with
`Q C l`. The signer may have turned faulty since. -/
def RowsCovered (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (g : Time)
    (Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop) (y : Fin sp.n) (i : Nat) : Prop :=
  ∀ X ∈ (tr.state y i).fg.tree, ∀ a ∈ X.fgPayload,
    (∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j)) →
    ∀ E ∈ (tr.state y i).fg.tree, E.root = a.T →
      Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ E.root).h →
      ∃ C l, Q C l ∧ Anc (tr.HonestBlocksAt H) E C

/-- **The high rows of a reader honest at `t ≤ b` are covered**, for every property `Q` of the
members that the origin of each row supplies. The reader accepted the row's block at a cut `m`, the
signer signed the row at `k < m` while honest, and the entry is below a member `C` of the healed
family that was written before `k`, with an origin or lock check of its label by a node honest then
(`signed_row_lock_member_before_at`): the quarantine ends after the drain, or the hand-over at `T`
is inside it. -/
theorem rowsCovered_of (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
    (hfail : FaultyFail tr H b) {y : Fin sp.n} {i : Nat} {t : Time} (ht0 : 0 ≤ t)
    (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
    {Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop}
    (hQ : ∀ m < i, ∀ X, tr.AcceptAt y m X → ∀ a ∈ X.fgPayload,
      ∀ k < m, tr.SignAt a.val k a → a.val ∈ H (tr.time k) → ∀ c < k, ∀ C l O OV,
        HealedOrigin tr H g r (r + sp.k - 1) C l (tr.time k) → ∀ z, z ∈ H (tr.time c) →
        (AC.ResultAt tr.projAC z c l O OV ∨ AC.OptimisticLockAt tr.projAC z c l O OV) →
        Q C l) :
    RowsCovered tr H g Q y i := by
  intro X hX a ha hs E hE hEr hh
  obtain ⟨m, hmi, hA, k, hkm, hS, hv⟩ := signed_before_accept_at hrun ht0 hi hy hX ha hs
  obtain ⟨a₀, _, hp, rfl, -, -, -, -, hdT, hdrain⟩ := hseed.reset_timing
  have hkt := hi k (hkm.trans hmi)
  obtain ⟨E₀, hE₀, hE₀r, c, hck, l, C, D, hC, hEC, -, z, hz, hlock⟩ :=
    Healing.Growing.Outcome.signed_row_lock_member_before_at hrun hnc hv hS
      (by rwa [Healing.Growing.Outcome.signed_row_height_at hrun hnc hv hS ht0 hi hy hE hEr.symm])
      (hp.snapshot.imp fun _ h => h.1)
      (fun D hD => (hp.deepCover D hD).elim (fun h => hdrain.trans_le (hdT.trans h))
        fun hc => by linarith [hc.drain_le D hD, sp.toParams.hΔ])
      le_rfl (hfail.mono (hkt.trans htb))
  obtain rfl : E₀ = E := (honestBlocksAt_coherent hrun hnc).1 hE₀ ⟨y, i, t, ht0, hi, hy, hE⟩
    (hE₀r.trans hEr.symm)
  obtain ⟨O, OV, hO, -⟩ := lock_below_origin_at hrun hnc hz hlock
  exact ⟨C, l, hQ m hmi X hA a ha k hkm hS hv c hck C l O OV hC.healedOrigin z hz hO, hEC⟩

/-! ### Reads: the caches and full-read viability -/

/-- Two blocks on the healed chain are compatible once the members are. -/
private theorem onHealedChain_compatible (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {rL rO : Nat} {b : Time}
    (hP : ∀ C s C' s', HealedOrigin tr H g rL rO C s b → HealedOrigin tr H g rL rO C' s' b →
      Compatible (tr.HonestBlocksAt H) C C')
    {X Y : AC.Blk sp.n (List (FG.Att sp.n))} (hX : OnHealedChain tr H g rL rO X b)
    (hY : OnHealedChain tr H g rL rO Y b) : Compatible (tr.HonestBlocksAt H) X Y := by
  obtain ⟨C, s, hC, hXC⟩ := onHealedChain_iff.1 hX
  obtain ⟨C', s', hC', hYC'⟩ := onHealedChain_iff.1 hY
  exact compatible_of_anc_both (honestBlocksAt_coherent hrun hnc) hXC hYC' (hP C s C' s' hC hC')

/-- **The high rows of a seeded reader** at `t` are covered by members of the healed family within
`t` (`rowsCovered_of`). -/
private theorem seeded_rows_covered_at (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
    (hfail : FaultyFail tr H b) {y : Fin sp.n} {i : Nat} {t : Time} (ht0 : 0 ≤ t)
    (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t) :
    RowsCovered tr H g (fun C l => HealedOrigin tr H g r (r + sp.k - 1) C l t) y i :=
  rowsCovered_of hrun hnc hseed hfail ht0 hi htb hy fun _ hmi _ _ _ _ _ hkm _ _ _ _ _ _ _ _ hC
    _ _ _ => hC.mono (hi _ (hkm.trans hmi))

private theorem high_origin_height_at (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y x : Fin sp.n} {i q l : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {S : AC.Blk sp.n (List (FG.Att sp.n))} (hS : Healing.Growing.HighOrigin tr H g x q l S)
    (hSy : S ∈ (tr.state y i).fg.tree) :
    Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ S.root).h := by
  rw [Healing.Growing.σ_eq_honest_at hrun hnc ht0 hi hy (hrun.time_nonneg q)
    (fun _ h => hrun.time_mono h.le) (hrun.antitone (le_max_right _ _) hS.1) hSy
    (HighOrigin.mem_tree hrun hnc hS)]
  exact hS.2.2.2

/-- **A high `Σ.J` has height `h_j` and is below a covered member.** The chain that justified it
left its height with a row that its signer signed while honest. -/
theorem high_justification_member (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hfail : FaultyFail tr H b) {y : Fin sp.n} {i : Nat}
    {t : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
    {Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop} (hsrc : RowsCovered tr H g Q y i)
    (hh : Healing.Growing.HZ tr H g + 1 ≤ (tr.state y i).fg.hj) :
    ((tr.state y i).fg.σ (tr.state y i).fg.J.root).h = (tr.state y i).fg.hj ∧
      ∃ C l, Q C l ∧ Anc (tr.HonestBlocksAt H) (tr.state y i).fg.J C := by
  have hreach := Healing.Growing.fg_reachable_at hrun ht0 hi hy
  obtain ⟨-, hJ, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hreach
  have hJh : ((tr.state y i).fg.σ (tr.state y i).fg.J.root).h = (tr.state y i).fg.hj := by
    rcases ProtocolBlocks.J_self_entry hreach with ⟨-, h0⟩ | ⟨h, -⟩
    · omega
    · exact h
  obtain ⟨W, hW, a, ha, d, hd, hv, hs, hT, -⟩ :=
    Healing.Growing.Outcome.high_J_row_at hrun hnc hfail ht0 htb hi hy hh
  exact ⟨hJh, hsrc W hW a ha ⟨d, hd, hs, hv⟩ _ hJ hT.symm (hJh ▸ hh)⟩

/-- **A held chain leaves each height above `H_z` at an entry below a covered member**
(`Store.CertRows.left`). -/
theorem high_crossing_member (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hfail : FaultyFail tr H b) {y : Fin sp.n} {i : Nat}
    {t : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
    {Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop} (hsrc : RowsCovered tr H g Q y i)
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (tr.state y i).fg.tree) {j : Nat}
    (hj0 : Healing.Growing.HZ tr H g + 1 ≤ j) (hjX : j < ((tr.state y i).fg.σ X.root).h) :
    ∃ E ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc E X ∧
      ((tr.state y i).fg.σ E.root).h = j ∧
      ∃ C l, Q C l ∧ Anc (tr.HonestBlocksAt H) E C := by
  obtain ⟨hreach, hG⟩ := Healing.Growing.Outcome.certRows_at hrun hnc hfail ht0 htb hi hy
  obtain ⟨Z, hZ, hZX, hZh, W, hW, -, a, ha, hs, -, haT⟩ := hG.left hreach hX (by omega) hjX
  obtain ⟨⟨E, hE, hEr, hEZ, hEh, -⟩, -⟩ :=
    Goldilocks.Store.entry_state_of_source _ _ _ _ hreach Z hZ
  exact ⟨E, hE, hEZ.trans hZX, hEh.trans hZh,
    hsrc W hW a ha hs E hE (hEr.trans haT.symm) (by omega)⟩

/-- A full or frozen witness above the target. The caller supplies the witnesses in its domain
for the held seed, the target itself and each covered member above `F`. At a tight top a witness
one below `hmax` must extend `J`; all other witnesses only need the height bound. -/
private theorem seeded_witness
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hfail : FaultyFail tr H b) {y : Fin sp.n} {i : Nat}
    {t : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
    {Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop} (hsrc : RowsCovered tr H g Q y i)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {domain : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    (hdom : domain ⊆ (tr.state y i).fg.tree)
    (hGB : ∀ C l, Q C l → Compatible (tr.HonestBlocksAt H) C B)
    (hseed : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g →
      ∃ S ∈ domain, Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ S.root).h ∧
        Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F S ∧ Compatible (tr.HonestBlocksAt H) S B)
    (hlift : ∀ E C l X, Q C l → Anc (tr.HonestBlocksAt H) E C →
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F E →
      X ∈ (tr.state y i).fg.tree → (tr.state y i).fg.Anc E X →
      ∃ W ∈ domain, Anc (tr.HonestBlocksAt H) E W)
    (htarget : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F B →
      ∃ W ∈ domain, Anc (tr.HonestBlocksAt H) B W) :
    Anc (tr.HonestBlocksAt H) B (tr.state y i).fg.F ∨
      (Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F B ∧
        ∃ W ∈ domain, Anc (tr.HonestBlocksAt H) B W ∧ (tr.state y i).fg.IsViable W) := by
  have hU := honestBlocksAt_coherent hrun hnc
  have hreach := Healing.Growing.fg_reachable_at hrun ht0 hi hy
  have hjm := Healing.Store.hj_lt_hmax_of_reachable hreach
  obtain ⟨-, hJ, hFJ, -, -, ⟨X, hX, hXh⟩, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hreach
  refine seeded_witness_of_geometry (A := AC.goldilocksAC sp (List (FG.Att sp.n))) hU
    (tr.state y i).fg (fun _ h => ⟨y, i, t, ht0, hi, hy, h⟩)
    (fun _ _ h => Healing.h_le_of_store_anc hreach h)
    (fun _ _ h hW => held_anc_at hrun hnc ht0 hy hi h hW)
    hJ hFJ hjm ⟨X, hX, hXh⟩ ?_ ?_ hdom hGB hseed hlift htarget
  · exact high_justification_member hrun hnc hfail ht0 hi htb hy hsrc
  · intro W hB hW j hj0 _ hBj hjW
    obtain ⟨E, hE, hEX, hEh, C, l, hC, hEC⟩ :=
      high_crossing_member hrun hnc hfail ht0 hi htb hy hsrc hW hj0 hjW
    refine ⟨E, hE, hEX, hEh, ?_, C, l, hC, hEC⟩
    rcases compatible_of_anc_left hU hEC (hGB C l hC) with hEB | hBE
    · have := Healing.h_le_of_store_anc hreach (held_anc_at hrun hnc ht0 hy hi hEB hB)
      omega
    · exact held_anc_at hrun hnc ht0 hy hi hBE hE

/-- The finalized tip of a seeded reader is below either the reset seed or a member covering a
high justification row. -/
private theorem seeded_reader_F_on_chain_at
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
    (hfail : FaultyFail tr H b) (hagree : CertsAgree tr H b) (hTb : T ≤ b) {y : Fin sp.n}
    {i : Nat} {t : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c) :
    OnHealedChain tr H g r (r + sp.k - 1) (tr.state y i).fg.F b := by
  by_cases hlow : (tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g
  · obtain ⟨x, q, l, S, hS, hqT, -, hFS, -⟩ :=
      low_seed_held_upTo hrun hnc hseed hagree hTb ht0 hi hy htb hcall hlow
    exact onHealedChain_iff.2 ⟨S, l, .of_high (hqT.trans hTb) hS, hFS⟩
  obtain ⟨-, C, l, hC, hJC⟩ := high_justification_member hrun hnc hfail ht0 hi htb hy
    (seeded_rows_covered_at hrun hnc hseed hfail ht0 hi htb hy) (by omega)
  obtain ⟨-, -, hFJ, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _
    (Healing.Growing.fg_reachable_at hrun ht0 hi hy)
  exact onHealedChain_iff.2 ⟨C, l, hC.mono htb,
    (Healing.Growing.honest_anc_of_store_anc_at ht0 hi hy hFJ).trans hJC⟩

/-- At a seeded read, `F` is on the healed chain and compatible with every member in the frame. -/
theorem seeded_caches_of
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
    (hfail : FaultyFail tr H b) (hagree : CertsAgree tr H b) (hTb : T ≤ b)
    (hP : ∀ C s C' s', HealedOrigin tr H g r (r + sp.k - 1) C s b →
      HealedOrigin tr H g r (r + sp.k - 1) C' s' b → Compatible (tr.HonestBlocksAt H) C C')
    {y : Fin sp.n} {i : Nat} {t : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t)
    (htb : t ≤ b) (hy : y ∈ H t)
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c) :
    OnHealedChain tr H g r (r + sp.k - 1) (tr.state y i).fg.F b ∧
      ∀ C s, HealedOrigin tr H g r (r + sp.k - 1) C s b →
        C ∈ (Node.frame (tr.state y i)).tree →
        Compatible (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F C := by
  have hF := seeded_reader_F_on_chain_at hrun hnc hseed hfail hagree hTb ht0 hi htb hy hcall
  exact ⟨hF, fun C s hC _ => onHealedChain_compatible hrun hnc hP hF
    (onHealedChain_iff.2 ⟨C, s, hC, .refl⟩)⟩

/-- A held block on the healed chain is below `F` or has a viable full-tree witness. -/
theorem seeded_viable_of
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
    (hfail : FaultyFail tr H b) (hagree : CertsAgree tr H b) (hTb : T ≤ b)
    (hP : ∀ C s C' s', HealedOrigin tr H g r (r + sp.k - 1) C s b →
      HealedOrigin tr H g r (r + sp.k - 1) C' s' b → Compatible (tr.HonestBlocksAt H) C C')
    {y : Fin sp.n} {i : Nat} {t : Time} (ht0 : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t)
    (htb : t ≤ b) (hy : y ∈ H t)
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} (hC : OnHealedChain tr H g r (r + sp.k - 1) C b)
    (hCt : C ∈ (Node.frame (tr.state y i)).tree) :
    (Node.frame (tr.state y i)).Anc C (Node.frame (tr.state y i)).F ∨
      C ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree := by
  have hU := honestBlocksAt_coherent hrun hnc
  have hΦ : FrameOK (Node.frame (tr.state y i)) := frameOK_at hrun ht0 hy hi
  have hΦU : (Node.frame (tr.state y i)).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, i, t, ht0, hi, hy, hX.1⟩
  have anc {X Y} := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU (B := X) (C := Y)
  have hsrc := seeded_rows_covered_at hrun hnc hseed hfail ht0 hi htb hy
  have hcomp : ∀ D l, HealedOrigin tr H g r (r + sp.k - 1) D l b →
      Compatible (tr.HonestBlocksAt H) D C := fun D l hD =>
    onHealedChain_compatible hrun hnc hP (onHealedChain_iff.2 ⟨D, l, hD, .refl⟩) hC
  have hw := seeded_witness (B := C) hrun hnc hfail ht0 hi htb hy hsrc (fun _ h => h)
    (fun D l hD => hcomp D l (hD.mono htb))
    (fun hlow => by
      obtain ⟨x, q, l, S, hS, hqT, -, hFS, hSy, -⟩ :=
        low_seed_held_upTo hrun hnc hseed hagree hTb ht0 hi hy htb hcall hlow
      exact ⟨S, hSy, high_origin_height_at hrun hnc ht0 hi hy hS hSy, hFS,
        hcomp S l (.of_high (hqT.trans hTb) hS)⟩)
    (fun _ _ _ X _ _ _ hX hEX =>
      ⟨X, hX, Healing.Growing.honest_anc_of_store_anc_at ht0 hi hy hEX⟩)
    (fun _ => ⟨C, hCt.1, .refl⟩)
  rcases hw with hCF | ⟨hFC, X, hX, hCX, hXv⟩
  · exact Or.inl (anc hCt hCF hΦ.rooted.1)
  have hXΦ : X ∈ (Node.frame (tr.state y i)).tree :=
    ⟨hX, hCt.2.trans (held_anc_at hrun hnc ht0 hy hi hCX hX)⟩
  exact Or.inr ⟨hCt, anc hΦ.rooted.1 hFC hCt, X, hXΦ, ⟨hX, hXΦ.2, hXv⟩, anc hCt hCX hXΦ⟩

/-! ### Votes: the frozen witness after the split slot -/

/-- A block held by a node at a call `c`, honest then, was accepted by it (or is genesis) at an
AC block call no later than `time c`. -/
private theorem acceptedBefore_of_tree (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} {c : Nat} (hyc : y ∈ H (tr.time c)) {Z : AC.Blk sp.n (List (FG.Att sp.n))}
    (hZ : Z ∈ (tr.state y c).fg.tree) {τ : Time} (hτ : tr.time c < τ) :
    AC.AcceptedBefore tr.projAC y Z τ := by
  rw [← RunTrace.upTo_state_of_le hrun.time_mono le_rfl] at hZ
  rcases Compose.tree_cases (hrun.upTo (hrun.time_nonneg c)).toLocalRun hyc hZ with
    rfl | ⟨m, -, hA⟩
  · exact Or.inl rfl
  obtain ⟨hmc, hA⟩ := (RunTrace.upTo_acceptAt tr).mp hA
  obtain ⟨ℓ, hc, hb, ht⟩ := Consensus.Goldilocks.Growing.LocalRun.accept_next
    hrun.toLocalRun (hrun.antitone hmc hyc) hA
  exact Or.inr ⟨m + 1, ⟨ℓ, Compose.projAC_callAt.2 hc, hb⟩, ht ▸ hmc.trans_lt hτ⟩

/-- **A block accepted before the freeze is in the voter block tree** of a slot-`(s+1)` vote of a
node honest at its cut, when it extends the voter's `Σ.F` (`accepted_voter_tree` on the prefix
through the vote). -/
private theorem frozen_of_accepted (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {s : Nat} {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {Z : AC.Blk sp.n (List (FG.Att sp.n))} (hZ : Z ∈ tr.HonestBlocksAt H)
    (hacc : AC.AcceptedBefore tr.projAC y Z (sp.ts s + 3 * sp.Δ))
    (hFZ : Anc (tr.HonestBlocksAt H) ℓ.frame.F Z) :
    Z ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1) := by
  have hd := hrun.time_nonneg i
  have hU := honestBlocksAt_coherent hrun hnc
  have hT : sp.ts s + 3 * sp.Δ ≤ tr.time i := by
    linarith [(honest_vote_restarts_at hrun hnc hy hc hs).2, sp.toParams.hΔ]
  have hΦ := (frameIn_at hrun hnc hy hc.1).1
  have hZp : Z ∈ (tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)) := by
    rcases hacc with hg | ⟨k', hk', hk't⟩
    · have hFp := frame_upTo_at hrun hnc hy hc.1 hΦ.rooted.1
      have hG := (Compose.honest_genesis_anc (hrun.upTo hd) hFp).1
      rwa [honestAt_eq_genesis hrun hU hZ hg]
    · have hk'd : tr.time k' ≤ tr.time i := hk't.le.trans hT
      have hk'' : ACTrace.AcceptAt (tr.projAC.upTo (tr.time i)) y k' Z :=
        (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hk'd, hk'⟩
      obtain ⟨ℓk, hck, -⟩ := hk'
      exact mem_upTo_of_frame hrun hy hk'd hck
        ((AC.accept_new sp (acRun_upTo hrun hnc hd).localRun hy hk'').1 ℓk
          ((Trace.upTo_callAt_of_le tr.projAC hk'd).mpr hck))
  exact Compose.accepted_voter_tree (hrun.upTo hd) (hnc.upTo _) hy
    (by rw [RunTrace.upTo_projAC]; exact AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hs hZp
    (by
      rw [RunTrace.upTo_projAC]
      exact hacc.imp_right fun ⟨k', hk', hk't⟩ =>
        ⟨k', (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hk't.le.trans hT, hk'⟩, hk't⟩)
    (RunTrace.anc_upTo_of_right hrun.toLocalRun hnc hd hZp hFZ)

/-- **A head of a slot `≤ s`, of a vote of a node honest at it, is accepted before the freeze** by a
slot-`(s+1)` voter honest at its cut whose `Σ.F` it extends, under the sleepy service from `ḡ`
(`ḡ + 2Δ ≤ t_s`): its voter accepted it (or it is genesis) while honest, by `t_s + Δ`; an acceptance
from `ḡ` on is relayed to the voter by `t_s + 2Δ`, an earlier one is caught up before `ḡ + 2Δ`. -/
private theorem head_accepted_from (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time}
    (hsync : SleepyServiceFrom tr H ΔF (AC.gbar g) (2 * sp.Δ) b) {s : Nat}
    (hgs : AC.gbar g + 2 * sp.Δ ≤ sp.ts s) {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) {x : Fin sp.n} {k : Nat} {e' : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x k e') (hs' : e'.msg.slot ≤ s) {Hd : AC.Blk sp.n (List (FG.Att sp.n))}
    (hHd : Hd ∈ tr.HonestBlocksAt H) (hHdr : Hd.root = e'.msg.head)
    (hFHd : Anc (tr.HonestBlocksAt H) ℓ.frame.F Hd) :
    AC.AcceptedBefore tr.projAC y Hd (sp.ts s + 3 * sp.Δ) := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨hx, ℓ', hcx, hex⟩ := hVoteAt_iff.1 hv
  obtain ⟨⟨Hd', hHd't, hHd'r, -⟩, hkt⟩ := cast_head_fcRoot_at hrun hnc hx ⟨hcx, hex⟩
  obtain rfl : Hd' = Hd := (honestBlocksAt_coherent hrun hnc).1
    ((frameIn_at hrun hnc hx hcx).2 hHd't) hHd (hHd'r.trans hHdr.symm)
  rcases frame_anc_accepted_at hrun hnc hx hcx hHd't .refl with hgen | ⟨m, hmk, hA⟩
  · exact Or.inl hgen
  have hxm := hrun.antitone (hrun.time_mono hmk) hx
  have hmt : tr.time m ≤ sp.ts s + sp.Δ := (hrun.time_mono hmk).trans
    (hkt.trans (add_le_add (ts_le_ts (sp := sp) hs') le_rfl))
  obtain ⟨hrs, hti⟩ := honest_vote_restarts_at hrun hnc hy hc hs
  by_cases hgm : AC.gbar g ≤ tr.time m
  · have hdl : ∀ c ≤ i, tr.projAC.deadline y c (tr.time m) ≤ sp.ts s + 2 * sp.Δ := fun c hci => by
      have h := Compose.ac_deadline_le_of_restarts (T := tr.projAC)
        (fun k hk hr => hrs k (hk.trans hci) hr) (tr.time m)
      exact h.trans (by linarith [max_le hmt (le_add_of_nonneg_right (a := sp.ts s) hΔ.le)])
    have hdi : tr.projAC.deadline y i (tr.time m) ≤ tr.time i := (hdl i le_rfl).trans (by linarith)
    obtain ⟨j, hji, hAy, hj⟩ := hsync.acRelay x m Hd' hxm hA hgm y i ℓ hy hc.1
      (hdi.trans hib) hdi hFHd
    exact Or.inr ⟨j, hAy, show tr.time j < _ by linarith [hdl j hji]⟩
  · obtain ⟨j, -, hAy, hj⟩ := hsync.acOld x m Hd' hxm hA (lt_of_not_ge hgm) y i ℓ hy hc.1
      (by linarith) hFHd
    exact Or.inr ⟨j, hAy, show tr.time j < _ by linarith⟩

/-- **A head of a slot `≤ s`, of a vote of a node honest at it, is in the voter block tree** of a
slot-`(s+1)` vote of a node honest at its cut, under the sleepy service from `ḡ`, once it extends
the voter's `Σ.F`. -/
private theorem head_frozen_from (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time}
    (hsync : SleepyServiceFrom tr H ΔF (AC.gbar g) (2 * sp.Δ) b) {s : Nat}
    (hgs : AC.gbar g + 2 * sp.Δ ≤ sp.ts s) {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) {x : Fin sp.n} {k : Nat} {e' : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x k e') (hs' : e'.msg.slot ≤ s) {Z : AC.Blk sp.n (List (FG.Att sp.n))}
    (hZ : AC.VoteExtends (tr.HonestBlocksAt H) e'.msg Z)
    (hFZ : Anc (tr.HonestBlocksAt H) ℓ.frame.F Z) :
    ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1), Anc (tr.HonestBlocksAt H) Z W := by
  obtain ⟨Hd, hHd, hHdr, hZHd⟩ := hZ
  have hFHd := hFZ.trans hZHd
  exact ⟨Hd, frozen_of_accepted hrun hnc hy hc hs hHd
    (head_accepted_from hrun hnc hsync hgs hy hc hs hib hv hs' hHd hHdr hFHd) hFHd, hZHd⟩

/-- **Every member of label `l` is extended by an honest vote of a slot `≤ max l (σ + 1)`**: from
the lock floor on, the honest supporter of the member's origin (`honest_supporter_at`, the slot
count of label `l ≥ r` and the service from `ḡ ≤ t_l`); below it the member is a high origin
written by `t_l + 6Δ ≤ T`, extended by every honest vote up to `T` of a slot in `(l, σ + 1]`
(the seed's `V` row), and there is such a vote of slot `σ + 1` (its slot count). -/
private theorem member_supported (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
      (hTb : T ≤ b)
    (hsync : SleepyServiceFrom tr H ΔF (AC.gbar g) (2 * sp.Δ) b)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {l : Nat}
    (hC : HealedOrigin tr H g r (r + sp.k - 1) C l b)
    {K : AC.CommitteeDict sp.n} (hK : CommitteeFacts tr H K)
    (hKB : CommitteeBoundsFrom tr H K r b) :
    ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ max l (σ + 1) ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg C := by
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  obtain ⟨hσT, hrσ, hgr⟩ := hseed.timing
  have hσ1 : sp.ts ((σ + 1 : Nat) : Int) = sp.ts σ + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hσ2 : sp.ts ((σ + 1 + 1 : Nat) : Int) = sp.ts σ + 8 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  rcases Nat.lt_or_ge l r with hlr | hlr
  · obtain ⟨x, q, -, ho⟩ : ∃ x q, tr.time q ≤ b ∧ Healing.Growing.HighOrigin tr H g x q l C := by
      rcases healedOrigin_iff.1 hC with ⟨h, -⟩ | ⟨h, -⟩ | h
      · omega
      · omega
      · exact h
    obtain ⟨CV, -, D, -, hfl, -⟩ := ho.2.2.1
    have hqT : tr.time q ≤ T := by
      have := (fastLockAt_time hrun hfl).2
      have := ts_le_ts (sp := sp) (show l ≤ σ by omega)
      linarith
    have hcount := faults_lt_voters hrun hnc hK hKB (s := σ + 1) (d := sp.ts (σ + 1 : Nat) + sp.Δ)
      (by omega) le_rfl (by linarith) (by linarith)
    obtain ⟨x', hx'⟩ : (VotersAt tr H (σ + 1) (sp.ts (σ + 1 : Nat) + sp.Δ)).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro h
      rw [h, Set.ncard_empty] at hcount
      omega
    obtain ⟨-, k, e', hv, hvs⟩ := votersAt_iff.1 hx'
    have hkT : tr.time k ≤ T := by
      have h1 := (vote_time hrun hnc hv).2
      rw [hvs] at h1
      linarith
    exact ⟨x', k, e', hv, by omega, healedVotesBelow_iff.1 hseed.frontier.2 C l
      (.of_high hqT ho) x' k e' hv hkT (by omega) (by omega)⟩
  · obtain ⟨O, hO, hCO⟩ := hC.below_origin hrun hnc
    obtain ⟨x, k, e', hv, -, hes, hext⟩ := honest_supporter_at hrun hnc
        hK hsync hKB hlr
      (by have := ts_le_ts (sp := sp) hlr; linarith) hO
    exact ⟨x, k, e', hv, by omega, voteExtends_of_anc hext hCO⟩

/-- **The label of a high row's member at a vote is at most `s`**: the member's origin, written by
the signer before the signing and so before the slot-`(s+1)` vote at `≤ t_{s+1} + Δ`, is a result
at `t_l + 6Δ` (so `l < s`), or an optimistic selection in slot `l` (so `l ≤ s + 1`, and label
`s + 1` is `no_optimistic_before_signed_row_at`). -/
private theorem member_label_le (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} {i s : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e)
    (hs : e.msg.slot = s + 1) {m : Nat} (hmi : m < i)
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hA : tr.AcceptAt y m X) {a : FG.Att sp.n}
    {k : Nat} (hkm : k < m) (hS : tr.SignAt a.val k a) (hav : a.val ∈ H (tr.time k)) {c : Nat}
    (hck : c < k) {l : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))} {OV : Set (Vote sp.n)}
    {z : Fin sp.n} (hz : z ∈ H (tr.time c))
    (hO : AC.ResultAt tr.projAC z c l O OV ∨ AC.OptimisticLockAt tr.projAC z c l O OV)
    {K : AC.CommitteeDict sp.n} (hK : CommitteeFacts tr H K)
    (hfK : sp.ts (s + 1 : Nat) ≤ tr.time c → tr.time c < sp.ts (s + 2 : Nat) →
      2 * (K.committee (s + 1) ∩ (H (tr.time c))ᶜ).ncard < sp.committeeSize) :
    l ≤ s := by
  have hΔ := sp.toParams.hΔ
  have hti : tr.time i ≤ sp.ts s + 5 * sp.Δ := by
    have h : tr.time i ≤ sp.ts (e.msg.slot : Int) + sp.Δ := (cast_head_fcRoot_at hrun hnc hy hc).2
    rw [hs] at h
    simp only [ACParams.ts] at h ⊢
    push_cast at h
    linarith only [h]
  have hci : tr.time c ≤ tr.time i := hrun.time_mono (by omega)
  rcases hO with ⟨ℓR, ⟨-, -, htR, -⟩, -⟩ | hO
  · have htR' : tr.time c = sp.ts (l : Int) + 6 * sp.Δ := htR
    have : sp.ts (l : Int) < sp.ts (s : Int) := by linarith
    have := (AC.ts_lt_iff sp).1 this
    omega
  · obtain ⟨-, -, -, hslot, -⟩ := id hO
    change sp.slot (tr.time c) = l at hslot
    have h1 := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg c) (l : Int)).2 (by omega)
    by_contra hl
    rcases (show l = s + 1 ∨ s + 2 ≤ l by omega) with rfl | hl2
    · exact no_optimistic_before_signed_row_at hrun hnc hK
        hy hc hs hA hmi hkm hS hav hz hck hO (hfK h1 (by
          have h2 := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg c) ((s + 2 : Nat) : Int)).not.2
            (by omega)
          exact lt_of_not_ge h2))
    · have h2 := (AC.ts_le_iff sp).2 (show ((s + 2 : Nat) : Int) ≤ (l : Int) by exact_mod_cast hl2)
      have h3 := ts_add (sp := sp) s 2
      push_cast at h2 h3
      linarith

set_option linter.unusedVariables false in
/-- At a vote past the split, the healed target is below `F` or has a viable frozen witness. -/
theorem seeded_vote_frame_of
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
      (hTb : T ≤ b)
    (hsvc : Healing.Growing.ACResetService tr H g ΔF) (hfail : FaultyFail tr H b)
    (hagree : CertsAgree tr H b) {s : Nat} (hs : σ + 1 ≤ s)
    (hP : HealedOriginsBelow tr H g r (r + sp.k - 1) (s + 1) b) {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hes : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBc : ∀ C l, HealedOrigin tr H g r (r + sp.k - 1) C l b → l ≤ s →
      Compatible (tr.HonestBlocksAt H) B C)
    (hw : ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    {K : AC.CommitteeDict sp.n} (hK : CommitteeFacts tr H K)
    (hKB : CommitteeBoundsFrom tr H K r b) :
    B ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1)) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F := by
  -- The row's own signing time bounds its member label without the legacy premise `hP`.
  have hΔ := sp.toParams.hΔ
  obtain ⟨hσT, hrσ, hgr⟩ := hseed.timing
  have hd := hrun.time_nonneg i
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ h => hrun.time_mono h.le
  have hsync := sleepyServiceFrom_of_reset hrun hsvc hseed.catchRun (κ := 2 * sp.Δ) (b := b)
    (by linarith)
  have hgs : AC.gbar g + 2 * sp.Δ ≤ sp.ts s := by
    have := ts_le_ts (sp := sp) (show r ≤ s by omega)
    linarith
  have hfr := frame_of_projAC_at hrun hy hc.1
  have hti : sp.ts (s + 1 : Nat) ≤ tr.time i := by
    have h := (castAt_spec_at hrun hnc hy hc).2.1
    rw [hes] at h
    exact (AC.ts_le_iff_le_slot sp hd _).2 (by rw [← h])
  have hrk : sp.ts (r + sp.k : Nat) ≤ tr.time i :=
    (ts_le_ts (sp := sp) (show r + sp.k ≤ s + 1 by omega)).trans hti
  -- frozen witnesses
  have frozen : ∀ {Z : AC.Blk sp.n (List (FG.Att sp.n))} {x k e'}, HVoteAt tr H x k e' →
      e'.msg.slot ≤ s → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg Z →
      Anc (tr.HonestBlocksAt H) ℓ.frame.F Z →
      ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1), Anc (tr.HonestBlocksAt H) Z W :=
    fun hv hs' hZ hFZ => head_frozen_from hrun hnc hsync hgs hy hc hes hib hv hs' hZ hFZ
  -- the high rows, sourced below supported members of labels `≤ s`
  let Q : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop := fun C l =>
    HealedOrigin tr H g r (r + sp.k - 1) C l b ∧ l ≤ s ∧ ∃ x k e', HVoteAt tr H x k e' ∧
      e'.msg.slot ≤ s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e'.msg C
  have hcall := seeded_reader_called_at hrun hseed hy hrk le_rfl
  have hsrc := rowsCovered_of hrun hnc hseed hfail hd hi hib hy (Q := Q)
    fun m hmi X hA a ha k hkm hS hav c hck C l O OV hC z hz hO => by
      have hl := member_label_le hrun hnc hy hc hes hmi hA hkm hS hav hck hz hO hK (fun h1 h2 => by
        rw [← hK.hsize (s + 1)]
        exact hKB.two_in_slot (by omega) h1 h2
          ((hrun.time_mono (show c ≤ i by omega)).trans hib))
      have hCb : HealedOrigin tr H g r (r + sp.k - 1) C l b :=
        hC.mono ((hrun.time_mono (by omega : k ≤ i)).trans hib)
      obtain ⟨x, k', e', hv, hvs, hext⟩ := member_supported hrun hnc hseed hTb hsync hCb hK hKB
      exact ⟨hCb, hl, x, k', e', hv, by omega, hext⟩
  have hcomp (C l) (hC : Q C l) := (hBc C l hC.1 hC.2.1).symm
  have htree := (Healing.Growing.frame_tree_subset_at hrun hnc hy hc.1).2
  have hdom : AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1) ⊆ (tr.state y i).fg.tree :=
    fun _ hW => htree hW.1
  have hw' := seeded_witness (B := B) hrun hnc hfail hd hi hib hy hsrc hdom hcomp
    (fun hlow => by
      obtain ⟨x, q, l, S, hS, hqT, hlr, hFS, hSy, c, hci, hct, hSc⟩ :=
        low_seed_held_upTo hrun hnc hseed hagree hTb hd hi hy hib hcall hlow
      have hct' : tr.time c < sp.ts s + 3 * sp.Δ := by
        have := ts_le_ts (sp := sp) (show r - sp.k - 3 ≤ s by omega)
        linarith
      have hSv := frozen_of_accepted hrun hnc hy hc hes (mem_honestBlocksAt hrun hy hSy)
        (acceptedBefore_of_tree hrun (hrun.antitone (hi c hci) hy) hSc hct')
        (by rw [hfr]; exact hFS)
      exact ⟨S, hSv, high_origin_height_at hrun hnc hd hi hy hS hSy, hFS,
        (hBc S l (.of_high (hqT.trans hTb) hS) (by omega)).symm⟩)
    (fun E C l _ hC hEC hFE _ _ => by
      obtain ⟨x, k, e', hv, hvs, hext⟩ := hC.2.2
      obtain ⟨W, hW, hCW⟩ := frozen hv hvs hext (by rw [hfr]; exact hFE.trans hEC)
      exact ⟨W, hW, hEC.trans hCW⟩)
    (fun hFB => by
      have hFB' : Anc (tr.HonestBlocksAt H) ℓ.frame.F B := by rw [hfr]; exact hFB
      obtain ⟨x, k, e', hv, hs', hext⟩ := hw
      exact frozen hv hs'.le hext hFB')
  rcases hw' with hBF | ⟨hFB, W, hW, hBW, hWv⟩
  · exact Or.inr (by rw [hfr]; exact hBF)
  rw [← hes] at hW ⊢
  exact Healing.Growing.KernelProof.vote_viable_of_root_at hrun hnc hy hc
    (Or.inl (by rw [hfr]; exact hFB)) (Or.inl ⟨W, hW, hBW, hWv⟩)

end Consensus.Goldilocks.Compose.Growing

end
