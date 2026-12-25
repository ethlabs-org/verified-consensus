module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.RestoredWalkReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # Named entries at a restored cast: stamped or below a current-slot block

The `timing` input of `restored_cast_walk_domain_ready_of`, in the voter-set form of the
adversarial notes (§80b): at a restored cast of slot `s + 1` (caster `y`, event `i`, entry `p`),
every block of the call store below an entry `E` named by an honest row is stamped in the walk
input before `freeze (s + 1) = ts s + 3Δ`, or is below a current-slot block of the call store
above the finalized block (`restored_cast_named_line_before_freeze`).

The route:
* the entry's supporter (`released_row_supporter`): the row's toFG source is below a live fast lock,
  whose writer has an honest supporter `b` with `E ⪯ b.target`, emitted no later than the row's
  release;
* an older supporter (`b.slot ≤ s`): `b`'s caster held its target block by `ts s + Δ`, and
  post-stop service relays it to `y` before the freeze (`restored_line_stamped_of_early_held`);
* a current supporter (`b.slot = s + 1`): the row was signed at `ts (s + 1)`, and the supporter's
  current-slot block above `E` reaches `y` before its cast
  (`restored_named_line_at_deadline_cast`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **The supporter behind an honestly released row.** The row's toFG source at its signing
duty is below a live fast lock of the signer; the lock's writer has an honest supporting HEAD
`b`, emitted no later than the release, whose target is above the row's entry. -/
theorem released_row_supporter {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) {row : Goldilocks.FG.Att (Fintype.card V)}
    {j : Nat} {t : Time} {o : Wire.Object (Fintype.card V)}
    (hs : r.2.SendsAt (r.2.key row.val) j t) (ho : o ∈ r.2.releasesAt j)
    (hm : o.msg = .data (.fg row)) (hwj : r.2.point.HonestAt (r.2.key row.val) (evtTime r j)) :
    ∃ b k, EmittedAt r b k ∧ k ≤ j ∧ RunExtends r ⟨row.T, .pending⟩ b.target := by
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  -- the signing duty's toFG source is below a live fast lock `l`
  obtain ⟨pre, post, hds, he, haw, l, hl, hf, -, E, hE, hEr, -, X, -, hXr, hEX⟩ :=
    attest_source_lock r hs ho hm
  have hjl := (List.getElem?_eq_some_iff.mp he).1
  have hjt : evtTime r j = t := evtTime_of_getElem he
  have hsub := (tickPre_store_sub hv he haw hds).trans (store_subset_honestBlocks hv hjl hwj)
  have hrow : RunExtends r ⟨row.T, .pending⟩ l.target := by
    have h := runExtends_pending_of_anc (honestChildBinds_iff.mpr
      (honestChildBinds_of_run hv clean.2)) (hsub hE) (Goldilocks.Anc.mono hsub hEX) l.target.status
    rwa [hEr, hXr] at h
  -- the lock's writer and its honest supporter
  obtain ⟨y, i, q, x, hw, -, hfw⟩ := jointLock_writer_fast hv (σ := 0) (jointLock_iff.mpr
    (Or.inr ⟨_, j, t, pre, post, rfl, he, haw, hds, hjt ▸ hwj, hl, hf, Nat.zero_le _⟩))
  obtain ⟨hij, hi, -, hq, -, -, hx, -⟩ := writtenBy_iff.mp hw
  have hz : evtTime r i ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (i + 1) hi
  have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
  obtain ⟨regular, optimistic⟩ := tallyRead_timing hv hi hq
  rcases Compat.confirms_iff.mp hx with ⟨hreg, -⟩ | ⟨hopt, -⟩
  · have ht := (regular hreg).1
    obtain ⟨b, -, k, hki, -, -, hb, path⟩ := outage_regular_fast_writer_cast hv hout hz hw hfw
      hreg hf (max_le (by positivity) (by nlinarith)) (by linarith) le_rfl
    exact ⟨b, k, hb, by omega, hrow.trans path⟩
  · obtain ⟨start, ht⟩ := optimistic hopt
    obtain ⟨b, -, k, hki, -, -, hb, path⟩ :=
      outage_optimistic_writer_cast_before_deadline hv hout hz hw hopt
        (max_le (by positivity) (by nlinarith)) start le_rfl
    exact ⟨b, k, hb, by omega, hrow.trans path⟩

/-- **Post-stop relay before the cast.** A block above the call store's finalized block, held by an
honest node at a cut by `t`, is in the caster's store at a cut before `t + Δ`, if service is back
by `t`, `t` is not before `ts s` and the cast is not before `t + Δ`. -/
private theorem held_before_cast_of_relay {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {b₁ : Time} (post : PostStopService r b₁) {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1) {D : Beacon (Fintype.card V)} {x : V} {k : Nat}
    (hk : k ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime k))
    (hDk : D ∈ (Reads.atCut r x k).node.fg.tree) {t : Time} (hkt : r.2.cutTime k ≤ t)
    (restore : b₁ ≤ t) (start : 4 * r.1.ΔAC * s ≤ t) (late : t + r.1.ΔAC ≤ evtTime r i)
    (hFD : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key v.signer) i p).F D) :
    ∃ m ≤ i, D ∈ (Reads.atCut r (r.2.key v.signer) m).node.fg.tree ∧
      r.2.cutTime m < t + r.1.ΔAC := by
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨len, hy, e₀, he₀, -⟩ := honestHeadAt_iff.mp cast
  rcases Family.tree_first x hDk with h0 | ⟨k₁, hk₁, hnew, hheld⟩
  · have h : (0 : Time) ≤ 4 * r.1.ΔAC * s := by positivity
    exact ⟨0, Nat.zero_le _, h0, h.trans_lt (by linarith)⟩
  obtain ⟨hacc, -⟩ := Family.new_block hv x hnew hheld
  have hk₁t : evtTime r k₁ ≤ r.2.cutTime k := cutTime_le hv hk₁ hk
  have hr := head_cast_restarts hv hq hqv
  rw [slot, Nat.add_sub_cancel] at hr
  have due {m : Nat} (hm : m ≤ i) : deadline r (r.2.key v.signer) m (max (evtTime r k₁) b₁)
      r.1.ΔAC ≤ t + r.1.ΔAC := by
    have h := Family.deadline_le (τ := max (evtTime r k₁) b₁) (δ := r.1.ΔAC)
      fun l hl => hr l (hl.trans hm)
    have h' := max_le (max_le (hk₁t.trans hkt) restore) start
    linarith
  obtain ⟨m, _, e, hm, he, hc, htm⟩ := post.relay _ _ _
    (fun hf => hx (r.2.faultyAt_mono hk₁t hf)) hacc _ i p hy (List.getElem?_eq_some_iff.mp he₀).1
    ((due le_rfl).trans late) hFD
  have hmi : m ≤ i := by rcases hm with h | ⟨h, -⟩ <;> omega
  have hmt := htm.trans_le (due hmi)
  have hlt : m < i := lt_of_le_of_ne hmi fun h => (h ▸ hmt).not_ge late
  exact ⟨m + 1, hlt, Family.accept_tree hv ⟨hlt.trans len, e, List.mem_of_getElem? he, hc⟩, hmt⟩

open Classical in
/-- **A line held honestly by `ts s + 2Δ` is stamped before the restored cast's freeze.** A block
`D` held by an honest node at a cut by `ts s + 2Δ`, above the call store's finalized block, is
relayed to the caster at a cut before `ts s + 3Δ` (post-stop service), with `D`'s whole line; the
walk input keeps those receipts. -/
theorem restored_line_stamped_of_early_held {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {b₁ : Time} (post : PostStopService r b₁) {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1) (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    {D : Beacon (Fintype.card V)} {x : V} {k : Nat} (hk : k ≤ r.2.events.length)
    (hx : r.2.point.HonestAt x (r.2.cutTime k)) (hDk : D ∈ (Reads.atCut r x k).node.fg.tree)
    (hkt : r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hFD : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key v.signer) i p).F D)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ B ∈ st.tree, st.Anc B D →
      A.targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) := by
  intro y st sp B hB hBD
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨len, hy, -⟩ := honestHeadAt_iff.mp cast
  have hcast : 4 * r.1.ΔAC * v.slot ≤ evtTime r i := (head_cast_sends hv hq hqv).2.2.1
  rw [slot] at hcast
  push_cast at hcast
  obtain ⟨m, hmi, hDm, hmt⟩ := held_before_cast_of_relay clean post hq hqv cast slot hk hx hDk hkt
    (restore.trans (by linarith)) (by linarith) (by linarith) hFD
  have hBD' : Goldilocks.Anc (FGProjection.RunCuts.HeldBlocks r) B D := Goldilocks.Anc.mono
    ((fgBeforeCall_honestBlocks hv len hy).trans honestBlocks_subset_held) hBD
  have hBm : B ∈ (Reads.atCut r y m).node.fg.tree := by
    by_cases h : B = D
    · exact h ▸ hDm
    · exact ((store_anc_of_held_anc (heldBlocks_coherent hv clean.2) hBD' hDm).mem h).1
  have hf : Goldilocks.AC.freeze sp (sp.slot q.time) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    rw [(cast_times hv hq hqv (by omega)).2.1, slot, Nat.add_sub_cancel]
  rw [hf]
  exact cast_pending_stamp_of_early_cut hv len hmi hBm (by linarith) hKeep

/-- **The target block of an honest HEAD above `E`**: held by its honest caster after the cast,
above `E`, and of the HEAD's slot for a cast before its slot's deadline. -/
private theorem supporter_target_above {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {E : Beacon (Fintype.card V)} (hE : E ∈ HonestBlocks r) {b : HeadVote (Fintype.card V)}
    {k : Nat} (hb : EmittedAt r b k) (hEb : RunExtends r ⟨E.root, .pending⟩ b.target) :
    r.2.point.HonestAt (r.2.key b.signer) (evtTime r k) ∧
      ∃ D ∈ (Reads.atCut r (r.2.key b.signer) (k + 1)).node.fg.tree,
        Goldilocks.Anc (HonestBlocks r) E D ∧
        (evtTime r k < 4 * r.1.ΔAC * b.slot + r.1.ΔAC → D.slot = b.slot) := by
  have hv := clean.1
  have hk := emittedAt_lt_length hv hb
  obtain ⟨q, hq, hqb, hon⟩ := emittedAt_iff.mp hb
  have ht := (head_cast_sends hv hq hqb).2.1
  rw [← ht] at hon
  have hsub := store_subset_honestBlocks hv hk hon
  obtain ⟨D, hD, hDr⟩ := emitted_target_held hv hq hqb
  obtain ⟨C, hC, hCr, hEC⟩ := anc_of_runExtends hv clean.2 hE rfl hEb
  have hinj := honestBlocks_root_inj clean
  obtain rfl : C = D := hinj hC (hsub hD) (hCr.trans hDr.symm)
  refine ⟨hon, C, hD, hEC, fun early => ?_⟩
  obtain ⟨B, hB, hBr, hBs⟩ := early_cast_target_slot hv hq hqb (ht ▸ early)
  obtain ⟨B', hB', rfl⟩ := (tally_frame_retained r.2 hv _ k hk q hq).2 hB
  obtain rfl : B' = C := hinj (hsub hB') hC (hBr.trans hCr.symm)
  exact hBs

open Classical in
/-- **At a deadline cast, a named entry is stamped or below a current-slot block.** For a cast
at its slot's deadline `ts (s + 1) + Δ` (the caster's tick), the honest row naming `E` in the
call store was released strictly before the deadline (`signed_row_released_before_deadline`), so its
supporter is older or cast at `ts (s + 1)` (`row_cast_before_deadline`). Its target block `D ⪰ E`
(`supporter_target_above`) is relayed into the call store before the deadline. An older supporter's
caster held `D` by `ts s + Δ`, so its line is stamped (`restored_line_stamped_of_early_held`); the
target of a cast at `ts (s + 1)` is a current-slot block. -/
theorem restored_named_line_at_deadline_cast {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (atDeadline : evtTime r i = 4 * r.1.ΔAC * v.slot + r.1.ΔAC) {E : Beacon (Fintype.card V)}
    (hE : E ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    (hFE : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key v.signer) i p).F E)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree)
    {row : Goldilocks.FG.Att (Fintype.card V)} (hrow : row ∈ Y.fgPayload)
    (hon : HonestRow r i row) (hEr : E.root = row.T)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ B ∈ st.tree, st.Anc B E →
      A.targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
      ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C := by
  intro y st sp B hB hBE
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨len, hy, -⟩ := honestHeadAt_iff.mp cast
  have hst : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv len hy
  -- the row was released strictly before the deadline
  obtain ⟨i', hi', t', o, ht', hsend, ho, hm, hwi'⟩ :=
    signed_row_released_before_deadline hv hq hqv (by omega)
      ((fgBeforeCall_tree_bounds y i p).2 hY) hrow hon
  obtain ⟨b, k, hb, hki', hEb⟩ := released_row_supporter clean hout hsend ho hm hwi'
  obtain ⟨hw, D, hDk, hED, hDs⟩ := supporter_target_above clean (hst hE) hb (hEr ▸ hEb)
  have hk := emittedAt_lt_length hv hb
  have older (h : b.slot ≤ s) : evtTime r k ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
    have h' : (b.slot : Time) ≤ s := by exact_mod_cast h
    have := (emittedAt_time hv hb).2
    change evtTime r k ≤ _ at this
    nlinarith
  have hcases := row_cast_before_deadline hv hb hki' hsend ho hm ht'
  rw [slot] at hcases atDeadline
  push_cast at hcases atDeadline
  have hkt : evtTime r k ≤ 4 * r.1.ΔAC * (s + 1) := by
    rcases hcases with h | ⟨-, h⟩
    · linarith [older (by omega)]
    · exact h.le
  -- post-stop relay brings `D` into the call store before the deadline
  have hFD := hFE.trans hED
  obtain ⟨m, hmi, hDm, -⟩ := held_before_cast_of_relay clean post hq hqv cast slot hk hw hDk hkt
    (restore.trans (by linarith)) (by linarith) atDeadline.ge hFD
  have hDst : D ∈ st.tree :=
    (fgBeforeCall_tree_bounds y i p).1 (Family.fg_blocks_mono hv y hmi hDm)
  have toStore {X : Beacon (Fintype.card V)} (h : Goldilocks.Anc (HonestBlocks r) X D) :
      st.Anc X D := reachable_anc_of_honest_anc (honestBlocks_root_inj clean)
    (reachable_fgBeforeCall (r := r) y i p) hst h hDst
  have hBD := toStore ((Goldilocks.Anc.mono hst hBE).trans hED)
  rcases hcases with h | ⟨hbs, hkt'⟩
  · exact Or.inl (restored_line_stamped_of_early_held clean post hq hqv cast slot restore hk hw hDk
      ((older (by omega)).trans (by linarith)) hFD hKeep B hB hBD)
  · refine Or.inr ⟨D, hDst, toStore hFD, ?_, hBD⟩
    rw [(cast_times hv hq hqv (by omega)).1, slot, ← hbs]
    apply hDs
    rw [hkt', hbs]
    push_cast
    linarith

-- `awake` is part of the statement; the proof does not need it.
set_option linter.unusedVariables false in
open Classical FGProjection.RunCuts in
/-- **The frozen witness at a restored cast** (the `timing` input of
`restored_cast_walk_domain_ready_of`). When `P`'s block `Bx` is not viable, some viable block `W`
above it, bound to `P` when `P` is not PENDING, has its line stamped before the freeze or below a
current-slot block. For a deadline cast, `W` is the honestly named height entry above `Bx`
(`viable_or_named_above`, the rows being comparable with `P` through the live fast locks), whose
line is delivered by `restored_named_line_at_deadline_cast`. Early casts are the input
`earlyCast`. -/
theorem restored_cast_named_line_before_freeze {r : (epbsSystem ep V).Run}
    (clean : CleanRun r) (hfail : FaultyShort r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) (4 * r.1.ΔAC * s) (evtTime r i))
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {P : Node} (fast : OutageLiveFastCompatible r P i)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (earlyCast : evtTime r i < 4 * r.1.ΔAC * v.slot + r.1.ΔAC →
      let st := fgBeforeCall r (r.2.key v.signer) i p
      let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
      ∀ Bx ∈ st.tree, Bx.root = P.root → ¬ st.IsViable Bx →
      ∃ W ∈ st.tree, st.Anc st.F W ∧ st.IsViable W ∧ st.Anc Bx W ∧
        (P.status ≠ .pending → RunExtends r P ⟨W.root, .pending⟩) ∧
        ∀ B ∈ st.tree, st.Anc B W →
          A.targetStamp ⟨B.root, .pending⟩ <
            Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
          ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ Bx ∈ st.tree, Bx.root = P.root → ¬ st.IsViable Bx →
      ∃ W ∈ st.tree, st.Anc st.F W ∧ st.IsViable W ∧ st.Anc Bx W ∧
        (P.status ≠ .pending → RunExtends r P ⟨W.root, .pending⟩) ∧
        ∀ B ∈ st.tree, st.Anc B W →
          A.targetStamp ⟨B.root, .pending⟩ <
            Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
          ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot q.time ∧ st.Anc B C := by
  intro y st sp Bx hBx hBxr hBxv
  have hv := clean.1
  obtain ⟨len, hy, -⟩ := honestHeadAt_iff.mp cast
  rcases (head_cast_sends hv hq hqv).2.2.2.lt_or_eq with hlt | atDeadline
  · exact earlyCast hlt Bx hBx hBxr hBxv
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hst : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv len hy
  have hinj := honestBlocks_root_inj clean
  have ancStore {X Y : Beacon (Fintype.card V)} {x z : Node} (hX : X ∈ st.tree)
      (hY : Y ∈ st.tree) (hx : X.root = x.root) (hz : Y.root = z.root) (h : RunExtends r x z) :
      st.Anc X Y := by
    obtain ⟨Z, hZ, hZr, hXZ⟩ := anc_of_runExtends hv clean.2 (hst hX) hx h
    obtain rfl : Z = Y := hinj hZ (hst hY) (hZr.trans hz.symm)
    exact reachable_anc_of_honest_anc hinj hr hst hXZ hY
  -- rows of the call store are comparable with `P`
  have rows {row} (h : HonestRow r i row) := outage_honest_row_compatible clean fast h
  rcases ProtocolBlocks.viable_or_named_above hr
      (certRows_beforeCall clean hfail ⟨Nat.succ_le_of_lt len, hy⟩ p) hBx
      (fun _ _ row _ hrow _ E hE hEr => (rows hrow).symm.imp (ancStore hE hBx hEr hBxr)
        (ancStore hBx hE hBxr hEr)) with
    hBv | ⟨E, hE, hBxE, hEv, -, -, Y, hY, row, hrow, hon, hrT⟩
  · exact (hBxv hBv).elim
  -- the finalized block is below `P`'s block, hence below `E`
  have hFst : st.F ∈ st.tree := (Store.cache_invariants _ _ _ _ hr).1
  have hFE := (ancStore hFst hBx rfl hBxr floor).trans hBxE
  refine ⟨E, hE, hFE, hEv, hBxE, fun _ => ?_, restored_named_line_at_deadline_cast clean hout post
    hq hqv cast slot restore atDeadline hE (Goldilocks.Anc.mono hst hFE) hY hrow hon hrT.symm hKeep⟩
  -- `P`'s binding: the row naming `E` is comparable with `P`, and `E` is strictly above `Bx`
  rcases rows hon with hPE | hEP
  · exact hrT ▸ hPE
  · have hEBx := ancStore hE hBx hrT.symm hBxr hEP
    have hEq := Goldilocks.Anc.antisymm (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1 hEBx hBxE
    exact (hBxv (hEq ▸ hEv)).elim

end Consensus.EpbsGoldilocks.Correct

end
