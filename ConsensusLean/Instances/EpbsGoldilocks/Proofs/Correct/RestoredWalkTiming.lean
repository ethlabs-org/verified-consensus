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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlotStartAttest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry

/-! # Named entries at a restored cast are stamped before the freeze

An honest row in the call store was released before the HEAD deadline. Its fast lock has an
honest supporter from an earlier slot: a current-slot writer would force the current caster to
have voted already. Post-stop relay therefore delivers the named entry before the freeze, both
at an early cast and at the deadline. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- At the slot-start tick only the writer's own ballot can support a current-slot lock.
With one vote per member, quorum then forces a single member. It can sign from the lock in
that tick, but it has already voted and cannot cast again. With multiple seats per member,
one validator could hold three quarters of the seats and leave another member free to vote. -/
private theorem older_writer (hv : (epbsSystem ep V).Valid r)
    {v b : HeadVote (Fintype.card V)} {m s k i j : Nat} {y w : V} {t : Time}
    {q : Tally (Fintype.card V)} {x : Node} {l : Lock}
    (hw : WrittenBy r l (j + 1) y i q x) (hb : EmittedAt r b k) (hki : k ≤ i)
    (hbs : b.slot = q.slot) (hm : EmittedAt r v m) (hvs : v.slot = s + 1)
    (hjm : j < m) {o : Wire.Object (Fintype.card V)} {a : Goldilocks.FG.Att (Fintype.card V)}
    (hs : r.2.SendsAt w j t) (ho : o ∈ r.2.releasesAt j) (ha : o.msg = .data (.fg a))
    (ht : t < 4 * r.1.ΔAC * v.slot + r.1.ΔAC) : b.slot < v.slot := by
  obtain ⟨hij, hi, hy, hq, -, pool, hx, -⟩ := writtenBy_iff.mp hw
  rcases row_cast_before_deadline hv hb (by omega : k ≤ j) hs ho ha ht with old | ⟨same, start⟩
  · exact old
  exfalso
  have hj := (FGProjection.RunCuts.released_fg_attest r.2 hs ho ha).1
  have bound := (evtTime_mono hv (by omega : i ≤ j) (List.getElem?_eq_some_iff.mp hj).1).trans_eq
    (evtTime_of_getElem hj)
  have lo := start.symm.trans_le (evtTime_mono hv hki hi)
  have eq := fg_release_time_eq_slot_start hs ho ha (lo.trans bound) ht
  have hit := le_antisymm (bound.trans_eq eq) lo
  rw [eq] at hj
  have hqs := hbs.symm.trans same
  rcases Compat.confirms_iff.mp hx with ⟨reg, -⟩ | ⟨-, _, _, sel⟩
  · have := (tallyRead_timing hv hi hq).1 reg
    rw [hqs] at this
    linarith [this.1, r.1.ΔAC_pos]
  have tick : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * v.slot)) := by
    obtain ⟨u, h | ⟨o, h⟩⟩ := Family.sends_iff.mp (Family.sends_of_talliesAt hv hq)
    · exact (evtTime_of_getElem h).symm.trans hit ▸ h
    have lt : i < j := by
      apply lt_of_le_of_ne (by omega)
      rintro rfl; rw [hj] at h; cases h
    have ord := List.pairwise_iff_getElem.mp hv.sorted i j hi (List.getElem?_eq_some_iff.mp hj).1 lt
    rw [(List.getElem?_eq_some_iff.mp h).2, (List.getElem?_eq_some_iff.mp hj).2] at ord
    rcases ord with hlt | ⟨-, hle⟩
    · exact ((evtTime_of_getElem h).symm.trans hit).not_lt hlt |>.elim
    · exact ((by decide : ¬ (2 : Nat) ≤ 1) hle).elim
  rw [hvs] at tick
  let act := Confirmation.actual q.frame {q.heads with held := q.heads.support} x
  have own (c) (hc : c ∈ act) : r.2.key c = y := by
    obtain ⟨u, hu, rfl, -⟩ := Compat.mem_actual hc
    obtain ⟨hus, _, hpool⟩ := readPooled_iff.mp pool u (Finset.mem_union_right _ hu)
    exact slotStart_pool_own hv tick hy hpool (by omega)
  have small : act.card ≤ 1 := Finset.card_le_one.mpr fun c hc d hd =>
    r.2.key.injective ((own c hc).trans (own d hd).symm)
  have quo := Confirmation.actual_quorum_of_optimisticSelect sel .refl
  change 3 * (Family.params (Reads.atCut r y i)).committeeSize ≤ 4 * act.card at quo
  have one : (r.2.sel (.c1 v.slot)).card ≤ 1 := by
    rw [(hv : r.2.ExecutionValid).selValid (.c1 v.slot), min_comm]
    change (Family.params (Reads.atCut r y i)).committeeSize ≤ 1
    omega
  have sig := Finset.card_le_one.mp one b.signer (same ▸ emittedAt_seated hv hb) _
    (emittedAt_seated hv hm)
  obtain ⟨qv, hqv, hev, -⟩ := emittedAt_iff.mp hm
  obtain ⟨A, hCast, hlo, hhi, -⟩ := walkInput_of_head_cast_fresh r hv hqv hev
  obtain ⟨-, -, hsl, -, -, -, -, -, -, -, -, -, -, -, -, -, hne, -, -⟩ := hCast
  have hprev := emitted_le_voted_atCut hv (by omega : k < m) (emittedAt_lt_length hv hm).le hb
  rw [same, sig] at hprev
  rw [← hsl] at hhi hne
  exact hne (le_antisymm hhi (hprev.trans hlo))

/-- The caster of an honest HEAD is honest at the cut after its emission. -/
theorem honestCut_of_emittedAt (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {k : Nat} (h : EmittedAt r a k) : HonestCut r (r.2.key a.signer) (k + 1) := by
  obtain ⟨q, hq, hqa, hh⟩ := emittedAt_iff.mp h
  exact ⟨emittedAt_lt_length hv h, ((head_cast_sends hv hq hqa).2.1.symm ▸ hh :
    r.2.point.HonestAt _ (evtTime r k))⟩

open Classical in
/-- **The supporter behind an honestly released row.** The row's toFG source at its signing
duty is below a live fast lock of the signer; the lock's writer has an honest supporting HEAD
`b`, emitted no later than the release, whose target is above the row's entry. -/
private theorem released_row_supporter (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) {row : Goldilocks.FG.Att (Fintype.card V)}
    {j : Nat} {t : Time} {o : Wire.Object (Fintype.card V)}
    (hs : r.2.SendsAt (r.2.key row.val) j t) (ho : o ∈ r.2.releasesAt j)
    (hm : o.msg = .data (.fg row)) (hwj : r.2.point.HonestAt (r.2.key row.val) (evtTime r j))
    {v : HeadVote (Fintype.card V)} {m s : Nat} (hvoter : EmittedAt r v m) (slot : v.slot = s + 1)
    (hjm : j < m) (early : t < 4 * r.1.ΔAC * v.slot + r.1.ΔAC) :
    ∃ b k, EmittedAt r b k ∧ b.slot ≤ s ∧ RunExtends r ⟨row.T, .pending⟩ b.target := by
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
    obtain ⟨b, -, k, hki, hbs, -, hb, path⟩ := outage_regular_fast_writer_cast hv hout hz hw hfw
      hreg hf (max_le (by positivity) (by nlinarith)) (by linarith) le_rfl
    have := older_writer hv hw hb hki.le hbs hvoter slot hjm hs ho hm early
    exact ⟨b, k, hb, by omega, hrow.trans path⟩
  · obtain ⟨start, ht⟩ := optimistic hopt
    obtain ⟨b, -, k, hki, hbs, -, hb, path⟩ :=
      outage_optimistic_writer_cast_before_deadline hv hout hz hw hopt
        (max_le (by positivity) (by nlinarith)) start le_rfl
    have := older_writer hv hw hb hki hbs hvoter slot hjm hs ho hm early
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

open Classical FGProjection.RunCuts in
/-- The viable entry named above the origin has its entire line stamped before the freeze. -/
theorem restored_cast_named_line_before_freeze {r : (epbsSystem ep V).Run}
    (clean : CleanRun r) (hfail : FaultyShort r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1)
    (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {P : Node} (fast : OutageLiveFastCompatible r P i)
    (floor : RunExtends r ⟨(fgBeforeCall r (r.2.key v.signer) i p).F.root, .pending⟩ P)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let y := r.2.key v.signer
    let st := fgBeforeCall r y i p
    let sp := Family.params (Reads.atCut r y i)
    ∀ Bx ∈ st.tree, Bx.root = P.root → ¬ st.IsViable Bx →
      ∃ W ∈ st.tree, st.Anc st.F W ∧ st.IsViable W ∧ st.Anc Bx W ∧
        (P.status ≠ .pending → RunExtends r P ⟨W.root, .pending⟩) ∧
        ∀ B ∈ st.tree, st.Anc B W →
          A.targetStamp ⟨B.root, .pending⟩ <
            Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) := by
  intro y st sp Bx hBx hBxr hBxv
  have hv := clean.1
  obtain ⟨len, hy, -⟩ := honestHeadAt_iff.mp cast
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
  obtain ⟨j, hji, t, o, ht, hs, ho, hm, hw⟩ := signed_row_released_before_deadline hv hq hqv
    (by omega) ((fgBeforeCall_tree_bounds y i p).2 hY) hrow hon
  have hvoter : EmittedAt r v i :=
    emittedAt_iff.mpr ⟨q, hq, hqv, (head_cast_sends hv hq hqv).2.1 ▸ hy⟩
  obtain ⟨b, k, hb, hbs, path⟩ := released_row_supporter clean hout hs ho hm hw hvoter slot hji ht
  have hk := honestCut_of_emittedAt hv hb
  obtain ⟨qb, hqb, hqb', -⟩ := emittedAt_iff.mp hb
  obtain ⟨D, hD, hDr⟩ := emitted_target_held hv hqb hqb'
  have hED := honest_anc_of_runExtends hv clean.2 path (hst hE) hrT.symm
    (honestBlocks_of_cut hv hk hD) hDr
  have hEk := store_anc_of_held_anc (heldBlocks_coherent hv clean.2)
    (Goldilocks.Anc.mono honestBlocks_subset_held hED) hD
  have hearly : r.2.cutTime (k + 1) ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    refine (emittedAt_time hv hb).2.trans ?_
    have := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hbs)
      (show 0 ≤ 4 * r.1.ΔAC by linarith [r.1.ΔAC_pos])
    linarith [r.1.ΔAC_pos]
  refine ⟨E, hE, hFE, hEv, hBxE, fun _ => ?_, fun B hB hBE => ?_⟩
  -- `P`'s binding: the row naming `E` is comparable with `P`, and `E` is strictly above `Bx`
  · rcases rows hon with hPE | hEP
    · exact hrT ▸ hPE
    have hEBx := ancStore hE hBx hrT.symm hBxr hEP
    have hEq := Goldilocks.Anc.antisymm (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1 hEBx hBxE
    exact (hBxv (hEq ▸ hEv)).elim
  · exact restored_line_stamped_of_early_held clean post hq hqv cast slot restore hk.1 hk.2
      (anc_mem_left hEk hD) hearly (Goldilocks.Anc.mono hst hFE) hKeep B hB hBE

end Consensus.EpbsGoldilocks.Correct

end
