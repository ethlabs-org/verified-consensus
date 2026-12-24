module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # Locks written before a restored cast in the same event

A tally `q'` that precedes an honest HEAD cast `q` of slot `s` in the same event `i` writes a lock
below its confirmation `x`. It cannot be regular: the regular phase `ts(m+1) + 2Δ` is never in a
voting window `[ts s, ts s + Δ]`. So it is optimistic, of the cast's slot, and its ¾ quorum has a
supporter honest at the event (`optimistic_supporter_emitted`), since fewer than half of the
committee is faulty then (`outage_signer_counts_in_slot`), with target above `x`. The tally read
that supporter from the pool before the event or from an earlier release in the delivered packet,
so it was emitted strictly before `i` (`pre_cast_supporter_emitted_earlier`). The strictly earlier
casts of slots after the restored label are above the origin `P`, hence so is the supporter, and
`P` and the lock target are comparable (`restored_pre_tally_writer_compatible`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **A writer before a restored cast in the same event is comparable with the origin.** -/
theorem restored_pre_tally_writer_compatible {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n) {P : Node}
    {i : Nat} {v : HeadVote (Fintype.card V)} {q q' : Tally (Fintype.card V)}
    (honest : r.2.point.HonestAt (r.2.key v.signer) (evtTime r i))
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (emits : q.emittedHead = some v)
    (hq' : q' ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (late : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot)
    (earlier : ∀ j < i, ∀ u, EmittedAt r u j →
      outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < u.slot → RunExtends r P u.target)
    (pool : ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧
      ((∃ t, (c, t) ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.heads) ∨
        (∃ o x, r.2.events[i]? = some (.deliver (r.2.key v.signer) o (evtTime r i)) ∧
          x ∈ o.parts ∧ x.msg = .data (.ac (.head c)) ∧ Wire.authentic x (.head c)) ∨
        c.slot < v.slot))
    {l : Lock} {x : Node}
    (confirms : Compat.Confirms (Family.params (Reads.atCut r (r.2.key v.signer) i)) q' x)
    (path : LocalExtends (Reads.atCut r (r.2.key v.signer) (i + 1)) l.target x) :
    CompatibleNodes r P l.target := by
  let y := r.2.key v.signer
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨-, -, hvlo, hvhi⟩ := head_cast_sends hv hq emits
  have hi : i < r.2.events.length := emittedAt_lt_length hv (emittedAt_iff.mpr
    ⟨q, hq, emits, (head_cast_sends hv hq emits).2.1 ▸ honest⟩)
  obtain ⟨regular, optimistic⟩ := tallyRead_timing hv hi hq'
  rcases Compat.confirms_iff.mp confirms with ⟨hreg, -⟩ | ⟨hopt, -⟩
  · -- a regular tally is never in a voting window
    exfalso
    have ht := (regular hreg).1
    have h : (v.slot : Time) < q'.slot + 1 + 1 := by nlinarith
    have h' := Int.le_of_lt_add_one h
    nlinarith
  -- an optimistic tally of the cast's slot
  have hq's : q'.slot = v.slot := by
    obtain ⟨lo, hi⟩ := optimistic hopt
    have h : (q'.slot : Time) < v.slot + 1 := by nlinarith
    have h' : (v.slot : Time) < q'.slot + 1 := by nlinarith
    exact_mod_cast le_antisymm (Int.le_of_lt_add_one h) (Int.le_of_lt_add_one h')
  -- fewer than half of the committee is faulty at the event
  let K := r.2.sel (.c1 q'.slot)
  have hcard : K.card = min (Fintype.card V) ep.headSeats :=
    (hv.selValid (.c1 q'.slot)).trans (min_comm ..)
  have hne : K.Nonempty := Finset.card_pos.mp
    (hcard ▸ lt_min (Fintype.card_pos_iff.mpr ⟨y⟩) ep.headSeats_pos)
  have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
  have counts := (outage_signer_counts_in_slot hout q'.slot (evtTime r i)
    (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (i + 1) hi)
    hne (u := evtTime r i) ⟨hq's ▸ hvlo, by rw [hq's]; linarith⟩
    ⟨max_le (evtTime_nonneg hv i) (by nlinarith), le_rfl⟩).2
  have faults : 2 * (K.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) (evtTime r i)).card <
      min (Fintype.card V) ep.headSeats := by
    rw [← hcard]
    refine (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => ?_)).trans_lt counts
    obtain ⟨hk, hf⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hk, Finset.mem_union_right _ (not_not.mp hf)⟩
  -- an honest supporter, whose ballot was emitted strictly before the event
  obtain ⟨hquorum, hsupp⟩ := optimistic_quorum hopt confirms
  obtain ⟨a, -, -, -, has, hxa, ha, hah⟩ :=
    optimistic_supporter_emitted hv hi honest hq' hopt le_rfl faults hquorum hsupp
  obtain ⟨j, hj, hE⟩ := pre_cast_supporter_emitted_earlier hv hi hah
    (guard := (a.slot : Int) - 1) (by omega)
    ((pool a (Finset.mem_union_right _ ha)).2.imp_right (Or.imp_right fun h => by omega))
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) honest
  have hlx : RunExtends r l.target x := runExtends_of_local hsub
    (hsub (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (i + 1))).1).1) path
  exact run_extends_total clean (earlier j hj a hE ((has.trans hq's) ▸ late))
    (runExtends_trans hlx hxa)

end Consensus.EpbsGoldilocks.Correct

end
