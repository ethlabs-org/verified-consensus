module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Fast and optimistic lock supporters at honest casts

Every lock of an honest cut has a target below an honest HEAD emitted at a strictly earlier
event, and so has every lock in the pre-state of an honest call that casts a HEAD. A regular
fast lock is below a holder of its half-committee score, an earlier cast
(`outage_regular_fast_writer_cast`); an optimistic lock is below a holder of its
three-quarter quorum, emitted no later than the writer. An optimistic lock written earlier in
the casting event is below a strictly earlier cast, since the caster's own ballot is not in
that tally's support (`optimistic_supporter_before_cast`). Carried locks only move down.
Slow locks of honest cuts are an input (`slowCut`); a regular tally never shares an event
with a HEAD cast. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- A fast lock of an honest cut is below a holder's cast, emitted strictly before the cut. -/
private theorem fast_lock_supporter {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) {y : V} {n : Nat} (hy : HonestCut r y n)
    {l : Lock} (hl : l ∈ (Reads.atCut r y n).node.ac.locks) (hf : l.fast = true) :
    ∃ b m, m < n ∧ EmittedAt r b m ∧ RunExtends r l.target b.target := by
  obtain ⟨y, i, q, x, hw, -, hfast⟩ := lock_writer_atCut_fast hv hy.1 hy.2 hl
  obtain ⟨hin, hi, -, hq, -, -, hx, -⟩ := writtenBy_iff.mp hw
  have hz : evtTime r i ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (i + 1) hi
  have hΔ := r.1.ΔAC_pos
  have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
  rcases Compat.confirms_iff.mp hx with ⟨hreg, -⟩ | ⟨hopt, -⟩
  · obtain ⟨p, e, he, hqe⟩ := (mem_talliesAt_iff hv).mp hq
    obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac he hqe
    have ht := logged_regular_time hv he hℓ (tallyDelta_eq e ▸ hqe) hreg
    push_cast at ht
    obtain ⟨_, _, j, hj, _, _, hE, path⟩ := outage_regular_fast_writer_cast hv hout hz hw hfast
      hreg hf (max_le (by positivity) (by nlinarith)) (by linarith) le_rfl
    exact ⟨_, j, hj.trans hin, hE, path⟩
  · obtain ⟨hs, ht, -⟩ := AC.optTally_iff.mp (Family.optimistic_event hv y hq hopt)
    rw [(tally_frame_retained r.2 hv y i hi q hq).1] at hs ht
    have start := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y i))
      (evtTime_nonneg hv i) q.slot).2 (by rw [hs]; rfl)
    change evtTime r i < 4 * r.1.ΔAC * q.slot + 2 * r.1.ΔAC at ht
    obtain ⟨_, _, j, hj, _, _, hE, path⟩ :=
      outage_optimistic_writer_cast_before_deadline hv hout hz hw hopt
        (max_le (by positivity) (by nlinarith)) start le_rfl
    exact ⟨_, j, hj.trans_lt hin, hE, path⟩

/-- The tally that emits a logged HEAD is new in that same entry. -/
private theorem head_tally_delta {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {i p : Nat} {v : HeadVote (Fintype.card V)} (h : HonestHeadAt r y i p v) :
    ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ q ∈ tallyDelta e, q.emittedHead = some v := by
  obtain ⟨-, -, e, he, ℓ, hcut, em, hem, hm⟩ := honestHeadAt_iff.mp h
  obtain ⟨self, hs⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hcut
  replace hem := (congrArg (em ∈ ·.2) hs).mpr hem
  obtain ⟨A, hA, ys, hys⟩ := AC.head_input_tallies hem hm
  rw [hA] at hem hs
  obtain ⟨q, hrp, hqv, -⟩ := AC.tryHead_head_tally hem hm
  obtain ⟨qs, hqs⟩ := tryHead_tallies_append hem
  have hpost : e.acPost.tallies = (qs ++ q :: ys) ++ e.acPre.tallies :=
    (congrArg (·.1.tallies) hs).symm.trans (by simp [hqs, hrp, hys])
  refine ⟨e, he, q, ?_, hqv⟩
  rw [tallyDelta_eq, hpost, List.length_append, Nat.add_sub_cancel, List.take_left]
  simp

/-- An optimistic tally of an entry before an honest cast does not count the cast's own ballot:
tallies of an earlier entry come first in the event's tally list. -/
private theorem own_head_absent_of_entry_lt {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {y : V} {i p' p : Nat} {v : HeadVote (Fintype.card V)}
    (cast : HonestHeadAt r y i p v) {e' : LogEntry (Family.params (Reads.atCut r y i))}
    (he' : (eventLog r y i)[p']? = some e') (hlt : p' < p) {q : Tally (Fintype.card V)}
    (hq : q ∈ tallyDelta e') (hk : q.kind = .optimistic) : v ∉ q.heads.support := by
  obtain ⟨e, he, Q, hQ, hQv⟩ := head_tally_delta hv cast
  let new (es : List (LogEntry (Family.params (Reads.atCut r y i)))) :=
    es.flatMap fun e => (tallyDelta e).reverse
  have split : Reads.talliesAt r y i = new ((eventLog r y i).take p) ++
      new ((eventLog r y i).drop p) := by
    rw [← List.flatMap_append, List.take_append_drop, talliesAt_eq_eventLog hv]
  have mem {es : List _} {n e q} (he : es[n]? = some e) (hq : q ∈ tallyDelta e) : q ∈ new es :=
    List.mem_flatMap.mpr ⟨e, List.mem_of_getElem? he, List.mem_reverse.mpr hq⟩
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp
    (mem ((List.getElem?_take_of_lt hlt).trans he') hq)
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp
    (mem (es := (eventLog r y i).drop p) (n := 0) (by simpa using he) hQ)
  have haL := (List.getElem?_eq_some_iff.mp ha).1
  refine own_head_absent_of_tally_lt hv (honestHeadAt_iff.mp cast).2.1 (Q := Q) ?_ hQv
    (split ▸ (List.getElem?_append_left haL).trans ha) (Nat.lt_add_right c haL) hk
  rw [split, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact hc

open Classical in
/-- **Every honest lock, and every lock before an honest cast, is below an earlier honest
HEAD**, given the same for the slow locks of honest cuts (`slowCut`). -/
theorem restored_lock_supporters {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁)
    (slowCut : ∀ (y : V) (i : Nat), HonestCut r y i →
      ∀ l ∈ (Reads.atCut r y i).node.ac.locks, l.fast = false →
      ∃ (b : HeadVote (Fintype.card V)) (m : Nat), m < i ∧ EmittedAt r b m ∧
        RunExtends r l.target b.target) :
    (∀ y i, HonestCut r y i → ∀ l ∈ (Reads.atCut r y i).node.ac.locks,
      ∃ b m, m < i ∧ EmittedAt r b m ∧ RunExtends r l.target b.target) ∧
    ∀ (y : V) (i p : Nat) (v : HeadVote (Fintype.card V)), HonestHeadAt r y i p v →
      ∀ e : LogEntry (Family.params (Reads.atCut r y i)), (eventLog r y i)[p]? = some e →
      ∀ l ∈ e.acPre.locks, ∃ b m, m < i ∧ EmittedAt r b m ∧ RunExtends r l.target b.target := by
  have hv := clean.1
  have atCut (y : V) (i : Nat) (hy : HonestCut r y i) :
      ∀ l ∈ (Reads.atCut r y i).node.ac.locks,
      ∃ b m, m < i ∧ EmittedAt r b m ∧ RunExtends r l.target b.target := by
    intro l hl
    cases hf : l.fast
    · exact slowCut y i hy l hl hf
    · exact fast_lock_supporter hv hout hy hl hf
  refine ⟨atCut, fun y i p v cast e he l hl => ?_⟩
  obtain ⟨hi, honest, -⟩ := honestHeadAt_iff.mp cast
  have hy : HonestCut r y (i + 1) := ⟨hi, honest⟩
  have hE := emittedAt_of_honestHeadAt hv cast
  rcases entry_lock_origin hv hy he hl with ⟨k, hk, hlk⟩ |
    ⟨p', hp', x, ⟨e', he', ℓ, hℓ, ⟨q, hq, hreg, -⟩ | ⟨U, hU, hsel⟩⟩, hlx⟩
  · obtain ⟨b, m, hm, hb, hkb⟩ := atCut y i (honestCut_of_le hv (Nat.le_succ i) hy) k hk
    exact ⟨b, m, hm, hb, hlk.trans hkb⟩
  · -- a regular tally runs at `+2Δ` of a slot, a HEAD cast in its slot's first `Δ`
    exfalso
    obtain ⟨lo, hi'⟩ := emittedAt_time hv hE
    have ht := logged_regular_time hv he' hℓ hq hreg
    change r.2.cutTime (i + 1) = _ at ht
    rw [ht] at lo hi'
    have hΔ := r.1.ΔAC_pos
    push_cast at lo hi'
    have h : (v.slot : Time) < q.slot + 1 + 1 := by nlinarith
    have h' := Int.le_of_lt_add_one h
    nlinarith
  · obtain ⟨q, hq, hqe, hk, hF, ht, hs, hh, -⟩ := optimistic_quorum_at_call hv he' hℓ hU hsel
    have hx : Compat.Confirms (Family.params (Reads.atCut r y i)) q x :=
      Compat.confirms_iff.mpr (Or.inr ⟨hk, _, _, by rw [hh, hs, hF, ht]; exact hsel⟩)
    obtain ⟨b, m, hm, hb, -, hxb⟩ := optimistic_supporter_before_cast hv
      (outage_optimistic_committee_budget hv hout) (Nat.zero_le _) hq hk honest hx hE le_rfl
      (fun _ => own_head_absent_of_entry_lt hv cast he' hp' hqe hk)
    exact ⟨b, m, hm, hb, hlx.trans hxb⟩

end Consensus.EpbsGoldilocks.Correct

end
