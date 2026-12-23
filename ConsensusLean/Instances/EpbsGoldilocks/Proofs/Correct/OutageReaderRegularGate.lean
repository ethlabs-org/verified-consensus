module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince

/-! # The gate of a restored regular tally

An honest regular tally of slot `s` is made at the reader's update tick
`d = ts(s) + 6Δ` (`regularTally_native`). The tick's first logged call consumes every HEAD of
slot `s` (`tick_consumes`), and the join condition of the tick bounds every earlier restart by
`ts(s)`, so the reader is awake throughout `[ts(s), d]` (`awake_since_of_restarts`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

-- The proof does not need the reader's honesty `hy`.
set_option linter.unusedVariables false in
/-- **The gate of an honest regular tally**: it is made at the reader's update tick
`d = ts(s) + 6Δ` of its slot `s`, the reader is awake on `[ts(s), d]`, and the tick's first logged
call consumes every HEAD of slot `s`. -/
theorem restored_regular_tally_gate (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hy : r.2.point.HonestAt y (evtTime r j)) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .regular) :
    let s := q.slot
    let d := 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
    r.2.events[j]? = some (.tick y d) ∧ r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) d ∧
      ∃ (e : LogEntry (Family.params (Reads.atCut r y j))), (eventLog r y j)[0]? = some e ∧
        ∀ b : HeadVote (Fintype.card V), b.slot = s → Consumes e (evtTime r j) (.head b) := by
  intro s d
  have hΔ := r.1.ΔAC_pos
  obtain ⟨t, s', hev, hjoin, hslot, ht, hqe⟩ := regularTally_native (y := y) (i := j)
    ((mem_talliesAt_iff hv).trans (by simp only [tallyDelta_eq]))
    (fun {e} he {ℓ} hℓ => eventLog_ac_step r hv he hℓ) hq hk
  have hs : s = s' := by rw [show s = q.slot from rfl, hqe]
  have htd : t = d := by
    rw [hslot] at ht
    rw [ht]
    change 4 * r.1.ΔAC * ((s' + 1 : Nat) : Int) + 2 * r.1.ΔAC =
      4 * r.1.ΔAC * (s : Int) + 6 * r.1.ΔAC
    rw [hs]; push_cast; linarith
  subst htd
  -- every earlier restart is at or before `ts(s)`
  have hrs : ∀ j' < j, ∀ w, r.2.events[j']? = some (.restart y w) → w ≤ 4 * r.1.ΔAC * s := by
    intro j' hj' w hw
    have hle := restart_le_atCut r hv y hj' hw
    have hj := hjoin
    unfold AC.joined at hj
    rw [hslot, ← hs] at hj
    change (Reads.atCut r y j).node.ac.restartTime ≤
      ((4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) : Time) : WithBot Time) at hj
    rw [Nat.cast_succ, add_sub_cancel_right] at hj
    exact WithBot.coe_le_coe.mp (hle.trans hj)
  -- the tick's first logged call consumes every HEAD of slot `s`
  obtain ⟨e, he, -, -, hcons, -⟩ := tick_consumes r hv hev hjoin
  exact ⟨hev, (awake_since_of_restarts hv hev (by positivity) hrs).2, e, he, hcons⟩

end Consensus.EpbsGoldilocks.Correct

end
