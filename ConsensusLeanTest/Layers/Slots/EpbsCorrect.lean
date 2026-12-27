module
public import ConsensusLeanTest.Layers.Slots.EpbsShownObligations
import ConsensusLeanTest.Layers.Slots.EpbsAsks
import ConsensusLeanTest.Layers.Slots.EpbsBlocks
import ConsensusLeanTest.Layers.Slots.EpbsLedger
import ConsensusLeanTest.Layers.Slots.EpbsPersists
import ConsensusLeanTest.Layers.Slots.EpbsReads
import ConsensusLeanTest.Layers.Slots.EpbsRecord
import ConsensusLeanTest.Layers.Slots.EpbsShows
import ConsensusLeanTest.Layers.Slots.EpbsSituations
import ConsensusLeanTest.Layers.Slots.NamesProof
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # Today's ePBS engine keeps the certified sleepy guarantees

`engineSleepyCorrect` proves `EngineSleepyCorrect` for every clean run. In a sleepy run all slots
are good (`engineSleepyGood`), so what users see is safe and live (`engineShows`), and so are their
ledgers (`EpbsReads`). The outage is in `EpbsPersists`. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **In a run that ends before the first votes are used** every node shows genesis. -/
private theorem shown_start [Ordered r] (hc : Clean r) (ho : (honest r).Nonempty) (h2 : r.2.horizon < time r 2) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i)) : shown r v i = ⊥ := by
  have hv := hc.exec
  have before : ∀ {T}, 2 ≤ T → i ≤ cut r T := fun hT => before_cut hv hi (((cutTime_horizon hv hi).trans_lt h2).trans_le (time_mono hT))
  -- the node has no block but genesis
  have only : ∀ B ∈ (cutAt r v i).fg.tree, (⟨B.root⟩ : Name r) = ⊥ := fun B hB => by
    have hB' : B ∈ (EpbsRun.at r v 2).fg.tree := by
      rw [at_eq (by omega)]
      exact (later_cuts hv v (before le_rfl)).tree hB
    rcases has_start hc ho hB' with h | h
    · exact Slots.Name.ext h
    · by_contra hne
      obtain ⟨_, g⟩ := good_any hc ho v 2
      have h1 := slot_mono hc ho (bot_lt_iff_ne_bot.2 hne)
      rw [slot_eq hc (a := (⟨B.root⟩ : Name r)) ⟨g.honest hB', rfl⟩] at h1
      omega
  obtain ⟨t, g, -⟩ := good_cut hc ho v i
  have hroot : (display r).root v i = ⊥ := Place.ext (only _ (Goldilocks.Store.cache_invariants _ _ _ _ g.fine.reach).1) rfl
  have hrec : (display r).record v i = ⊥ := (congrArg (spot r) (record_first hc v i (before (by omega)))).trans rfl
  have h := (shownRead hc v i hi hh).1.1
  refine le_bot_iff.1 (h.trans (le_of_eq ?_))
  unfold Chain.Display.kept orRoot
  split
  exacts [hrec, hroot]

/-- **Ready users read a safe ledger in a sleepy run.** -/
theorem sleepySafe (hc : Clean r) (h : Sleepy (epbsLeaders ep) (epbsAdvert ep) r.2) : (reads r.2).ReadySafe (catchUp r) .confirmed 0 := by
  obtain ⟨hn, _, few, fine⟩ := engineSleepyGood hc h
  have hW : 4 * r.1.ΔAC ≤ lookAhead r := by linarith [r.1.ΔAC_pos, show lookAhead r = 5 * r.1.ΔAC from rfl]
  rcases lt_or_ge r.2.horizon (time r 2) with h2 | h2
  · have same : ∀ {v i}, i ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime i) → shown r v i = ⊥ := shown_start hc (honest_nonempty hn) h2
    have key : ∀ {u v i j}, i ≤ r.2.events.length → j ≤ r.2.events.length → r.2.point.HonestAt u (r.2.cutTime i) → r.2.point.HonestAt v (r.2.cutTime j) →
        (reads r.2).read .confirmed u i <+: (reads r.2).read .confirmed v j := fun hi hj hu hv => ledgerRead hc _ _ _ _ hi hj hu hv ((same hi hu).trans (same hj hv).symm).le
    exact ⟨fun u v i j hi hj hu hv => .inl (key hi.1 hj.1 hu.1 hv.1), fun v i j hi hij hj hu hv => key hi.1 hj.1 hu.1 hv.1⟩
  obtain ⟨⟨safe, -, -, -⟩, -⟩ := engineShows (catchUp r) (lookAhead r) 0 hc hW (.inl le_rfl) hn few
  refine readySafe hc safe (fun v i hr _ => ⟨fun s _ hs => (fine s ?_).1, Nat.zero_le _, .inl rfl⟩) (.inl rfl)
  rcases Nat.eq_zero_or_pos ((display r).slot i) with h0 | h0
  · obtain rfl : s = 0 := by omega
    exact h2
  · exact (time_mono (by omega)).trans (slot_reached hc hr h0)

/-- **Transactions get in in a sleepy run.** -/
theorem sleepyLive (hc : Clean r) {cap : Capability} (hcap : cap ≠ .final) (X : ℕ+) (h : Sleepy (epbsLeaders ep) (epbsAdvert ep) r.2) (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 cap X 0 r.2.horizon) :
    (reads r.2).TxLive (catchUp r) .confirmed 0 (delays r.2 (4 * X + 9)) := by
  obtain ⟨hn, _, few, fine⟩ := engineSleepyGood hc h
  have hW : 4 * r.1.ΔAC ≤ lookAhead r := by linarith [r.1.ΔAC_pos, show lookAhead r = 5 * r.1.ΔAC from rfl]
  have h0 : time r (4 * 0) = 0 := by unfold time; simp
  obtain ⟨⟨-, -, live, -⟩, -⟩ := engineShows (catchUp r) (lookAhead r) 0 hc hW (.inl le_rfl) hn few
  exact txLive hc live (brings hc hcap h.1 h0.ge hled h0.ge le_rfl fun s _ hs => (fine s hs).2)
    (fun s _ hs => ⟨fun i _ hi => (fine i ((time_mono (by omega)).trans hs)).1, Nat.zero_le _, .inl rfl⟩) h0.le

omit [Fintype V] [DecidableEq V] [Nonempty V] in
/-- Today the available and the stable output are one. -/
private theorem one_output {cap : Capability} {g : epbsSchema.Id} (h : cap ≠ .final) (hg : epbsSchema.output cap = some g) : g = .confirmed := by
  cases cap with
  | final => exact absurd rfl h
  | _ => exact (Option.some.inj hg).symm

variable (r) in
/-- **Every clean run of today's ePBS engine keeps the certified guarantees** of the sleepy and the outage situation, with our latency. -/
theorem engineSleepyCorrect : EngineSleepyCorrect r := fun hc =>
  { sleepySafe := fun cap g h hg hs => by
      rw [one_output h hg]
      exact sleepySafe hc hs
    sleepyLive := fun cap g h hg i hs hled => by
      rw [one_output h hg]
      have := sleepyLive hc h i hs hled
      cases cap with
      | final => exact absurd rfl h
      | _ => exact this
    persists := fun g hg T b₀ b₁ h => by
      rw [one_output (cap := .stable) nofun hg]
      exact persists_of hc h }

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineSleepyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms engineSleepyCorrect

end Consensus.Layers.Slots.EpbsRun
end
