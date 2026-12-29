module
public import ConsensusLeanLayers.Slots.EpbsAgree
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.EpbsShownObligations
import ConsensusLeanLayers.Slots.EpbsAsks
import ConsensusLeanLayers.Slots.EpbsBlocks
import ConsensusLeanLayers.Slots.EpbsHealthySlots
import ConsensusLeanLayers.Slots.EpbsLedger
import ConsensusLeanLayers.Slots.EpbsPersists
import ConsensusLeanLayers.Slots.EpbsReads
import ConsensusLeanLayers.Slots.EpbsRelay
import ConsensusLeanLayers.Slots.EpbsRecord
import ConsensusLeanLayers.Slots.EpbsRuns
import ConsensusLeanLayers.Slots.EpbsShows
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # Today's ePBS engine keeps the certified sleepy guarantees

`sleepyRun_of` has them for any quorum rule by which the faulty decide nothing alone, and
`engineSleepyCorrect` for every clean run. In a sleepy run all slots are good (`sleepy_good`), so
what users see is safe and live (`users_see`), and so are their ledgers (`EpbsReads`). The outage is
in `EpbsPersists`. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **In a run that ends before the first votes are used** every node shows genesis. -/
private theorem shown_start [Ordered r] (hc : Faithful r) (ho : (honest r).Nonempty) (h2 : r.2.horizon < time r 2) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i)) : shown r v i = ⊥ := by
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
  have h := (shown_read hc hi hh).1.1
  refine le_bot_iff.1 (h.trans (le_of_eq ?_))
  unfold Chain.Display.kept orRoot
  split
  exacts [hrec, hroot]

/-- **Ready users agree on blocks and on payloads in a sleepy run**, whatever its quorum rule. -/
theorem sleepyAgree (hc : Faithful r) (hF : NoneAlone r) (h : Sleepy (epbsAdvert ep) r.2) : ReadsAgree r 0 := by
  obtain ⟨hn, _, few, fine⟩ := sleepy_good hc h
  have hW : 4 * r.1.ΔAC ≤ lookAhead r := by linarith [r.1.ΔAC_pos, show lookAhead r = 5 * r.1.ΔAC from rfl]
  rcases lt_or_ge r.2.horizon (time r 2) with h2 | h2
  · have same : ∀ {v i}, i ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime i) → shown r v i = ⊥ := shown_start hc (honest_nonempty hn) h2
    have key : ∀ {u v i j}, ReadyCut r u i → ReadyCut r v j → RunExtends r (confirmedReadAtCut r u i) (confirmedReadAtCut r v j) := fun hu hv => extends_mono hc ⟨hv.1, hv.2.1⟩ ((same hu.1 hu.2.1).trans (same hv.1 hv.2.1).symm).le
    exact ⟨fun u v i j _ _ hu hv => .inl (key hu hv), fun v i j _ _ hu hv => key hu hv⟩
  obtain ⟨⟨safe, -, -, -⟩, -⟩ := users_see hc (honest_nonempty hn) hF hW (.inl le_rfl) few
  refine readsAgree hc safe (fun v i hr _ => ⟨fun s _ hs => (fine s ?_).1, Nat.zero_le _, .inl rfl⟩) (.inl rfl)
  rcases Nat.eq_zero_or_pos ((display r).slot i) with h0 | h0
  · obtain rfl : s = 0 := by omega
    exact h2
  · exact (time_mono (by omega)).trans (slot_reached hc hr h0)

/-- **So they read a safe ledger.** -/
theorem sleepySafe (hc : Faithful r) (hF : NoneAlone r) (h : Sleepy (epbsAdvert ep) r.2) : (reads r.2).ReadySafe (catchUp r) .confirmed 0 := (sleepyAgree hc hF h).readySafe hc

/-- **Transactions get in in a sleepy run**, if good slots recur. They may stop 5 delays before the end. -/
theorem sleepyLive (hc : Faithful r) (hF : NoneAlone r) {N : ℕ+} (h : Sleepy (epbsAdvert ep) r.2) {b : Time} (good : GoodSlotsOn r.2 N 0 b) (hb : r.2.horizon ≤ b + 5 * r.1.ΔAC) :
    (reads r.2).TxLive (catchUp r) .confirmed 0 (delays r.2 (4 * N + 12)) := by
  obtain ⟨hn, _, few, fine⟩ := sleepy_good hc h
  have hΔ := r.1.ΔAC_pos
  have hW : 4 * r.1.ΔAC ≤ lookAhead r := by linarith [show lookAhead r = 5 * r.1.ΔAC from rfl]
  have h0 : time r (4 * 0) = 0 := by unfold time; simp
  have ho := honest_nonempty hn
  exact txLive hc (payloads_get_in hc ho hF hW (.inl le_rfl) few) good
    (fun n _ hz => filled hc ho hW (prompt_of_psync h.1) (time_nonneg _) hz (fine n ((time_mono (by omega)).trans hz)).2)
    (fun s _ hs => ⟨fun i _ hi => (fine i ((time_mono (by omega)).trans hs)).1, Nat.zero_le _, .inl rfl⟩) h0.le le_rfl hb

omit [Fintype V] [DecidableEq V] [Nonempty V] in
/-- Today the available and the stable output are one. -/
private theorem one_output {cap : Capability} {g : epbsSchema.Id} (h : cap ≠ .final) (hg : epbsSchema.output cap = some g) : g = .confirmed := by
  cases cap with
  | final => exact absurd rfl h
  | _ => exact (Option.some.inj hg).symm

/-- **The certified guarantees of the sleepy and the outage situation**, for any quorum rule by which the faulty decide nothing alone. -/
theorem sleepyRun_of (hc : Faithful r) {sleepy : Prop} {outage : Time → Time → Time → Prop} (h1 : sleepy → Sleepy (epbsAdvert ep) r.2 ∧ NoneAlone r)
    (h2 : ∀ T b₀ b₁, outage T b₀ b₁ → Consensus.Outage (epbsAdvert ep) r.2 T b₀ b₁ ∧ NoneAlone r) :
    (∀ cap g, cap ≠ .final → epbsSchema.output cap = some g → sleepy → (reads r.2).ReadySafe (delays r.2 (epbsAdvert ep).params.catchUp) g 0) ∧
      ∀ N, SleepyRun (epbsLeaders ep) (epbsTxAdvert ep N) r.2 (sleepy ∧ GoodSlotsOn r.2 N 0 r.2.horizon) outage := by
  have safe : ∀ cap g, cap ≠ .final → epbsSchema.output cap = some g → sleepy → (reads r.2).ReadySafe (delays r.2 (epbsAdvert ep).params.catchUp) g 0 := fun cap g h hg hs => by
    rw [one_output h hg]
    exact Consensus.Layers.Slots.EpbsRun.sleepySafe hc (h1 hs).2 (h1 hs).1
  refine ⟨safe, fun N => ⟨fun cap g h hg hs => safe cap g h hg hs.1, fun cap g h hg i hs _ => ?_, fun g hg T b₀ b₁ h => ?_⟩⟩
  · rw [one_output h hg]
    have := Consensus.Layers.Slots.EpbsRun.sleepyLive hc (h1 hs.1).2 (h1 hs.1).1 hs.2 (le_add_of_nonneg_right (mul_nonneg (by norm_num) r.1.ΔAC_pos.le))
    cases cap with
    | final => exact absurd rfl h
    | _ => exact this
  · rw [one_output (cap := .stable) nofun hg]
    exact persists_of hc (h2 _ _ _ h).2 (h2 _ _ _ h).1

variable (r) in
/-- **Every clean run of today's ePBS engine keeps the certified guarantees** of the sleepy and the outage situation. -/
theorem engineSleepyCorrect : EngineSleepyCorrect r := fun hc =>
  sleepyRun_of hc (fun h => ⟨h, noneAlone_of hc (sleepy_good hc h).1⟩) fun _ _ _ h => ⟨h, noneAlone_of hc (outage_good hc h).1⟩

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineSleepyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms engineSleepyCorrect

end Consensus.Layers.Slots.EpbsRun
end
