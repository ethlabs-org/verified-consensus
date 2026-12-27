module
public import ConsensusLeanTest.Layers.Slots.EpbsFinality
public import ConsensusLeanTest.Layers.Slots.EpbsRunRecovery
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Slots.EpbsBlocks
import ConsensusLeanTest.Layers.Slots.EpbsCarried
import ConsensusLeanTest.Layers.Slots.EpbsHighest
import ConsensusLeanTest.Layers.Slots.EpbsKeepLocks
import ConsensusLeanTest.Layers.Slots.EpbsMessages
import ConsensusLeanTest.Layers.Slots.EpbsMoves
import ConsensusLeanTest.Layers.Slots.EpbsProposing
import ConsensusLeanTest.Layers.Slots.EpbsReady
import ConsensusLeanTest.Layers.Slots.EpbsRunRecoveryProof
import ConsensusLeanTest.Layers.Slots.EpbsSignRules
import ConsensusLeanTest.Layers.Slots.EpbsSituations
import ConsensusLeanTest.Layers.Slots.EpbsViews
import ConsensusLeanTest.Layers.Slots.MapFull
import ConsensusLeanTest.Layers.Slots.MapProof
import ConsensusLeanTest.Layers.Slots.StoreNewest
import all ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A healthy run of today's ePBS engine meets the conditions under which finality grows

`growing` puts together what is proved of its blocks (`EpbsMoves`) and its votes for finality
(`EpbsCarried`, `EpbsHighest`, `EpbsSignRules`). New here are four things:

* Voters are more than half of a committee: each member votes, or it is faulty and counts among the
  others (`World.healthyFull`).
* A node's root is the newest finalized block that it knows of (`Reading.newest`).
* Everybody honest is awake (`all_up`), and looks for a block to sign for at every full delay
  (`turns`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run} [Ordered r]

/-- **A node's root is at or above every finalized block that it knows of**, if few offend. -/
theorem root_newest (hc : Clean r) (ho : (honest r).Nonempty) (few : 3 * {v | (record r).Offends v}.ncard < Nat.card V) (v : V) (t : Nat) :
    ∀ b ∈ (EpbsRun.at r v t).has, ∀ p, (record r).final b = some p → p.2 ≤ (knows r v t).root := by
  rintro b ⟨A, hA, e, -⟩ p hp
  obtain ⟨_, g⟩ := good_any hc ho v t
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
  have few' : 3 * {v | (reading r).record.Offends v}.ncard < Nat.card V := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard ?_ (Set.toFinite _))) few
    rintro v ⟨b, b', h, T, T', hne, h1, h2⟩
    exact ⟨⟨b, .open⟩, ⟨b', .open⟩, h, ⟨T, .open⟩, ⟨T', .open⟩, fun e => hne (congrArg Place.block e), ⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
  refine open_le.2 (Reading.newest (sound hc) few' g.isStore.reachable g.isStore.sub A hA q ?_)
  rwa [show (⟨A.root⟩ : Name r) = b.block from Slots.Name.ext e]

omit [Ordered r] in
/-- **Everybody honest is awake** after GST. -/
theorem all_up (c W η : Time) {gst : Time} (h : Healthy (epbsLeaders ep) (epbsAdvert ep) r.2 gst) {s d : Nat} (hg : max gst 0 ≤ time r (4 * s)) (hz : time r (4 * s + d) ≤ r.2.horizon) : honest r ⊆ (run r c W η).up s d := by
  intro u hu
  have ho : ∀ {τ}, τ ≤ r.2.horizon → r.2.point.HonestAt u τ := fun hτ hf => hu (r.2.faultyAt_mono hτ hf)
  refine .inl ⟨⟨ho hz, fun τ a b => ?_⟩, hz⟩
  have b : τ ≤ time r (4 * s + d) := b
  exact h.2.1.2 u τ (hg.trans a) (b.trans hz) (ho (b.trans hz))

omit [Ordered r] in
/-- **Everybody honest looks for a block to sign for at every full delay** after GST. -/
theorem turns (hc : Clean r) {gst : Time} (h : Healthy (epbsLeaders ep) (epbsAdvert ep) r.2 gst) {u : V} (hu : u ∈ honest r) {t : Nat} (hg : max gst 0 ≤ time r t) (hz : time r t ≤ r.2.horizon) : (votes r).turn u t := by
  have hx : r.2.ExecutionValid := hc.exec
  have ho : r.2.point.HonestAt u (time r t) := fun hf => hu (r.2.faultyAt_mono hz hf)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (hx.tick_total u _ (time_nonneg t) hz ho (h.2.1.2 u _ hg hz ho))
  obtain ⟨e, he, ℓ, -, hcut, hkind⟩ := CallLog.exists_toFG_call hx hk (Dvd.intro_left _ rfl)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
  exact ⟨k, j, e, ℓ, hk, hj, hcut, hkind⟩

/-- **A healthy run of today's ePBS engine meets the conditions under which finality grows**, from the slot when readers are ready until the time of any step `z` that the run reaches. -/
theorem growing (hc : Clean r) {X : ℕ+} {gst : Time} {s₀ : Nat} (L : LedRun r X gst s₀) {z : Nat} (hz : time r z ≤ r.2.horizon) :
    Today.Growing (committee r (catchUp r) (lookAhead r) 0) (TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r (catchUp r) (lookAhead r) 0) (record r) (knows r) (quick r) (run r (catchUp r) (lookAhead r) 0) (mail r))
      (run r (catchUp r) (lookAhead r) 0) (record r) justified (knows r) (honest r) (votes r) s₀ z := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  have h := L.healthy
  have hr : max gst 0 + 19 * r.1.ΔAC + 1 ≤ time r (4 * s₀) := L.ready
  have le_z : ∀ {t}, t ≤ z → time r t ≤ r.2.horizon := fun h => (time_mono h).trans hz
  have from' : ∀ {t}, 4 * s₀ ≤ t → max gst 0 + 19 * r.1.ΔAC + 1 ≤ time r t := fun h => hr.trans (time_mono h)
  have hg : max gst 0 ≤ time r (4 * s₀) := by linarith
  have few := fewOffend gst hc h
  have most := (engineHealthyGood (r := r) gst hc h).1
  have ho : (honest r).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.1 hn, Set.compl_empty, Set.ncard_univ] at most
    omega
  refine ⟨in_committee _ _ _, fun s hs hsz => ?_, few, most.le, fun s p Q hQ => ?_, moves hc ho, ⟨signedByRules hc ho _ _ _, fun s d hs _ hd => ?_, fun u hu t ht htz => ⟨t, le_rfl, le_rfl, turns hc h hu (hg.trans (time_mono ht)) (le_z htz)⟩, highest hc _ _ _ L hz, fun s hs p Q hQ u hu t ht x hx => ?_⟩, fun v t => root_newest hc ho few v t⟩
  · -- voters are more than half
    have c19 : catchUp r = 19 * r.1.ΔAC := rfl
    have a5 : lookAhead r = 5 * r.1.ΔAC := rfl
    have hR := fun s => ready_voter hc (c := catchUp r) (W := lookAhead r) (s := s) 0 (by linarith) (by linarith)
    have hK : ((epbsToday r (catchUp r) (lookAhead r) 0).committee s).Nonempty := by
      have h1 := committee_card hv (catchUp r) (lookAhead r) 0 s
      change (↑((epbsToday r (catchUp r) (lookAhead r) 0).committee s) : Set V).ncard = _ at h1
      rw [Set.ncard_coe_finset] at h1
      have : 2 ≤ (params r).committeeSize := hc.many
      exact Finset.card_pos.1 (by omega)
    have h1 := World.healthy_majority (w := epbsToday r (catchUp r) (lookAhead r) 0) (βK := 1 / 2) le_rfl le_rfl (by change 0 ≤ catchUp r; linarith) (fun s h => hR s h) h.2.1 h.2.2.2 (from' (by omega)) (le_z hsz) hK
    have h2 := World.healthyFull (w := epbsToday r (catchUp r) (lookAhead r) 0) le_rfl (by change 0 ≤ lookAhead r; linarith) (hR s (le_z hsz)) h.2.1 (from' (by omega)) (le_z hsz)
    have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    change (↑((epbsToday r (catchUp r) (lookAhead r) 0).committee s) : Set V).ncard < 2 * (↑((epbsToday r (catchUp r) (lookAhead r) 0).voters s) : Set V).ncard
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    omega
  · obtain ⟨_, _, _, -, -, -, hB, hs, -, -, rfl⟩ := leader_block hc _ _ _ hQ
    rw [proposal_eq hc hB]
    exact (slot_eq hc ⟨hB, rfl⟩).trans hs
  · exact all_up _ _ _ h (hg.trans (time_mono (by omega))) (le_z hd)
  · exact carried hc _ _ _ h hg (le_z hs) hQ hu ht hx

end Consensus.Layers.Slots.EpbsRun
end
