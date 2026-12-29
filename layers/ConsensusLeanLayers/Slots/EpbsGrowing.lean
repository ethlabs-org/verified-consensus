module
public import ConsensusLeanLayers.Combined.TodayBacked
public import ConsensusLeanLayers.Slots.EpbsFinality
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.EpbsRunRecovery
import ConsensusLeanLayers.Check.EpbsWalk
import ConsensusLeanLayers.Slots.EpbsBacked
import ConsensusLeanLayers.Slots.EpbsBackedRuns
import ConsensusLeanLayers.Slots.EpbsBlocks
import ConsensusLeanLayers.Slots.EpbsCarried
import ConsensusLeanLayers.Slots.EpbsHeard
import ConsensusLeanLayers.Slots.EpbsHighest
import ConsensusLeanLayers.Slots.EpbsHonestParent
import ConsensusLeanLayers.Slots.EpbsKeepLocks
import ConsensusLeanLayers.Slots.EpbsMessages
import ConsensusLeanLayers.Slots.EpbsMoves
import ConsensusLeanLayers.Slots.EpbsProposing
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.EpbsHealthySlots
import ConsensusLeanLayers.Slots.EpbsRuns
import ConsensusLeanLayers.Slots.EpbsSignRules
import ConsensusLeanLayers.Slots.EpbsSigns
import ConsensusLeanLayers.Slots.EpbsSituations
import ConsensusLeanLayers.Slots.EpbsViews
import ConsensusLeanLayers.Slots.MapFull
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.StoreNewest
import all ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLeanLayers.Slots.EpbsCatchUp

public section

/-! # A healthy run of today's ePBS engine meets the conditions under which finality grows

`growing` puts together what is proved of its blocks (`EpbsMoves`) and its votes for finality
(`EpbsCarried`, `EpbsHighest`, `EpbsSignRules`), for any quorum rule. New here are four things:

* Voters are more than half of a committee: each member votes, or it is faulty and counts among the
  others (`World.healthyFull`).
* A node's root is the newest finalized block that it knows of (`Reading.newest`).
* Everybody honest is awake (`all_up`), and looks for a block to sign for at every full delay
  (`turns`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run} [Ordered r]

/-- **A node's root is at or above every finalized block that it knows of**, if finality does not rule itself out. -/
theorem root_newest (hc : Faithful r) (ho : (honest r).Nonempty) {till : Time} (hQ : Quorate r till) (v : V) (t : Nat) :
    ∀ b ∈ (EpbsRun.at r v t).has, ∀ p, (record r).final b = some p → p.2 ≤ (knows r v t).root := by
  rintro b ⟨A, hA, e, -⟩ p hp
  obtain ⟨_, g⟩ := good_any hc ho v t
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
  refine open_le.2 (Reading.newest (sound hc) (names_sole hc hQ) g.isStore.reachable g.isStore.sub A hA q ?_)
  rwa [show (⟨A.root⟩ : Name r) = b.block from Slots.Name.ext e]

omit [Nonempty V] [Ordered r] in
/-- Who is honest at the end is honest before. -/
theorem honest_by {t : Nat} (h : time r t ≤ r.2.horizon) : honest r ⊆ honestBy r t := fun _ hu hf => hu (r.2.faultyAt_mono h hf)

omit [Ordered r] in
/-- **Everybody honest is awake** after GST. -/
theorem all_up (c W η : Time) {gst till : Time} (h : Service (epbsAdvert ep) r.2 (lookAhead r) gst till) {s d : Nat} (hg : max gst 0 ≤ time r (4 * s)) (hz : time r (4 * s + d) ≤ till) : honestBy r (4 * s + d) ⊆ (run r c W η).up s d := by
  intro u hu
  refine .inl ⟨⟨hu, fun τ a b => ?_⟩, hz.trans h.within⟩
  have b : τ ≤ time r (4 * s + d) := b
  exact h.awake u τ (hg.trans a) (b.trans hz) fun hf => hu (r.2.point.faultyAt_mono b hf)

omit [Ordered r] in
/-- **Everybody honest looks for a block to sign for at every full delay** after GST. -/
theorem turns (hc : Faithful r) {gst till : Time} (h : Service (epbsAdvert ep) r.2 (lookAhead r) gst till) {t : Nat} {u : V} (hu : u ∈ honestBy r t) (hg : max gst 0 ≤ time r t) (hz : time r t ≤ till) : (votes r).turn u t := by
  have hx : r.2.ExecutionValid := hc.exec
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (hx.tick_total u _ (time_nonneg t) (hz.trans h.within) hu (h.awake u _ hg hz hu))
  obtain ⟨e, he, ℓ, -, hcut, hkind⟩ := CallLog.exists_toFG_call hx hk (Dvd.intro_left _ rfl)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
  exact ⟨k, j, e, ℓ, hk, hj, hcut, hkind⟩

/-- **A healthy run of today's ePBS engine meets the conditions under which finality grows**, for the quorum rule of its chains, from the slot when readers are ready until the time of any step `z` that the run reaches. -/
theorem growing (hc : Faithful r) (ho : (honest r).Nonempty) {till : Time} (hQ : Quorate r till) {X : ℕ+} {gst : Time} {s₀ : Nat} (L : ServiceRun r X gst s₀ till) {z : Nat} (hz : time r z ≤ till) :
    Today.BackedGrowing (committee r (catchUp r) (lookAhead r) 0) (TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r (catchUp r) (lookAhead r) 0) (record r) (knows r) (quick r) (run r (catchUp r) (lookAhead r) 0) (mail r))
      (run r (catchUp r) (lookAhead r) 0) (record r) justified (knows r) (honestBy r) (votes r) (counts r) tested s₀ z := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  have h := L.service
  have hr : max gst 0 + catchUp r + 1 ≤ time r (4 * s₀) := L.ready
  have c12 := catchUp_ge (r := r)
  have le_z : ∀ {t}, t ≤ z → time r t ≤ till := fun h => (time_mono h).trans hz
  have le_h : ∀ {t}, t ≤ z → time r t ≤ r.2.horizon := fun h => (le_z h).trans L.service.within
  have from' : ∀ {t}, 4 * s₀ ≤ t → max gst 0 + catchUp r + 1 ≤ time r t := fun h => hr.trans (time_mono h)
  have hg : max gst 0 ≤ time r (4 * s₀) := by linarith
  have a5 : lookAhead r = 5 * r.1.ΔAC := rfl
  -- voters are more than half
  have half : ∀ s ≥ s₀, 4 * s + 2 ≤ z → (committee r (catchUp r) (lookAhead r) 0 s).ncard < 2 * ((run r (catchUp r) (lookAhead r) 0).voters s).ncard := fun s hs hsz => by
    have c12 := catchUp_ge (r := r)
    have hR := fun s => ready_voter hc (c := catchUp r) (W := lookAhead r) (s := s) 0 (by linarith) (by linarith)
    have h1 := service_majority hc h (from' (by omega) : _ ≤ time r (4 * s)) (le_h hsz)
    have h2 := World.healthyFull (w := epbsToday r (catchUp r) (lookAhead r) 0) le_rfl (by change 0 ≤ lookAhead r; linarith) (hR s (le_h hsz)) (fun v t a b => h.awake v t a (b.trans (le_z hsz))) (from' (by omega)) (le_h hsz)
    have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    change (↑((epbsToday r (catchUp r) (lookAhead r) 0).committee s) : Set V).ncard < 2 * (↑((epbsToday r (catchUp r) (lookAhead r) 0).voters s) : Set V).ncard
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    omega
  exact
    { members := in_committee _ _ _
      half := half
      counted := fun s hs hsz => by
        -- a voter counts, since it stays honest until then
        have h1 := half s hs (by omega)
        obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite ((run r (catchUp r) (lookAhead r) 0).voters s))).1 (by omega)
        refine ⟨u, all_up _ _ _ h (d := 6) (hg.trans (time_mono (by omega))) (le_z hsz) ?_⟩
        refine World.view_honest (World.voter_spec hu).2.1 ((?_ : _ ≤ time r (4 * s + 2) + lookAhead r)) (le_h hsz)
        have h2 := time_add (r := r) (4 * s + 2) 4
        rw [show 4 * s + 6 = 4 * s + 2 + 4 from rfl, h2, a5]
        push_cast
        linarith
      binds := binds hc hQ
      less := fun _ _ h _ hu hf => hu (r.2.point.faultyAt_mono (time_mono h) hf)
      first := fun v t b hb p hd => by
        obtain ⟨a, rfl, n, hn, hu, l, hev, hs⟩ := decided_signed hc hQ.faulty ho hb hd
        exact ⟨n, hn, _, hu, _, ⟨l, a, hev, hs, rfl⟩, rfl, rfl⟩
      most := fun s hs p Q hl S hS => honest_enough hc hQ _ _ _ (le_z hs) hl hS
      slots := fun s p Q hQ => by
        obtain ⟨_, _, _, -, -, -, hB, hs, -, -, rfl⟩ := leader_block hc _ _ _ hQ
        rw [proposal_eq hc hB]
        exact (slot_eq hc ⟨hB, rfl⟩).trans hs
      moves := moves hc ho
      signing :=
        { signedByRules hc ho (H := honestBy r) (fun _ _ hu _ _ hτ hf => hu (r.2.point.faultyAt_mono hτ hf)) _ _ _ with
          awake := fun s d hs _ hd => all_up _ _ _ h (hg.trans (time_mono (by omega))) (le_z hd)
          turns := fun t ht htz u hu => ⟨t, le_rfl, le_rfl, turns hc h hu (hg.trans (time_mono ht)) (le_z htz)⟩
          highest := highest hc ho _ _ _ L hz
          carried := fun s hs p Q hl u hu t ht x hx => carried hc ho _ _ _ h hg (le_z hs) hl hu ht hx }
      newest := fun v t => root_newest hc ho hQ v t }

/-- Leaving out others whose vote reaches nobody changes no lock with which a node signs. -/
theorem heard_locks {c W η : Time} : TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r c W η) (record r) (knows r) (quick r) (heardRun r c W η) (mail r) =
      TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r c W η) (record r) (knows r) (quick r) (run r c W η) (mail r) := by
  have h1 : (quick r).signs (parts r c W η) (heardRun r c W η) = (quick r).signs (parts r c W η) (run r c W η) := by
    unfold Quick.signs Quick.locked Chain.Parts.locked
    rw [show (parts r c W η).holds (heardRun r c W η) = _ from holds_others]
    rfl
  have h2 : Optimistic.newLocks ep.k ep.c (committee r c W η) (bounds r) (TodayEpbsQuick.fresh ep.k ep.c) (parts r c W η).ballot (quick r) (heardRun r c W η) = Optimistic.newLocks ep.k ep.c (committee r c W η) (bounds r) (TodayEpbsQuick.fresh ep.k ep.c) (parts r c W η).ballot (quick r) (run r c W η) := by
    funext v j
    unfold Optimistic.newLocks
    dsimp only
    rw [heard_stock]
    rfl
  unfold TodayEpbsQuick.signerLocks
  dsimp only
  congr 1
  funext v j C
  exact congrArg (fun S => ∃ L ∈ S, C ≤ L.block) (congrFun (congrFun h2 v) j)

/-- Leaving out others whose vote reaches nobody changes nothing for finality. -/
theorem heard_backed {c W η : Time} {e : Today.FinalityRun V (Spot r)} {g z : Nat} {H : Nat → Set V} {enough tested : Spot r → Set V → Prop}
    (G : Today.BackedGrowing (committee r c W η) (TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r c W η) (record r) (knows r) (quick r) (run r c W η) (mail r)) (run r c W η) (record r) justified (knows r) H e enough tested g z) :
    Today.BackedGrowing (committee r c W η) (TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r c W η) (record r) (knows r) (quick r) (heardRun r c W η) (mail r)) (heardRun r c W η) (record r) justified (knows r) H e enough tested g z := by
  rw [heard_locks]
  exact { members := fun s x hx => G.members s (hx.imp_right And.left), half := G.half, counted := G.counted, binds := G.binds, less := G.less, first := G.first, most := G.most, slots := G.slots, moves := G.moves, newest := G.newest
          signing := { G.signing with } }

end Consensus.Layers.Slots.EpbsRun
end
