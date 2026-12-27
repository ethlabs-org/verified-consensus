module
public import ConsensusLeanTest.Layers.Slots.EpbsRunFinal
import ConsensusLeanTest.Layers.Check.EpbsFinality
import ConsensusLeanTest.Layers.Slots.EpbsAsks
import ConsensusLeanTest.Layers.Slots.EpbsClock
import ConsensusLeanTest.Layers.Slots.EpbsFinality
import ConsensusLeanTest.Layers.Slots.EpbsGrowing
import ConsensusLeanTest.Layers.Slots.EpbsHeard
import ConsensusLeanTest.Layers.Slots.EpbsHealthyProof
import ConsensusLeanTest.Layers.Slots.EpbsReads
import ConsensusLeanTest.Layers.Slots.EpbsReady
import ConsensusLeanTest.Layers.Slots.EpbsRunRecoveryProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.Finalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring

public section

/-! # The final ledger of today's ePBS engine grows: the proof

* **The run on paper grows** (`growing`), and it is renewed before the heal point (`renews`).
* **The leaders are there**: one after the renewal, and four from the submission on, `fgSlots`
  slots apart (`leaders_come`, `leads_at`). So the block of the first of the four is final at every
  node that has the block of the last (`TodayEpbsQuick.finalityGrows`).
* **Every honest node has that block** two delays after the start of its slot, since the voters of
  this slot vote for it (`TodayEpbsQuick.leader_there`).
* **The user reads it** below the finalized block of the node (`mem_final`). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **The transactions of a finalized block are in the final ledger** of a ready reader. -/
private theorem mem_final [Ordered r] (hc : Clean r) {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r) (h0 : 0 < B.slot) {v : V} {T : Nat} {t : Time} (hv : ReadyRead ep r v t) (hT : T % 4 ≠ 1) (hle : time r T ≤ t)
    (h : (⟨⟨B.root⟩, .open⟩ : Spot r) ≤ (knows r v T).root) {x : Tx} (hx : x ∈ decodeTxs B.input) : x ∈ (reads r.2).readAt Output.finalized v t := by
  have hv' := hc.exec
  set i := ((epbsSystem ep V).trace r).endCut t with hi'
  have hi : HonestCut r v i := hv.honestEndCut
  have g : Good (r := r) (r.2.cutTime i) (cutAt r v i) := good_atCut hv' hi.1 (cutTime_pos hv' hi.1) (fun k hk => cutTime_up hv' (i := k + 1) hk hi.1) hi.2
  have hcut : cut r T ≤ i := by
    refine Nat.le_findGreatest List.countP_le_length ?_
    change r.2.cutTime (cut r T) ≤ t
    rcases e : cut r T with _ | k
    · exact hv.1
    have hk : k < cut r T := by omega
    have he := List.getElem?_eq_getElem (hk.trans_le List.countP_le_length)
    refine (evtTime_of_getElem he).trans_le (le_trans ?_ hle)
    exact ((lt_cut hv' he).1 hk).elim le_of_lt fun h => h.1.le
  have hF := fun j => (Goldilocks.Store.cache_invariants _ _ _ _ (reachable_atCut (r := r) v j)).1
  have h2 : (knows r v T).root ≤ (cutAt r v i).root := by
    change (EpbsRun.at r v T).root ≤ _
    rw [at_eq hT]
    exact (later_cuts hv' v hcut).root_le g.honest (hF i) (hF (cut r T))
  obtain ⟨A, hA, e, hAF⟩ := (g.isStore.below_iff (sound hc) (hF i)).1 (open_le.1 (h.trans h2))
  obtain rfl : A = B := (sound hc).coherent.1 (g.honest hA) hB e
  obtain ⟨s, hs⟩ := finalized_onChain_of_store_anc (ep := ep) (r := r) (y := v) (t := t) hAF
  exact tx_mem_readAt_of_onChain (B := eraseBlock A) h0 hs hx

omit [Nonempty V] in
/-- The leaders for the final ledger serve the available one too. -/
private theorem led_available {X : ℕ+} {a b z : Time} (h : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .final X a z) (hb : b + ((3 * ep.fgSlots : Nat) : Time) * (4 * r.1.ΔAC) ≤ z) (hz : z ≤ r.2.horizon) :
    LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X a b := by
  have e : ((epbsAdvert ep).progress .final X).len = (X : Nat) + 3 * ep.fgSlots := by
    change (X : Nat) + max 0 (max ep.fgSlots (max (2 * ep.fgSlots) (max (3 * ep.fgSlots) 0))) = _
    omega
  intro t h0 h1 _
  have h1 : t + ((X : Nat) : Time) * (4 * r.1.ΔAC) ≤ b := h1
  have h2 : t + (((epbsAdvert ep).progress .final X).len : Time) * (4 * r.1.ΔAC) ≤ z := by
    rw [e]
    push_cast at hb ⊢
    linarith
  obtain ⟨u, h3, h4, h5⟩ := h t h0 h2 (h2.trans hz)
  refine ⟨u, h3, h4, fun j hj => ?_⟩
  obtain rfl := List.mem_singleton.1 hj
  exact h5 0 (.head _)

/-- Leaving out others whose vote reaches nobody changes nothing for finality. -/
private theorem heard_growing [Ordered r] {c W η : Time} {e : Today.FinalityRun V (Spot r)} {g z : Nat}
    (G : Today.Growing (committee r c W η) (TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r c W η) (record r) (knows r) (quick r) (run r c W η) (mail r)) (run r c W η) (record r) justified (knows r) (honest r) e g z) :
    Today.Growing (committee r c W η) (TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r c W η) (record r) (knows r) (quick r) (heardRun r c W η) (mail r)) (heardRun r c W η) (record r) justified (knows r) (honest r) e g z := by
  have h1 : (quick r).locked (parts r c W η) (heardRun r c W η) = (quick r).locked (parts r c W η) (run r c W η) := by
    unfold Quick.locked Chain.Parts.locked
    rw [show (parts r c W η).holds (heardRun r c W η) = _ from holds_others]
    rfl
  have h2 : Optimistic.newLocks ep.k ep.c (committee r c W η) (bounds r) (TodayEpbsQuick.fresh ep.k ep.c) (parts r c W η).ballot (quick r) (heardRun r c W η) = Optimistic.newLocks ep.k ep.c (committee r c W η) (bounds r) (TodayEpbsQuick.fresh ep.k ep.c) (parts r c W η).ballot (quick r) (run r c W η) := by
    funext v j
    unfold Optimistic.newLocks
    dsimp only
    rw [heard_stock]
    rfl
  have e : TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r c W η) (record r) (knows r) (quick r) (heardRun r c W η) (mail r) =
      TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r c W η) (record r) (knows r) (quick r) (run r c W η) (mail r) := by
    unfold TodayEpbsQuick.signerLocks
    dsimp only
    congr 1
    funext v j C
    exact congrArg (fun S => ∃ L ∈ S, C ≤ L.block) (congrFun (congrFun h2 v) j)
  rw [e]
  exact { members := fun s x hx => G.members s (hx.imp_right And.left), half := G.half, few := G.few, most := G.most, slots := G.slots, moves := G.moves, newest := G.newest
          signing := { G.signing with } }

/-- **What a healthy run gives for finality**: from a slot `a` on that comes in time, leaders' blocks become final, and all nodes get them. -/
private theorem ripe (hc : Clean r) {X : ℕ+} {gst : Time} {s₀ : Nat} (L : LedRun r X gst s₀) : ∃ _ : Ordered r, ∃ a, InTime r X gst s₀ a ∧
    (∀ s ≥ s₀, time r (4 * s + 2) ≤ r.2.horizon → SlotFine r (catchUp r) (lookAhead r) 0 s) ∧
    (∀ z, time r z ≤ r.2.horizon → Today.Finalizes (outcome r (catchUp r) (lookAhead r) 0) (heardRun r (catchUp r) (lookAhead r) 0) (knows r) (votes r) s₀ a z) ∧
    ∀ s ≥ a, time r (4 * (s + 1) + 2) ≤ r.2.horizon → ∀ p Q, (outcome r (catchUp r) (lookAhead r) 0).onlyLeader s p Q → ∀ v ∈ (run r (catchUp r) (lookAhead r) 0).up (s + 1) 2, Q.block ∈ (run r (catchUp r) (lookAhead r) 0).has v (4 * (s + 1) + 2) := by
  obtain ⟨o, R, some', few, fine, H, a, ha, hren⟩ := renews hc L
  have off := fewOffend gst hc L.healthy
  refine ⟨o, a, ha, fine, fun z hz => ?_, fun s hs hz p Q hQ v hv => ?_⟩
  · exact TodayEpbsQuick.finalityGrows V (Name r) onPayload ep.k ep.c _ slot Slots.Name.root _ (mail r) (record r) justified (knows r) (honest r) (quick r) (votes r) s₀ H a z R some' few (heard_growing (growing hc L hz)) hren
  · obtain ⟨j, N, hN⟩ := TodayEpbsQuick.renewal hren
    exact TodayEpbsQuick.leader_there R (TodayEpbsQuick.setting R some' few off hren) hN hs (fun i h1 h2 => (fine i h1 ((time_mono (by omega)).trans hz)).1) hQ hv

/-- **Transactions reach the final ledger** of every ready reader from the heal point on. -/
theorem engineFinalLive : EngineFinalLive r := by
  intro (X : ℕ+) gst hc ht h hled x t t' hx hle hz v hv
  have hΔ := r.1.ΔAC_pos
  set m := ep.fgSlots with hm
  have hfg : 6 + ep.fgDelay ≤ 4 * m ∧ 7 ≤ 4 * m := by
    have h2 := ep.two_le_fgSlots
    have e : (ep.fgDelay : Nat) = 4 * ep.fgSlots - 6 := rfl
    omega
  set heal := healFrom (epbsAdvert ep) r.2 .final X gst with hheal
  have eh : healFrom (epbsAdvert ep) r.2 .available X gst = heal := rfl
  change max t heal + r.1.ΔAC + ((4 * ((X : Nat) + 3 * m) + 4 : Nat) : Time) * r.1.ΔAC ≤ t' at hle
  change t' ≤ r.2.horizon at hz
  have t1 := le_max_left t heal
  have t2 := le_max_right t heal
  have e1 : ((4 * ((X : Nat) + 3 * m) + 4 : Nat) : Time) * r.1.ΔAC = ((X : Nat) : Time) * (4 * r.1.ΔAC) + ((3 * m : Nat) : Time) * (4 * r.1.ΔAC) + 4 * r.1.ΔAC := by
    push_cast
    ring
  have p1 : 0 ≤ ((X : Nat) : Time) * (4 * r.1.ΔAC) := Int.mul_nonneg (Int.natCast_nonneg _) (by linarith)
  have p2 : 0 ≤ ((3 * m : Nat) : Time) * (4 * r.1.ΔAC) := Int.mul_nonneg (Int.natCast_nonneg _) (by linarith)
  rw [e1] at hle
  -- the run is renewed before the heal point
  obtain ⟨s₀, L⟩ : ∃ s₀, LedRun r X gst s₀ := ledRun ht h (eh ▸ led_available (b := heal) hled (by linarith) le_rfl) (by rw [eh]; linarith)
  obtain ⟨o, a, ⟨ha₀, ha₁, ha₂⟩, fine, fin, there⟩ := ripe hc L
  have by_heal' : ∀ {n}, 4 * s₀ ≤ n → n ≤ 4 * s₀ + 40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 52 → time r n ≤ heal := fun {n} h1 h2 => by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact eh ▸ by_heal L (by omega)
  have hready : max gst 0 + 19 * r.1.ΔAC + 1 ≤ time r (4 * s₀) := L.ready
  have g1 := le_max_left gst 0
  have g2 := le_max_right gst 0
  -- a leader after the renewal
  obtain ⟨n₁, p₁, Q₁, b1, b2, b3, -⟩ := brings (W := lookAhead r) (η := 0) hc (by decide) h.1 (a := a) (by linarith [time_mono (r := r) (show 4 * s₀ ≤ 4 * a by omega)]) L.led (L.ready.trans (time_mono (by omega))) L.reached (fun s hs hh => (fine s (by omega) hh).2) a le_rfl
    (eh ▸ by_heal' (by omega) (by omega))
  -- the four leaders
  have e2 : ((epbsAdvert ep).progress .final X).len = (X : Nat) + 3 * m := by
    change (X : Nat) + max 0 (max m (max (2 * m) (max (3 * m) 0))) = _
    omega
  obtain ⟨n, c1, c2, c3⟩ := leaders_come hled le_rfl (t := max t heal + r.1.ΔAC)
    (max_le (by change max gst 0 + 19 * r.1.ΔAC + 1 ≤ _; linarith [by_heal' (n := 4 * s₀) le_rfl (by omega)]) (by linarith [by_heal' (n := 4 * s₀) le_rfl (by omega)])) (by
      rw [e2]
      push_cast at p2 hle ⊢
      linarith)
  have c2 : time r (4 * (n + 1)) ≤ max t heal + r.1.ΔAC + ((X : Nat) : Time) * (4 * r.1.ΔAC) := c2
  have hsep : n₁ + ep.timeout ≤ n := by
    have := lt_of_time ((by_heal' (n := 4 * (n₁ + ep.timeout)) (by omega) (by omega)).trans_lt (by linarith : heal < time r (4 * (n + 1))))
    omega
  have hend : time r (4 * (n + 3 * m + 1) + 2) ≤ t' - r.1.ΔAC := by
    have e : time r (4 * (n + 3 * m + 1) + 2) = time r (4 * (n + 1)) + ((3 * m : Nat) : Time) * (4 * r.1.ΔAC) + 2 * r.1.ΔAC := by
      unfold time
      push_cast
      ring
    rw [e]
    linarith
  have hlast : time r (4 * (n + 3 * m + 1) + 2) ≤ r.2.horizon := by linarith
  have lead : ∀ j ≤ 3 * m, j ∈ [0, m, 2 * m, 3 * m] → ∃ p Q, (outcome r (catchUp r) (lookAhead r) 0).onlyLeader (n + j) p Q ∧
      ∃ B, B ∈ HonestBlocks r ∧ 0 < B.slot ∧ Q.block = ⟨⟨B.root⟩, .open⟩ ∧ x ∈ decodeTxs B.input := by
    intro j hj hjm
    have h1 : time r (4 * (n + 1)) ≤ time r (4 * (n + j + 1)) := time_mono (by omega)
    obtain ⟨p, Q, q1, -, _, B, -, q2, q3, q4, q5⟩ := leads_at (W := lookAhead r) (η := 0) hc h.1 (n := n + j) (by linarith [by_heal' (n := 4 * s₀) le_rfl (by omega)]) ((time_mono (by omega)).trans hlast) (c3 j hjm) (fine _ (by omega) ((time_mono (by omega)).trans hlast)).2
    exact ⟨p, Q, q1, B, q2, q3, q4, q5 x t (by linarith) hx⟩
  have hfour : ∀ i : Fin 4, ∃ p Q, (outcome r (catchUp r) (lookAhead r) 0).onlyLeader (n + i * m) p Q ∧
      ∃ B, B ∈ HonestBlocks r ∧ 0 < B.slot ∧ Q.block = ⟨⟨B.root⟩, .open⟩ ∧ x ∈ decodeTxs B.input := by
    rintro ⟨i, hi⟩
    refine lead _ (Nat.mul_le_mul_right m (Nat.le_of_lt_succ hi)) ?_
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals simp
  choose p Q q1 q2 using hfour
  -- the reader's node has the last of the four blocks
  have hv : r.2.point.Ready (catchUp r) v t' := hv
  have hup : v ∈ (run r (catchUp r) (lookAhead r) 0).up (n + 3 * m + 1) 2 := by
    have h1 : time r (4 * (n + 3 * m + 1) + 2) ≤ t' := by linarith
    have h2 : max gst 0 ≤ time r (4 * (n + 3 * m + 1) + 0) := by linarith [time_mono (r := r) (show 4 * s₀ ≤ 4 * (n + 3 * m + 1) + 0 by omega)]
    refine .inl ⟨⟨fun hf => hv.1 (r.2.point.faultyAt_mono h1 hf), fun u a' b => ?_⟩, hlast⟩
    have b : u ≤ time r (4 * (n + 3 * m + 1) + 2) := b
    exact h.2.1.2 v u (h2.trans a') (b.trans hlast) fun hf => hv.1 (r.2.point.faultyAt_mono (b.trans h1) hf)
  have hin := there _ (by omega) hlast _ _ (q1 3) v hup
  have key := fin (4 * (n + 3 * m + 1)) ((time_mono (by omega)).trans hlast) n₁ n m p₁ Q₁ p Q le_rfl ht hfg.1 hfg.2 b1 hsep
    (fun i h1 h2 => (fine i h1 ((time_mono (by omega)).trans hlast)).1) b3 q1 v _ hin
  obtain ⟨B, hB, hpos, hQ, hxB⟩ := q2 0
  rw [hQ] at key
  exact mem_final hc hB hpos ⟨(time_nonneg _).trans (hend.trans (by linarith)), hz, hv⟩ (by omega) (hend.trans (by linarith)) key hxB

/-- **A clean run of today's ePBS engine has all certified guarantees of the healthy situation**, for all ledgers, with our latency. -/
theorem engineHealthyCorrect : EngineHealthyCorrect r := fun hc ht =>
  { healthyLive := fun cap g hg X gst h hled => by
      cases cap with
      | final => cases hg; exact engineFinalLive X gst hc ht h hled
      | available => cases hg; exact engineHealthyLive .available X gst (by decide) hc ht h hled
      | stable => cases hg; exact engineHealthyLive .stable X gst (by decide) hc ht h hled
    healedSafe := fun cap g hcap hg X gst h hled => by
      cases cap with
      | final => exact absurd rfl hcap
      | available => cases hg; exact engineHealedSafe .available X gst hcap hc ht h hled
      | stable => cases hg; exact engineHealedSafe .stable X gst hcap hc ht h hled }

end Consensus.Layers.Slots.EpbsRun

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineFinalLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.engineFinalLive

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineHealthyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.engineHealthyCorrect
end
