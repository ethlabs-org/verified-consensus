module
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLeanLayers.Slots.Changing
public import ConsensusLeanLayers.Slots.EpbsHealthy
public import ConsensusLeanLayers.Slots.EpbsQuorum
import ConsensusLeanLayers.Slots.ChangingStores
import ConsensusLeanLayers.Slots.EpbsHealthyProof
import ConsensusLeanLayers.Slots.EpbsReads
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.EpbsRunFinalProof
import ConsensusLeanLayers.Slots.EpbsRunRecoveryProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import Mathlib.Tactic.Ring
import ConsensusLeanLayers.Slots.EpbsCatchUp
import ConsensusLeanLayers.Check.TodayFinalityProof

public section

/-! # Leaders' blocks become final in today's ePBS engine

`LeadersFinal` for a healthy run of the engine with any quorum rule, from its run on paper
(`EpbsRun.ripe`):

* **The windows** are those of the final ledger: four leaders, `fgSlots` slots apart. The chain
  gains three heights between them, and nodes with the block of the last have finalized that of the
  first.
* **Leaders build on each other**, since from then on all vote for the block of a sole leader. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain Epbs TodayEpbs Changing

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- `B` is the block of a sole leader. -/
def LedBlock (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop :=
  ∃ _ : Ordered r, ∃ n p Q, (outcome r (catchUp r) (lookAhead r) 0).onlyLeader n p Q ∧ B.slot = n + 1 ∧ Q.block = ⟨⟨B.root⟩, .open⟩

/-- **In a healthy run of today's ePBS engine leaders' blocks become final**, with the certified latency. -/
theorem leadersFinal (hc : Faithful r) (hQ : Quorate r) (ht : 2 * ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) {X : ℕ+} {gst : Time} (h : Consensus.Dynamic.HealthyService (epbsAdvert ep) r.2 gst)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .final X (readyFrom (epbsAdvert ep) r.2 gst) r.2.horizon) :
    LeadersFinal (epbsAdvert ep) (epbsHost ep (pubOf r.1) Fintype.card_pos) r.2 X gst (LedBlock r) := by
  have hΔ := r.1.ΔAC_pos
  set m := ep.fgSlots with hm
  have hfg : 6 + ep.fgDelay ≤ 4 * m ∧ 7 ≤ 4 * m := by
    have h2 := ep.two_le_fgSlots
    have e : (ep.fgDelay : Nat) = 4 * ep.fgSlots - 6 := rfl
    omega
  set heal := healFrom (epbsAdvert ep) r.2 .final X gst with hheal
  have eh : healFrom (epbsAdvert ep) r.2 .available X gst = heal := rfl
  have el : delays r.2 ((epbsAdvert ep).params.latency .final X) = ((X : Nat) : Time) * (4 * r.1.ΔAC) + ((3 * m : Nat) : Time) * (4 * r.1.ΔAC) + r.1.ΔAC := by
    change ((4 * ((X : Nat) + 3 * m) + 1 : Nat) : Time) * r.1.ΔAC = _
    push_cast
    ring
  have p1 : 0 ≤ ((X : Nat) : Time) * (4 * r.1.ΔAC) := Int.mul_nonneg (Int.natCast_nonneg _) (by linarith)
  have p2 : 0 ≤ ((3 * m : Nat) : Time) * (4 * r.1.ΔAC) := Int.mul_nonneg (Int.natCast_nonneg _) (by linarith)
  have et : ∀ s : Nat, (epbsHost ep (pubOf r.1) Fintype.card_pos).P.slotTime s = time r (4 * s) := fun s => by
    change 4 * r.1.ΔAC * (s : Time) = ((4 * s : Nat) : Time) * r.1.ΔAC
    push_cast
    ring
  have g2 := le_max_right gst 0
  -- the run is renewed before the heal point
  have start : heal + ((3 * m : Nat) : Time) * (4 * r.1.ΔAC) ≤ r.2.horizon → ∃ s₀, ServiceRun r X gst s₀ r.2.horizon := fun hb =>
    serviceRun ⟨by omega, ht.2⟩ (whole h) (eh ▸ led_available (b := heal) hled hb le_rfl) (by rw [eh]; linarith)
  refine ⟨Goldilocks.TableRule.finalWindows_iff.2 fun t hq hh ⟨v₀, hv₀⟩ => ?_, fun hh => Goldilocks.TableRule.chained_iff.2 ?_⟩
  · rw [el] at hh hv₀ ⊢
    set t' := t + (((X : Nat) : Time) * (4 * r.1.ΔAC) + ((3 * m : Nat) : Time) * (4 * r.1.ΔAC) + r.1.ΔAC) with ht'
    obtain ⟨s₀, L⟩ := start (by linarith)
    obtain ⟨o, a, ⟨ha₀, ha₁, ha₂⟩, fine, fin, there, line⟩ := ripe hc hQ L
    rw [Today.resetSlots_eq] at ha₁
    have by_heal' : ∀ {n}, 4 * s₀ ≤ n → n ≤ 4 * s₀ + 24 * ep.k + 20 * ep.timeout + 36 * (X : Nat) + 60 → time r n ≤ heal := fun {n} h1 h2 => by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h1
      exact eh ▸ by_heal L (by omega)
    have hready : max gst 0 + catchUp r + 1 ≤ time r (4 * s₀) := L.ready
    have c12 := catchUp_ge (r := r)
    have g1 := le_max_left gst 0
    have g3 := by_heal' (n := 4 * s₀) le_rfl (by omega)
    -- a leader after the renewal
    obtain ⟨n₁, p₁, Q₁, b1, b2, b3, -⟩ := (brings (W := lookAhead r) (η := 0) hc (by decide) (a := a) L.led (L.ready.trans (time_mono (by omega))) L.reached (fun s hs hh => (fine s (by omega) hh).2)).next le_rfl
      (eh ▸ by_heal' (by omega) (by omega))
    -- the four leaders
    have e2 : ((epbsAdvert ep).progress .final X).len = (X : Nat) + 3 * m := by
      change (X : Nat) + max 0 (max m (max (2 * m) (max (3 * m) 0))) = _
      omega
    obtain ⟨n, c1, c2, c3⟩ := leaders_come hled le_rfl (t := t)
      (max_le (by change max gst 0 + catchUp r + 1 ≤ _; linarith) (by linarith)) (by
        rw [e2]
        refine le_trans ?_ hh
        rw [ht']
        push_cast
        linarith)
    have c2 : time r (4 * (n + 1)) ≤ t + ((X : Nat) : Time) * (4 * r.1.ΔAC) := c2
    have hsep : n₁ + ep.timeout ≤ n := by
      have := lt_of_time ((by_heal' (n := 4 * (n₁ + ep.timeout)) (by omega) (by omega)).trans_lt (by linarith : heal < time r (4 * (n + 1))))
      omega
    have e3 : time r (4 * (n + 3 * m + 1)) = time r (4 * (n + 1)) + ((3 * m : Nat) : Time) * (4 * r.1.ΔAC) := by
      unfold time
      push_cast
      ring
    have e4 : time r (4 * (n + 3 * m) + 5) = time r (4 * (n + 3 * m + 1)) + r.1.ΔAC := by
      unfold time
      push_cast
      ring
    have hend : time r (4 * (n + 3 * m) + 5) ≤ t' := by rw [e4, e3]; linarith
    have hlast := hend.trans hh
    -- they are at `0`, `m`, `2 m` and `3 m`
    set O : Set Nat := {j | ∃ i : Fin 4, j = i * m}
    have hT : Today.Timely O m ep.timeout := .four (by omega) (by omega)
    have o3 : 3 * m ∈ O := ⟨3, rfl⟩
    have top : ∀ j ∈ O, j ≤ 3 * m := by
      rintro _ ⟨i, rfl⟩
      exact Nat.mul_le_mul_right m (by omega)
    have led : ∀ j ∈ O, ∃ p Q B, (outcome r (catchUp r) (lookAhead r) 0).onlyLeader (n + j) p Q ∧ B ∈ HonestBlocks r ∧ B.slot = n + j + 1 ∧ Q.block = ⟨⟨B.root⟩, .open⟩ := fun j hj => by
      have := top j hj
      obtain ⟨p, Q, q1, -, B, -, q2, q3, q4, -⟩ := led_block (W := lookAhead r) (η := 0) hc (n := n + j) ((time_mono (by omega)).trans hlast) (c3 _ (by
        obtain ⟨⟨i, hi⟩, rfl⟩ := hj
        change i * m ∈ [0, m, 2 * m, 3 * m]
        obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        all_goals simp)) (fine _ (by omega) ((time_mono (by omega)).trans hlast)).2
      exact ⟨p, Q, B, q1, q2, q3, q4⟩
    have led : ∀ j, ∃ p Q B, j ∈ O → (outcome r (catchUp r) (lookAhead r) 0).onlyLeader (n + j) p Q ∧ B ∈ HonestBlocks r ∧ B.slot = n + j + 1 ∧ Q.block = ⟨⟨B.root⟩, .open⟩ := fun j => by
      by_cases hj : j ∈ O
      · obtain ⟨p, Q, B, h⟩ := led j hj
        exact ⟨p, Q, B, fun _ => h⟩
      · obtain ⟨p, Q, B, -⟩ := led _ o3
        exact ⟨p, Q, B, fun h => absurd h hj⟩
    choose p Q B lead using led
    -- every ready reader's node has the last of the four blocks
    have hin : ∀ v, r.2.point.Ready (catchUp r) v t' → ReadyRead ep r v t' ∧ (Q (3 * m)).block ∈ (run r (catchUp r) (lookAhead r) 0).has v (4 * (n + 3 * m) + 5) := fun v hv => by
      refine ⟨⟨(time_nonneg _).trans hend, hh, hv⟩, there _ (by omega) hlast _ _ (lead _ o3).1 v (.inl ⟨⟨fun hf => hv.1 (r.2.point.faultyAt_mono hend hf), fun u a' b => ?_⟩, hlast⟩)⟩
      have h2 : max gst 0 ≤ time r (4 * (n + 3 * m) + 0) := by linarith [time_mono (r := r) (show 4 * s₀ ≤ 4 * (n + 3 * m) + 0 by omega)]
      have b : u ≤ time r (4 * (n + 3 * m) + 5) := b
      exact h.2.1 v u (h2.trans a') (b.trans hlast) fun hf => hv.1 (r.2.point.faultyAt_mono (b.trans hend) hf)
    obtain ⟨up, M, hM, key⟩ := fin (4 * (n + 3 * m + 1)) ((time_mono (by omega)).trans hlast) n₁ n m (3 * m) O p₁ Q₁ p Q le_rfl hT top hfg.1 hfg.2 b1 hsep (fun i h1 h2 => (fine i h1 ((time_mono (by omega)).trans hlast)).1) b3 fun j hj => (lead j hj).1
    replace key := (key _ o3 (top M hM)).2
    have le : ∀ j ∈ O, (⟨(B j).root⟩ : Name r) ≤ ⟨(B (3 * m)).root⟩ := fun j hj => by
      rcases (top j hj).eq_or_lt with rfl | hlt
      · exact le_rfl
      have := line (n + j) (by omega) (n + 3 * m) (by omega) ((time_mono (by omega)).trans hlast) _ _ _ _ (lead j hj).1 (lead _ o3).1
      rwa [(lead j hj).2.2.2, (lead _ o3).2.2.2, open_le] at this
    -- the store of one of them
    obtain ⟨R, hR⟩ := hin v₀ hv₀
    obtain ⟨g, l, -⟩ := reads_later hc R (T := 4 * (n + 3 * m) + 5) hend
    obtain ⟨D, hD, e, -⟩ := l.has hR
    rw [(lead _ o3).2.2.2] at e
    obtain rfl : D = B (3 * m) := (sound hc).coherent.1 (g.honest hD) (lead _ o3).2.1 e
    have s0 : (B 0).slot = n + 1 := (lead 0 hT.first).2.2.1
    have s3 : (B (3 * m)).slot = n + 3 * m + 1 := (lead _ o3).2.2.1
    obtain ⟨hA, anc, final⟩ := g.isStore.window (sound hc) (P := B) ⟨hT.first, hT.served⟩ hD (fun j hj => (lead j hj).2.1) le (fun j hj => by rw [(lead j hj).2.2.1, s0]; omega) fun i hi j hj h => by
      have := up i hi j hj h
      rwa [(lead i hi).2.2.2, (lead j hj).2.2.2] at this
    refine ⟨v₀, _, R.honestEndCut, B 0, hA, B (3 * m), hD, ⟨o, _, _, _, (lead 0 hT.first).1, (lead 0 hT.first).2.2⟩, ⟨o, _, _, _, (lead _ o3).1, (lead _ o3).2.2⟩, anc, by omega, final, ?_, ?_, ?_, fun v hv => ?_⟩
    · rw [et, s0]; exact c1
    · rw [et, s0]
      have : (2 : Time) * (4 * r.1.ΔAC) ≤ ((3 * m : Nat) : Time) * (4 * r.1.ΔAC) := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ 3 * m)) (by linarith)
      linarith
    · rw [et, s3, e3]
      linarith
    · obtain ⟨R', hR'⟩ := hin v hv
      have hF := (Goldilocks.Store.cache_invariants _ _ _ _ (reachable_atCut (r := r) v (((epbsSystem ep V).trace r).endCut t'))).1
      have := (key v _ hR').trans (reads_later hc R' hend).2.2
      rw [(lead 0 hT.first).2.2.2, open_le] at this
      exact g.isStore.chain_prefix (sound hc) (reads_later hc R' hend).1.isStore hA hF this
  · rw [el] at hh
    obtain ⟨s₀, L⟩ := start (by linarith)
    obtain ⟨o, a, ⟨ha₀, ha₁, ha₂⟩, -, -, -, line⟩ := ripe hc hQ L
    rintro u k A u' k' B hu hu' hA hB ⟨_, n, p, Q, q1, hs, hQ⟩ ⟨_, n', p', Q', q1', hs', hQ'⟩ hheal hlt hlast
    rw [et, hs] at hheal
    rw [et, hs'] at hlast
    have ha : a ≤ n := by
      have : 4 * a + 6 ≤ 4 * (n + 1) := by
        by_contra hn
        exact absurd ((eh ▸ ha₂).trans hheal) (not_le.2 (time_lt (by omega)))
      omega
    have le := line n ha n' (by omega) (by linarith [time_mono (r := r) (show 4 * n' + 2 ≤ 4 * (n' + 1) by omega)]) _ _ _ _ q1 q1'
    rw [hQ, hQ', open_le] at le
    have good : ∀ {u k}, EpbsGoldilocks.HonestCut r u k → Good (r := r) (r.2.cutTime k) (cutAt r u k) := fun hi =>
      good_atCut hc.exec hi.1 (cutTime_pos hc.exec hi.1) (fun j hj => cutTime_up hc.exec (i := j + 1) hj hi.1) hi.2
    exact (good hu).isStore.chain_prefix (sound hc) (good hu').isStore hA hB le

end Consensus.Layers.Slots.EpbsRun

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Slots.EpbsRun.leadersFinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.EpbsRun.leadersFinal
end
