module
public import ConsensusLeanLayers.Slots.TodayRunLedger
public import ConsensusLeanLayers.Slots.TodayRunRecoveryLiveProof
public import ConsensusLeanLayers.Slots.TodayRunShownRead
import ConsensusLeanLayers.Slots.TodayBlocks
import ConsensusLeanLayers.Slots.TodayProof
import ConsensusLeanLayers.Slots.TodayRunSeen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Engine.Reads
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Problem.Facts.Transfer
import ConsensusLean.Lemmas.Shape.Trace
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # From what nodes show to what the certified statement claims of ledgers

`TodayRunShownRead` is about the block that a node shows in one state, and `TodayRunLedger` about
the ledger of this block. Here they give `ReadySafe` and `TxLive`, for every run that is `Sure`.
`ReadySafe` holds of the blocks that users read, and so of the ledgers:

* A user who is ready reads in a state that `Asks` describes, or in the first slot (`read_cases`).
* In the first slot a node shows genesis (`early_root`), so the ledger is empty. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

omit [Fintype V] [DecidableEq V] in
/-- The first slot that starts at time `r` or later. -/
theorem first_slot {r : Time} (h0 : 0 ≤ r) :
    ∃ s, r ≤ time E (4 * s) ∧ time E (4 * s) < r + 4 * E.ΔAC := by
  classical
  have hΔ := E.ΔAC_pos
  have hex : ∃ s, r ≤ time E (4 * s) := by
    refine ⟨r.toNat, ?_⟩
    unfold time
    push_cast
    rw [Int.toNat_of_nonneg h0]
    have := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 hΔ) h0
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero =>
    unfold time
    push_cast
    linarith
  | succ s =>
    have h1 := not_le.1 (Nat.find_min hex (m := s) (by omega))
    unfold time at h1 ⊢
    push_cast at h1 ⊢
    linarith

/-- **What a node shows after event `i`**, by its own clock. -/
private theorem outputAt_tip (hc : Faithful S rho on) {v : V} {i : Nat}
    (hi : i ≤ rho.events.length) :
    (⟨(outputAt S rho hn v i).root⟩ : Name S rho hn) =
      tip S rho hn v (cutMap S rho hn i) (Simulation.stateAt S rho hn v i).now := by
  rw [outputAt_eq, tip_eq hc hi]

/-- For a ready user its clock is right at the end of a time. -/
theorem outputAt_end (hc : Faithful S rho on) {v : V} {τ c' : Time} (h0 : 0 ≤ τ) (hc' : 0 ≤ c')
    (hz : τ ≤ rho.horizon) (hv : rho.point.Ready c' v τ) :
    (⟨(outputAt S rho hn v ((Consensus.reads rho).endCut τ)).root⟩ : Name S rho hn) =
      tip S rho hn v (cutMap S rho hn ((Consensus.reads rho).endCut τ)) τ := by
  have hI : (Consensus.reads rho).endCut τ ≤ rho.events.length := Nat.findGreatest_le _
  have hnow := (Goldilocks.Obligations.Growing.ready_read_cut_at S rho hn
    ⟨hc.valid, hc.signed⟩ hc' h0 hz hv).2.2
  rw [outputAt_tip hc hI, show (Simulation.stateAt S rho hn v
    ((Consensus.reads rho).endCut τ)).now = τ from hnow]

/-- **In the first slot a node shows genesis.** -/
theorem early_root (hc : Faithful S rho on) {v : V} {i : Nat} (hi : i ≤ rho.events.length)
    (hh : rho.point.HonestAt v (rho.cutTime i)) (ht : rho.cutTime i < time E 4) :
    (outputAt S rho hn v i).root = S.genesisRoot := by
  obtain ⟨e, b, z, m⟩ := output_mem (hn := hn) hc hi hh
  rw [e] at m
  have hr := reachable hc z b (mem_honest S rho hh)
  have hF := (AC.acConfirmed_lower (Store.frame_realization _ _ _ _ hr)
    ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).ac
      (Simulation.stateAt S rho hn v i).now).1
  obtain ⟨-, h1, -, hall⟩ := Store.accepted_tree _ _ _ _ hr
  have early : ∀ {s}, time E (4 * s) ≤ rho.cutTime i → s = 0 := fun h => by
    have := time_lt (h.trans_lt ht)
    omega
  have zero : ∀ B ∈ ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.tree,
      B.slot = 0 → B.root = S.genesisRoot := fun B hB h0 => by
    by_contra hne
    have := ((hall B hB).slot_le h1).2 fun h => hne (h ▸ rfl)
    omega
  have hm : outputAt S rho hn v i ∈ ((simTraceAt S rho hn).state (rho.ownKey v)
      (cutMap S rho hn i)).fg.toFrame.tree := by
    rw [outputAt_eq]
    dsimp only
    rw [e]
    exact hF
  rcases stamps hc _ (fun j hj _ => b j hj) _ hm with ⟨h2, h3 | h3⟩ | ⟨j, hj, h3⟩
  · exact h3
  · exact zero _ m (early (etime_le.1 (h3.trans h2)))
  · exact zero _ m (early ((start_le hc h3).trans (b j (by omega))))

/-- **If the blocks that ready users read are safe, so are the ledgers.** -/
theorem readySafe_of_blocks {c t₀ : Time} {g : schema.Id}
    (h : (chainTrace rho).ReadySafe c g t₀) : (Consensus.reads rho).ReadySafe c g t₀ := by
  rw [show Consensus.reads rho = (chainTrace rho).map ledgerOf from ledgerTrace rho]
  exact h.map ledgerOf_prefix

section Reads

variable [Ordered S rho hn] {c W η : Time} {a p : Nat}

/-- **What a ready user reads after event `i`** is the ledger of genesis, or of what the node shows
in a state that `Asks` describes. -/
private theorem read_cases (hc : Faithful S rho on) {t₀ c' : Time} {v : V} {i : Nat}
    (hc' : 11 * E.ΔAC ≤ c') (hp : p = 0 ∨ time E (4 * p + 3) ≤ t₀)
    (hi : (Consensus.reads rho).InCuts t₀ i)
    (hv : rho.point.Ready c' v (rho.cutTime i)) :
    (rho.cutTime i < time E 4 ∧ (⟨(outputAt S rho hn v i).root⟩ : Name S rho hn) = ⊥) ∨
    ∃ t j i', p ≤ j ∧
      Asks S rho hn c W η v (Simulation.stateAt S rho hn v i).now t j (cutMap S rho hn i)
        i' on := by
  rcases lt_or_ge (rho.cutTime i) (time E 4) with h4 | h4
  · exact .inl ⟨h4, Name.ext (early_root hc hi.1 hv.1 h4)⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := by
    cases i with
    | succ n => exact ⟨n, rfl⟩
    | zero =>
      exact absurd (((time_nonneg (E := E) 3).trans_lt (time_lt_succ 3)).trans_le h4)
        (lt_irrefl (0 : Time))
  obtain ⟨T, hT⟩ := exists_within (E := E) ((time_nonneg 4).trans h4)
  have h5 := time_lt (h4.trans_lt hT.2)
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  have hpT : 4 * p + 3 ≤ T := by
    rcases hp with rfl | hp
    · omega
    · have := time_lt ((hp.trans hi.2).trans_lt hT.2)
      omega
  obtain ⟨t, i', h6, -, R⟩ := asks_cut (hn := hn) hc c W η (by omega) hi.1
    (time_step (E := E) T ▸ hT.1) hT.2 hv hc'
  exact .inr ⟨t, _, i', by omega, R⟩

/-- **Ready users read blocks on one chain, and what a user reads never goes back**, from time `t₀`
on. -/
theorem Steady.blocksSafe (H : Steady S rho hn c W η p on) {t₀ c' : Time}
    (hc' : 11 * E.ΔAC ≤ c') (hp : p = 0 ∨ time E (4 * p + 3) ≤ t₀) :
    (chainTrace rho).ReadySafe c' .confirmed t₀ := by
  have hc := H.clean
  constructor
  · intro u v i j hi hj hu hv
    suffices h : OneChain (⟨(outputAt S rho hn u i).root⟩ : Name S rho hn)
        ⟨(outputAt S rho hn v j).root⟩ from
      h.imp (blocks_mono hc hi.1 hj.1 hu.1 hv.1) (blocks_mono hc hj.1 hi.1 hv.1 hu.1)
    rcases read_cases (c := c) (W := W) (η := η) hc hc' hp hi hu with ⟨-, h⟩ | ⟨t, m, i', hm, R⟩
    · exact .inl (h ▸ bot_le)
    rcases read_cases (c := c) (W := W) (η := η) hc hc' hp hj hv with ⟨-, h⟩ | ⟨t', m', j', hm', R'⟩
    · exact .inr (h ▸ bot_le)
    rw [outputAt_tip hc hi.1, outputAt_tip hc hj.1]
    exact H.compatible R hm R' hm'
  · intro v i j hi hij hj hu hv
    refine blocks_mono (hn := hn) hc hi.1 hj.1 hu.1 hv.1 ?_
    rcases read_cases (c := c) (W := W) (η := η) hc hc' hp hi hu with ⟨-, h⟩ | ⟨t, m, i', hm, R⟩
    · exact h ▸ bot_le
    rcases read_cases (c := c) (W := W) (η := η) hc hc' hp hj hv with ⟨h, -⟩ | ⟨t', m', j', hm', R'⟩
    · -- the earlier read is in the first slot too
      rw [show (⟨(outputAt S rho hn v i).root⟩ : Name S rho hn) = ⊥ from
        Name.ext (early_root hc hi.1 hu.1 (lt_of_le_of_lt
          (((Model.sysOf_laws schema (compiled (goldilocks S)) V).trace ⟨E, rho⟩
            ⟨hc.valid, hc.signed⟩).cutTime_mono i j hij hj.1) h))]
      exact bot_le
    rw [outputAt_tip hc hi.1, outputAt_tip hc hj.1]
    exact H.grows R hm (cutMap_mono S rho hn hij) R'

/-- **If leaders bring transactions, every node shows them** once slot `s + X` is over. -/
theorem Served.shows_txs (H : Served S rho hn c W η a on) {X s : Nat}
    (B : Brings S rho hn c W η a X rho.horizon on) (hs : a ≤ s) {v : V} {τ : Time} {t j k i : Nat}
    (R : Asks S rho hn c W η v τ t j k i on) (hj : s + X < j) {x : Tx}
    (hx : rho.point.SubmittedToSome x (time E (4 * s))) :
    HoldsTx S rho hn (tip S rho hn v k τ) x := by
  obtain ⟨n, p, Q, h1, h2, h3, -, h4⟩ := B.next hs
    (((time_le (by have := R.reader.slot; omega)).trans R.low).trans R.reached)
  obtain ⟨a', D, h5, h6⟩ := h4 x hx
  have h7 := H.led R n (by omega) (by omega) p Q h3
  exact ⟨a', D, (show (a' : Name S rho hn) ≤ Q.block from h5).trans h7, h6⟩

/-- **Transactions reach every ready user** within `4 X + 6` delays from time `t₀` on, after the
delay in which a transaction spreads: `4 X` for the leader, and 6 until its slot is counted. -/
theorem Served.txLive (H : Served S rho hn c W η a on) {X : Nat} {t₀ c' : Time}
    (B : Brings S rho hn c W η a X rho.horizon on) (hc' : 11 * E.ΔAC ≤ c')
    (ha : time E (4 * a) ≤ t₀) :
    (Consensus.reads rho).TxLive c' .confirmed t₀ (delays rho (4 * X + 6)) := by
  intro x t t' hx ht hz v hv
  have hc := H.clean
  have hΔ := E.ΔAC_pos
  change max t t₀ + E.ΔAC + ((4 * X + 6 : Nat) : Time) * E.ΔAC ≤ t' at ht
  change t' ≤ rho.horizon at hz
  push_cast at ht
  obtain ⟨n, p, Q, h1, -, h2, h3, -, h4⟩ := B (max t t₀) (ha.trans (le_max_right _ _))
    (by linarith)
  have hlow : time E (4 * (n + 1) + 6) ≤ t' := by
    have e : time E (4 * (n + 1) + 6) = time E (4 * (n + 1)) + 6 * E.ΔAC := by
      unfold time
      push_cast
      ring
    rw [e]
    linarith
  have h0 : 0 ≤ t' := (time_nonneg _).trans hlow
  obtain ⟨T, hT⟩ := exists_within (E := E) h0
  have h7 := time_lt (hlow.trans_lt hT.2)
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  obtain ⟨i, R⟩ := asks_end (hn := hn) hc c W η (by omega) (time_step (E := E) T ▸ hT.1) hT.2 hv
    hc' hz
  obtain ⟨u, τ, b1, b2, b3⟩ := hx
  obtain ⟨a', D, h5, h6⟩ := h4 x ⟨u, τ, b1, b2.trans (le_max_left _ _), b3⟩
  have h8 := H.led R n h1 (by omega) p Q h3
  have hI : (Consensus.reads rho).endCut t' ≤ rho.events.length := Nat.findGreatest_le _
  refine mem_read (hn := hn) hc hI (fun hf => hv.1 (rho.point.faultyAt_mono
    (cutTime_endCut_le S rho h0) hf)) ?_
  rw [outputAt_end hc h0 (by linarith) hz hv]
  exact ⟨a', D, (show (a' : Name S rho hn) ≤ Q.block from h5).trans h8, h6⟩

end Reads

end Consensus.Layers.Slots.TodayRun
end
