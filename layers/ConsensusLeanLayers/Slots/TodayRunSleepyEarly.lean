module
public import ConsensusLeanLayers.Slots.TodayRunShownEarly
public import ConsensusLeanLayers.Slots.TodayRunSleepyProof
import ConsensusLeanLayers.Check.Backed
import ConsensusLeanLayers.Check.NodesPaper
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayBlocks
import ConsensusLeanLayers.Slots.TodayProof
import ConsensusLeanLayers.Slots.TodayRunAssumed
import ConsensusLeanLayers.Slots.TodayRunBacked
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunFew
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunHealthySlots
import ConsensusLeanLayers.Slots.TodayRunVote
import ConsensusLeanLayers.Slots.TodayVoting
import ConsensusLean.Lemmas.Problem.SleepyIn
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The sleepy guarantees with optimistic confirmation: the proof

As `TodayRunSleepyProof`, with what `TodayRunShownEarly` says of one and of two reads. The number of
others is bounded in every slot by today's condition on committees (`few_reached`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain Optimistic.Link

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V}

/-- **A sleepy run gives its outputs from its start.** -/
theorem sleepy_early (hc : Faithful S rho true) (hF : NoneAlone S rho hn)
    (h : Sleepy (goldilocksSleepyAdvert S) rho) :
    ∃ _ : Ordered S rho hn, let c := delays rho (goldilocksSleepyAdvert S).params.catchUp
      Early S rho hn c (5 * E.ΔAC) 0 S.k 0 0 0 := by
  have hΔ := E.ΔAC_pos
  obtain ⟨hs, -, hK⟩ := h
  have o := ordered (hn := hn) hc
  have hW : 4 * E.ΔAC ≤ 5 * E.ΔAC := by linarith
  obtain ⟨h1, h2, h3⟩ := owed (c := delays rho (goldilocksSleepyAdvert S).params.catchUp)
    (W := 5 * E.ΔAC) (η := 0) hc (by linarith) (by linarith [catch_up (rho := rho)])
  rw [watched_eq] at hK
  have few := fun s => few_reached (hn := hn) hc hW (.inl le_rfl) hK (someone (hn := hn) hc _ _ _) s
    (time_nonneg _)
  refine ⟨o, early_start hc (textValid hc) (engineFollows hc hW (.inl le_rfl)) (assumed hc hW)
    (nodesBacked hc hF hW) few fun s hz => ?_⟩
  · exact (goodReadWith _ _ _ hc s hz).2.2 (World.sleepyGood
      (w := today S rho _ (5 * E.ΔAC) 0) (1 / 2) le_rfl le_rfl
        (by change 0 ≤ 5 * E.ΔAC; linarith) h1 h2 h3 hs hK s hz
          (Finset.card_pos.1 (someone (hn := hn) hc _ _ _ s)))

/-- **Users who are ready read blocks on one chain in a sleepy run**, and never go back. -/
theorem sleepyBlocks_early (hc : Faithful S rho true) (hF : ∀ hn, NoneAlone S rho hn)
    (h : Sleepy (goldilocksSleepyAdvert S) rho) : (chainTrace rho).ReadySafe
      (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed 0 := by
  have safe : ∀ _ : V, (chainTrace rho).ReadySafe
      (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed 0 := fun v => by
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    obtain ⟨o, H⟩ := sleepy_early (hn := hn) hc (hF hn) h
    exact H.steady.blocksSafe catch_up (.inl rfl)
  exact ⟨fun u => (safe u).1 u, fun v => (safe v).2 v⟩

/-- **Transactions get in in a sleepy run.** -/
theorem sleepyLive_early {cap : Capability} {X : ℕ+} (hcap : cap ≠ .final)
    (hc : Faithful S rho true) (hF : ∀ hn, NoneAlone S rho hn)
    (h : Sleepy (goldilocksSleepyAdvert S) rho)
    (hled : LedOn (shapeLeaders S) (goldilocksSleepyAdvert S) rho cap X 0 rho.horizon) :
    (reads rho).TxLive (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed 0
      (delays rho ((goldilocksSleepyAdvert S).params.latency cap X)) := by
  intro x t t' hx ht hz v hv
  have latency : (goldilocksSleepyAdvert S).params.latency cap X = 4 * (X : Nat) + 6 := by
    cases cap with
    | final => exact absurd rfl hcap
    | _ => rfl
  rw [latency] at ht
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  obtain ⟨o, H⟩ := sleepy_early (hn := hn) hc (hF hn) h
  exact H.served.txLive (brings hc H.valid h.1 (time_nonneg _)
    hled (time_nonneg _) le_rfl)
      catch_up (by unfold time; simp) x t t' hx ht hz v hv

/-- **What a ready user read before an outage stays.** -/
theorem persists_early {T b₀ b₁ : Time} (hc : Faithful S rho true)
    (hF : ∀ hn, NoneAlone S rho hn) (h : Outage (goldilocksSleepyAdvert S) rho T b₀ b₁) :
    (reads rho).ProtectedReadyFrom (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed
      .confirmed T (b₁ + delays rho (goldilocksSleepyAdvert S).params.recovery) := by
  intro v hv t ht hz w hw
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have hΔ := E.ΔAC_pos
  have hk := S.two_le_k
  obtain ⟨⟨h0, hT, h01, hb⟩, hnet, -, hK⟩ := h
  change T + ((4 * S.k + 6 : Nat) : Time) * E.ΔAC ≤ b₀ at hT
  change b₁ + ((9 : Nat) : Time) * E.ΔAC ≤ t at ht
  change t ≤ rho.horizon at hz
  push_cast at ht
  -- what the user is shown at time `T`
  have hTt : T ≤ t := by
    have := Int.mul_nonneg (Int.natCast_nonneg (4 * S.k + 6)) hΔ.le
    linarith
  have hcu : 0 ≤ delays rho (goldilocksSleepyAdvert S).params.catchUp :=
    Int.mul_nonneg (Int.natCast_nonneg _) hΔ.le
  have hIT : (Consensus.reads rho).endCut T ≤ rho.events.length := Nat.findGreatest_le _
  have hIt : (Consensus.reads rho).endCut t ≤ rho.events.length := Nat.findGreatest_le _
  have hhT : rho.point.HonestAt v (rho.cutTime ((Consensus.reads rho).endCut T)) :=
    fun hf => hv.1 (rho.point.faultyAt_mono (cutTime_endCut_le S rho h0) hf)
  have hht : rho.point.HonestAt w (rho.cutTime ((Consensus.reads rho).endCut t)) :=
    fun hf => hw.1 (rho.point.faultyAt_mono (cutTime_endCut_le S rho (h0.trans hTt)) hf)
  let η := delays rho (goldilocksSleepyAdvert S).params.η
  let c := max (delays rho (goldilocksSleepyAdvert S).params.catchUp) (η - 1)
  have hη : η = ((8 * S.k + 6 : Nat) : Time) * E.ΔAC := rfl
  have hη2 : 22 * E.ΔAC ≤ η := by
    rw [hη]
    exact Int.mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 22 ≤ 8 * S.k + 6)) hΔ.le
  have o := ordered (hn := hn) hc
  have hV := textValid (hn := hn) hc
  have hW : 4 * E.ΔAC ≤ 5 * E.ΔAC := by linarith
  have hη' : η ≤ 0 ∨ 2 * E.ΔAC ≤ η := .inr (by linarith)
  have hf := engineFollows (hn := hn) (c := c) hc hW hη'
  have ha := assumed (hn := hn) (c := c) (η := η) hc hW
  refine read_mono (hn := hn) hc hIT hIt hhT hht ?_
  rcases lt_or_ge T (time E 4) with h4 | h4
  · rw [show (⟨(outputAt S rho hn v ((Consensus.reads rho).endCut T)).root⟩ : Name S rho hn) = ⊥
      from Name.ext (early_root hc hIT hhT ((cutTime_endCut_le S rho h0).trans_lt h4))]
    exact bot_le
  rw [outputAt_end hc h0 hcu (hTt.trans hz) hv, outputAt_end hc (h0.trans hTt) hcu hz hw]
  obtain ⟨h1, h2, h3⟩ := owed (c := c) (W := 5 * E.ΔAC) (η := η) hc (by linarith)
    ((by linarith [catch_up (rho := rho)] : _ ≤ _).trans (le_max_left _ _))
  -- the steps in which the two users ask
  obtain ⟨T₀, hT₀⟩ := exists_within (E := E) h0
  have h5 := time_lt (h4.trans_lt hT₀.2)
  obtain ⟨T₀, rfl⟩ : ∃ q, T₀ = q + 1 := ⟨T₀ - 1, by omega⟩
  obtain ⟨i₀, R₀⟩ := asks_end (hn := hn) hc c (5 * E.ΔAC) η (by omega)
    (time_step (E := E) T₀ ▸ hT₀.1) hT₀.2 hv catch_up (hTt.trans hz)
  have hb₀ : time E (T₀ + (4 * S.k + 6)) ≤ b₀ := by
    refine le_trans ?_ hT
    have := time_step (E := E) T₀ ▸ hT₀.1
    unfold time at this ⊢
    push_cast at this ⊢
    linarith
  obtain ⟨m, e, m1, m2, e1, hme, hek, e2⟩ := outage_slots hk ((time_le (by omega)).trans hb₀) h01 hb
  have h6 := time_lt (hb₀.trans_lt m2)
  obtain ⟨T₁, hT₁⟩ := exists_within (E := E) (h0.trans hTt)
  have h7 := time_lt ((e2.trans ht).trans_lt hT₁.2)
  obtain ⟨T₁, rfl⟩ : ∃ q, T₁ = q + 1 := ⟨T₁ - 1, by omega⟩
  have hT₁' : time E T₁ ≤ t := time_step (E := E) T₁ ▸ hT₁.1
  obtain ⟨i₁, R₁⟩ := asks_end (hn := hn) hc c (5 * E.ΔAC) η (by omega) hT₁' hT₁.2 hw catch_up hz
  have reach : ∀ q ≤ T₁, time E q ≤ rho.horizon := fun q hq => ((time_le hq).trans hT₁').trans hz
  -- the outage of the network is one of the chain
  have hη0 : 0 < η := by linarith
  have committee : ∀ δ, 0 ≤ δ → δ ≤ η → rho.point.SleepyIn
      (fun t => Today.watched S rho (max 0 (t - δ))) (1 / 2) η c (5 * E.ΔAC) 0 rho.horizon := by
    have := hK
    rw [watched_eq] at this
    exact this
  have hsome := fun s => Finset.card_pos.1 (someone (hn := hn) hc c (5 * E.ΔAC) η s)
  obtain ⟨O, -⟩ := World.outageMapped (w := today S rho c (5 * E.ΔAC) η) S.k S.k (1 / 2) b₀ b₁
    le_rfl hη0 (by change 0 ≤ 5 * E.ΔAC; linarith) h1 h2 h3 hnet committee (fun s _ => hsome s) (by
      refine le_trans ?_ (le_max_right _ _)
      have : ((4 * (S.k + S.k) + 2 : Nat) : Time) * E.ΔAC + 1 ≤ η := by
        have : ((4 * (S.k + S.k) + 2 : Nat) : Time) * E.ΔAC + E.ΔAC ≤ η := by
          rw [hη, ← add_one_mul]
          exact Int.mul_le_mul_of_nonneg_right (by push_cast; linarith) hΔ.le
        linarith [Int.add_one_le_iff.2 hΔ]
      change ((4 * (S.k + S.k) + 2 : Nat) : Time) * E.ΔAC ≤ η - 1
      linarith) m e hk hme hek m1 e1
  have good : ∀ i, 4 * i + 2 ≤ T₁ → i < m ∨ e ≤ i →
      (outcomeOf true (run S rho hn c (5 * E.ΔAC) η true)).good i :=
    fun i hi h => (goodReadWith c (5 * E.ΔAC) η hc i (reach _ hi)).2.2
      (h.elim (fun h => O.before i h (reach _ hi)) fun h => O.after i h (reach _ hi))
  have O' : (Oc (trimmed S rho hn c (5 * E.ΔAC) η)).Outage S.k S.k m e :=
    { before := fun i hi => trim_good (good i (by omega) (.inl hi))
      last := trim_onTime ((goodReadWith c (5 * E.ΔAC) η hc m (reach _ (by omega))).2.1
        (O.last (reach _ (by omega))))
      short := O.short
      binds := O.binds
      stayed := fun s h8 h9 x hx i h10 h11 h12 => .inl
        (((goodReadWith c (5 * E.ΔAC) η hc i (reach _ (by omega))).1 6 le_rfl
          (reach _ (by omega))).ge (O.stayed s h8 h9 (reach _ (by omega)) x hx i h10 h11 h12)) }
  have few := fun s => few_reached (hn := hn) (c := c) (W := 5 * E.ΔAC) (η := η) hc (by linarith)
    (.inr (by linarith)) (fun u u1 u2 => by
      have := committee 0 le_rfl hη0.le u u1 u2
      dsimp only at this
      rwa [sub_zero, max_eq_right u1] at this) (someone (hn := hn) hc _ _ _) s (time_nonneg _)
  have hq := trim_backed (nodesBacked (c := c) (W := 5 * E.ΔAC) (η := η) hc (hF hn) hW)
  have k2 := (params (E := E) S hn).two_le_k
  have c2 := (params (E := E) S hn).two_le_c
  have D := sure_start k2 c2 hV (trim_follows hf) (trim_assumed ha) hq fun s _ => few s
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  have runs := (Optimistic.quickNodesRun _ _ _ _ _ _ (trimmed S rho hn c (5 * E.ΔAC) η) _ _ _
    k2 c2 hV
    (trim_follows hf) (trim_assumed ha) hq).1
  exact (R₁.tip_early hc _).2 (D.after_outage runs.toRuns hV O'
    (show T₀ / 4 + 1 + S.k ≤ m by omega) ((R₀.tip_early hc _).1 le_rfl).1
    (show e < (T₁ - 2) / 4 by omega) (fun i h8 h9 =>
      trim_good (good i (by omega) (.inr h8))) R₁.reader_early (R₁.leads_early hc hV))

end Consensus.Layers.Slots.TodayRun
end
