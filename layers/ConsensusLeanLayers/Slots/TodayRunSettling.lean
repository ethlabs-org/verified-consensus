module
public import ConsensusLeanLayers.Slots.TodayRunQuorum
public import ConsensusLeanLayers.Slots.ChainFinalized
public import ConsensusLeanLayers.Check.TodayCallsPairs
public import ConsensusLeanLayers.Slots.TodayRunSigns
import ConsensusLeanLayers.Slots.NamesMoves
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunMoves
import ConsensusLeanLayers.Slots.TodayRunSeen
import ConsensusLeanLayers.Slots.StorePairs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLeanLayers.Slots.TodayRunCatchUp

public section

/-! # What the renewal in time asks of today's engine

`Before.stayed`, `Settling.finalized`, `Settling.counted`, `Settling.pairs` and `Settling.agree`
for the run of nodes. None of them uses today's recovery proof. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool} [Ordered S rho hn]

/-- **What a chain has finalized, one of its blocks has justified.** -/
theorem finalized (hc : Faithful S rho on) (b : Name S rho hn) (p : Nat × Name S rho hn) (h : (text S rho hn).record.final b = some p) :
    ∃ a ≤ b, (text S rho hn).justified a = some p :=
  (Reading.stepped (sound hc) (slot := slotOf S rho hn) (ite_eq_left rfl) fun _ hA h => slotOf_eq hc hA h).finalized Reading.readsStates b p h

/-- **Who is up in a healthy run was up since the network is good**: nobody honest sleeps. -/
theorem stays {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst W till : Time} {s₀ : Nat} (hc : Faithful S rho on) (h : ServiceRun S rho A X gst s₀ W till) {i d s e : Nat} (hi : s₀ ≤ i) (he : 2 ≤ e) (ht : 4 * i + d ≤ 4 * s + e) (hd' : time E (4 * i + d) ≤ till) :
    ∀ v ∈ (healthyRun S rho hn A W on).upTo s e, v ∈ (healthyRun S rho hn A W on).upTo i d := by
  intro v hv
  have hΔ := E.ΔAC_pos
  obtain ⟨hv, -, hz⟩ := hv.1 (4 * s + e) (by omega) le_rfl
  have hd : time E (4 * i + d) ≤ time E (4 * s + e) := time_le ht
  have awake : ∀ {t : Time}, max gst 0 ≤ t → t ≤ time E (4 * i + d) → rho.point.HonestAt v t ∧ E.awake v t = true := fun h1 h2 =>
    ⟨fun hf => hv (rho.point.faultyAt_mono (h2.trans hd) hf), h.service.awake _ _ h1 (h2.trans hd') fun hf => hv (rho.point.faultyAt_mono (h2.trans hd) hf)⟩
  have ready : ∀ {n}, 4 * s₀ ≤ n → max gst 0 ≤ time E n := fun hn => by
    have h1 : max gst 0 + catchUp rho + 1 ≤ time E (4 * s₀) := h.ready
    have c12 := catchUp_ge (rho := rho)
    push_cast at h1
    linarith [time_le (E := E) hn]
  refine (upTo_eq _ W 0 hc (hd.trans hz)).ge ?_
  exact ⟨(awake (ready (by omega)) le_rfl).1, fun t h3 h4 => (awake ((ready (by omega : 4 * s₀ ≤ 4 * i + 0)).trans h3) h4).2⟩

/-- **Who is up 2 delays into a slot or later was up until the count of the slot before.** -/
theorem counted {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst W till : Time} {s₀ : Nat} (hc : Faithful S rho on) (h : ServiceRun S rho A X gst s₀ W till) (i : Nat) (hi : s₀ ≤ i) {d : Nat} (hd : 2 ≤ d) (hz : time E (4 * i + 6) ≤ till) :
    ∀ v ∈ (healthyRun S rho hn A W on).upTo (i + 1) d, v ∈ (healthyRun S rho hn A W on).upTo i 6 := stays hc h hi hd (by omega) hz

/-- **`Before.stayed`**: who is up 4 delays into a slot was up for every vote before. -/
theorem stayed {A : HealthyAssumptions S} {X : (healthyAdvert A).Idx} {gst W till : Time} {s₀ : Nat} (hc : Faithful S rho on) (h : ServiceRun S rho A X gst s₀ W till) (s : Nat) :
    ∀ v ∈ (healthyRun S rho hn A W on).upTo s 4, ∀ i, s₀ ≤ i → i < s → time E (4 * i + 5) ≤ till → v ∈ (healthyRun S rho hn A W on).upTo i 5 := fun v hv _ hi hs hz => stays hc h hi (by omega) (by omega) hz v hv

/-- **Nodes go by the newest pair** that they know of, when they act and when they sign. -/
theorem pairs (hc : Faithful S rho on) (c W η : Time) (G D : Nat) (v : V) (t : Nat) : TodayCalls.Paired (text S rho hn) ((run S rho hn c W η on).knows v t) ∧ TodayCalls.Paired (text S rho hn) ((gadget S rho hn c W η G D on).knows v t) := by
  have e : (Reading.chain (⊥ : Name S rho hn)).hj = 0 := congrArg FG.ChainState.hj (Reading.chain_genesis (x := reading S rho hn) (sound hc))
  have h0 : (text S rho hn).justified ⊥ = none := ite_eq_right (by rw [e]; exact lt_irrefl 0)
  have h := TodayCalls.paired (P := protocol S rho hn c W η on) h0 (run S rho hn c W η on) v t
  refine ⟨h.1, ?_⟩
  unfold gadget
  dsimp only
  split
  · next hK =>
    obtain ⟨-, -, i, -, -, e, -⟩ := hK.choose_spec
    rw [e]
    exact h.2 i
  · exact h.1

omit [Ordered S rho hn] in
/-- **An honest validator signs no slashable pair**, on any two blocks that nodes had while they were honest. -/
theorem sign_safe (hc : Faithful S rho on) {A B : Blk (params (E := E) S hn)} (hA : A ∈ held S rho hn) (hB : B ∈ held S rho hn) {a b : FG.Att (Fintype.card V)}
    (ha : a ∈ A.fgPayload) (hb : b ∈ B.fgPayload) (hh : rho.key a.val ∉ rho.faultyAt rho.horizon) : ¬ FG.slashable a b := by
  obtain ⟨y, i, t, h0, hle, hy, hA⟩ := hA
  obtain ⟨y', i', t', h0', hle', hy', hB⟩ := hB
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  refine Goldilocks.Growing.LocalRun.held_atts_safe_at hrun.toLocalRun h0 hle hy h0' hle' hy' ((le_max_left t t').trans (le_max_left _ rho.horizon))
    ((le_max_right t t').trans (le_max_left _ rho.horizon)) a b ⟨A, hA, ha⟩ ⟨B, hB, hb⟩ ?_
  rw [mem_honestKeysAt_iff, min_eq_right (le_max_right _ _)]
  exact hh

end Consensus.Layers.Slots.TodayRun
end
