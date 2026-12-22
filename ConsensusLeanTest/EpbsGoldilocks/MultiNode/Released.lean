module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Valid
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Avail

@[expose] public section

/-! # The two-node run: released envelopes and stamps

`avail2` is the payloads of honestly released envelopes. `k1` releases its envelope binding `B2`
at time `4` (`avail2_B2`), and every honestly released envelope binds `B2`'s root from time `4`
(`released_envelope`). Every stamp a node holds is of an available payload, at the cut time and
at its receipt time (`samples_available`, `sampleSound2`). -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit Model

/-- The availability of the witness: payloads of honestly released envelopes. -/
noncomputable abbrev avail2 : PayloadId → Time → Prop := releasedAvail R2

theorem itemOK2 : ItemOK bid1 it2 := (chain0 restC).2.2.2.1

theorem honest2 (v : V2) (t : Time) : R2.2.point.HonestAt v t := by
  change v ∉ (∅ : Finset V2)
  exact Finset.notMem_empty v

theorem key_k1 : R2.2.key k1 = 1 := rfl

/-- `k1`'s envelope, released at the delivery of `oItem` (time `4`), makes `B2`'s payload
available from `4`. -/
theorem avail2_B2 : ∀ t, 4 ≤ t → avail2 (payloadId B2) t := by
  intro t ht
  have hm : Obj.msg oEnv = .data (.ac (.envelope P2env)) := rfl
  refine ⟨1, B2, P2env, oEnvE, 4, ht, honest2 1 4, key_k1, P2env_binds itemOK2 bid1_builder,
    ⟨11, Or.inr ⟨oItemE, e11 restC⟩, oEnv_released⟩, hm, rfl, rfl⟩

/-! ## Times -/

theorem event_time_ge4 {i : Nat} {e : Event V2 P2.Object} (he : run2.events[i]? = some e)
    (hi : 9 ≤ i) : 4 ≤ e.time := by
  have hl := events_lt he
  rcases (by omega : i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e9 restC] at he; cases he; decide
  · rw [e10 restC] at he; cases he; decide
  · rw [e11 restC] at he; cases he; decide
  · rw [e12] at he; cases he; decide
  · rw [e13] at he; cases he; decide
  · rw [e14] at he; cases he; decide
  · rw [e15] at he; cases he; decide

theorem cutTime_succ {k : Nat} {e : Event V2 P2.Object} (he : run2.events[k]? = some e) :
    run2.cutTime (k + 1) = e.time := by
  simp [Run.cutTime, he]

theorem cutTime_ge4 {i : Nat} (h : 10 ≤ i) (hi : i ≤ 16) : 4 ≤ run2.cutTime i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hk : k < run2.events.length := by
    rw [run2_events, evC_length]; omega
  obtain ⟨e, he⟩ : ∃ e, run2.events[k]? = some e := ⟨_, List.getElem?_eq_getElem hk⟩
  rw [cutTime_succ he]
  exact event_time_ge4 he (by omega)

/-- Every sample a node holds at a cut is of a payload available at that cut's time. -/
theorem samples_available (v : V2) (i : Nat) (hi : i ≤ 16) :
    ∀ e ∈ Reads.samples (Reads.atCut R2 v i).node.ac, avail2 e.1 (R2.2.cutTime i) := by
  obtain ⟨ph, T, R, h, hph⟩ := inv_cut i hi v
  intro e he
  obtain ⟨h1, h2, -⟩ := h.obs e he
  rw [h2]
  exact avail2_B2 _ (cutTime_ge4 (hph h1) hi)

/-- Every sample a node holds at a cut is of a payload available at its receipt time. -/
theorem samples_sound (v : V2) (i : Nat) (hi : i ≤ 16) :
    ∀ b τ, (b, τ) ∈ Reads.samples (Reads.atCut R2 v i).node.ac → avail2 b τ := by
  obtain ⟨ph, T, R, h, -⟩ := inv_cut i hi v
  intro b τ he
  obtain ⟨-, h2, h3⟩ := h.obs _ he
  change b = payloadId B2 at h2
  rw [h2]
  exact avail2_B2 _ h3

/-! ## Released envelopes -/

/-- Every honestly released envelope binds `B2`'s root, from time `4`. -/
theorem released_envelope {b : PayloadId} {t : Time} (h : avail2 b t) :
    ∃ P : Envelope pub2.n, b = ⟨P.slot, P.root, P.payload⟩ ∧ P.root = B2.root ∧ 4 ≤ t := by
  obtain ⟨v, B, P, o, τ, hτ, -, -, hb, ⟨i, hs, ho⟩, hm, -, rfl⟩ := h
  obtain ⟨e, he, -, het⟩ := hs.exists_event
  have hi := events_lt he
  have hg := (released_good i hi o ho).self
  rw [hm] at hg
  obtain ⟨hph, hr⟩ := hg.2.1 P rfl
  have h9 : 9 ≤ i := of_decide_eq_true hph
  exact ⟨P, payloadId_of_binds hb, hr.2.2.1, (het ▸ event_time_ge4 he h9).trans hτ⟩

theorem atCut_final (v : V2) :
    Reads.atCut R2 v R2.2.events.length = (run2.stateBefore 16 v).st := by
  change (run2.stateBefore run2.events.length v).st = _
  rw [run2_events]
  rw [evC_length]

theorem sampleSound2 : SampleSound R2 avail2 := by
  intro v i hi _
  change i ≤ run2.events.length at hi
  rw [run2_events] at hi
  rw [evC_length] at hi
  exact samples_sound v i hi

end Consensus.EpbsGoldilocks.MultiNode
