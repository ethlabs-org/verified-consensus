module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStepFull
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Cast readiness for a block stored before the freeze

The readiness inputs of `castBallot_above_full_of_viable` at an honest cast of any slot after
`b`, from two cut facts of the voter before the cast's freeze: `b` stored
(`castReady_of_early_cut`, the slot-generic form of `nextCast_ready`, for `CastReady`), and `b`'s
payload ready (`castReadyTop_of_early_cut`, for `CastReadyTop`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The line of a block stored before the freeze is ready at a later cast.** Let `v` emit a
HEAD `a` with the tally `q` at event `j`, with `b` of an earlier slot stored at a cut `k ≤ j`
before the cast's freeze `ts(a.slot - 1) + 3Δ` and below the finalized block of every store the
cast can have read. Then every pre-cast state meets `CastReady` for `b`. -/
theorem castReady_of_early_cut (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {b : Beacon (Fintype.card V)} (hlt : b.slot < a.slot) {k : Nat} (hkj : k ≤ j)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hkt : r.2.cutTime k < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC)
    (hbj : b ∈ (Reads.atCut r v j).node.fg.tree)
    (hbF : ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → st.Anc st.F b) :
    ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → ∀ A : State (Fintype.card V),
      (Reads.atCut r v j).node.ac.heads ⊆ A.heads →
      (∀ e ∈ (Reads.atCut r v j).node.ac.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) →
      WalkInput (Family.params (Reads.atCut r v j)) q false A →
      CastReady (Family.params (Reads.atCut r v j)) st A q.time b := by
  let sp := params (Reads.atCut r v j)
  let d := freeze sp (sp.slot q.time)
  obtain ⟨hslot, hfreeze, hdl⟩ := cast_times hv hq ha (by omega)
  have hjl := (head_cast_sends hv hq ha).1.2.1
  have hkt' : r.2.cutTime k < d := hkt.trans_eq hfreeze.symm
  obtain ⟨st₀, hr, -, hf₀, -⟩ := Family.castStore_in_cut hq ha
  have hroot : Set.InjOn (fun X : Beacon _ => X.root) q.frame.tree := hf₀ ▸ AC.erase_injOn hr
  intro st hf hlo hhi A _ hBlocks hEnv hObs _
  have entry (B : Beacon _) (hB : B ∈ (Reads.atCut r v k).node.fg.tree) :
      ∃ u < d, (eraseBlock B, u) ∈ A.blocks := by
    obtain ⟨u, hut, hu⟩ := block_entry_of_early_cut hv hjl hkj hB
    refine ⟨u, hut.trans_lt hkt', ?_⟩
    rcases hBlocks _ hu with h | h
    · exact h
    · rwa [blocks_erased hv v j _ hu] at h
  have pend (B : Beacon _) (hB : B ∈ (Reads.atCut r v k).node.fg.tree) :
      A.targetStamp ⟨B.root, .pending⟩ < ETime.of d := by
    obtain ⟨u, hu, he⟩ := entry B hB
    simpa [State.targetStamp] using (stamp_lt_of_entry (ok := fun X : Beacon _ => X.root = B.root)
      he rfl hu)
  apply castReady_iff.mpr
  dsimp only
  refine ⟨⟨⟨⟨b, ⟨hlo hbj, hbF st hf hlo hhi⟩, rfl⟩, Or.inl (pend b hbk)⟩, ?_⟩, ?_, ?_⟩
  · intro B hB hFB hBb
    have hBk := anc_stored hv v (show k ≤ j + 1 by omega) hbk (hBb.mono hhi)
    exact ⟨⟨B, ⟨hB, hFB⟩, rfl⟩, Or.inl (pend B hBk)⟩
  · intro B hB hpath
    obtain ⟨hBs, ⟨D, hD, rfl⟩, P, u, τ, hP, hu, hut, hτ, -⟩ :=
      full_line_observations hv hjl hkj hq hbk hEnv hObs (hf.symm ▸ hB) (hf.symm ▸ hpath)
    obtain ⟨w, hw, hDb⟩ := entry D hD
    refine ⟨⟨P, ⟨u, hu⟩, hP, τ, hτ⟩, Or.inl ?_, ?_⟩
    · simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
      exact ⟨stamp_lt_of_entry hDb rfl hw,
        stamp_lt_of_entry hu ⟨eraseBlock D, w, hDb, rfl, hP⟩ (hut.trans_lt hkt')⟩
    · intro C hC hCs hEq
      have hCD := hroot (hf.symm ▸ hC) (hf.symm ▸ hB) (congrArg Node.root hEq).symm
      rw [hCD, hslot] at hCs
      omega
  · intro B hB hpath
    obtain ⟨-, -, P, u, τ, hP, hu, -, hτ, ht⟩ :=
      full_line_observations hv hjl hkj hq hbk hEnv hObs (hf.symm ▸ hB) (hf.symm ▸ hpath)
    exact ⟨P, ⟨u, hu⟩, hP, τ, ht.trans_lt (hkt'.trans hdl), hτ⟩

/-- **`b`'s own FULL checks at a later cast, from an early ready cut.** Let `v` emit a HEAD `a`
with the tally `q` at event `j`, with `b` stored at a cut `k ≤ j` and `b`'s payload ready at a
cut `m ≤ j`, both before the cast's freeze `ts(a.slot - 1) + 3Δ`. Then every pre-cast state
meets `CastReadyTop` for `b`. -/
theorem castReadyTop_of_early_cut (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) (ha0 : 0 < a.slot)
    {b : Beacon (Fintype.card V)} {k m : Nat} (hkj : k ≤ j)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hkt : r.2.cutTime k < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC)
    (hmj : m ≤ j) (hmt : r.2.cutTime m < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC)
    (hR : ReadyPayload b (Reads.atCut r v m).node.ac.holds (Reads.atCut r v m).node.ac.sampled
      id) :
    ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → ∀ A : State (Fintype.card V),
      (Reads.atCut r v j).node.ac.heads ⊆ A.heads →
      (∀ e ∈ (Reads.atCut r v j).node.ac.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) →
      WalkInput (Family.params (Reads.atCut r v j)) q false A →
      CastReadyTop (Family.params (Reads.atCut r v j)) st A q.time b := by
  let sp := params (Reads.atCut r v j)
  let d := freeze sp (sp.slot q.time)
  obtain ⟨-, hfreeze, hdl⟩ := cast_times hv hq ha ha0
  have hjl := (head_cast_sends hv hq ha).1.2.1
  have hkt' : r.2.cutTime k < d := hkt.trans_eq hfreeze.symm
  have hmt' : r.2.cutTime m < d := hmt.trans_eq hfreeze.symm
  have hml : m ≤ r.2.events.length := by omega
  intro st _ _ _ A _ hBlocks hEnv hObs _
  obtain ⟨P, ⟨u, hu⟩, hP, ⟨τ, hτ⟩⟩ := hR
  obtain ⟨i, hi, hiu, -⟩ := envelope_receipt_cut r.2 hv v hml hu
  have hui : u ≤ r.2.cutTime m := by
    have := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i m hi hml
    change r.2.cutTime i ≤ r.2.cutTime m at this
    rw [hiu] at this
    exact this
  have hτm : τ ≤ r.2.cutTime m := sample_time_le_cut r.2 hv v hml hτ
  have huA := hEnv _ (envelope_mono r.2 hv v hmj (by omega) hu)
  have hτA := hObs _ (samples_mono r.2 v hmj hτ)
  obtain ⟨w, hwk, hw⟩ := block_entry_of_early_cut hv hjl hkj hbk
  have hwA : (eraseBlock b, w) ∈ A.blocks := by
    rcases hBlocks _ hw with h | h
    · exact h
    · rwa [blocks_erased hv v j _ hw] at h
  refine castReadyTop_iff.mpr ⟨⟨P, ⟨u, huA⟩, hP, τ, hτA⟩, Or.inl ?_, ⟨P, ⟨u, huA⟩, hP, τ,
    hτm.trans_lt (hmt'.trans hdl), hτA⟩⟩
  simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
  exact ⟨stamp_lt_of_entry hwA rfl (hwk.trans_lt hkt'),
    stamp_lt_of_entry huA ⟨eraseBlock b, w, hwA, rfl, hP⟩ (hui.trans_lt hmt')⟩

end Consensus.EpbsGoldilocks

end
