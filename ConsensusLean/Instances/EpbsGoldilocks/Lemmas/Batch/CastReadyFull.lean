module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStepFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Lemmas.Model.Laws

/-! # Cast readiness for a block stored before the freeze

The readiness of the line of `⟨b, i⟩` at an honest cast (`CastReady`) from cut facts of the voter
before the cast's freeze: `b` stored, and for `i = FULL` also `b`'s payload ready. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The line of a block stored before the freeze is ready at a later cast.** Let `v` emit a HEAD
`a` with the tally `q` at event `j`, with `b` of an earlier slot (two slots earlier for a resolved
`i`) stored at a cut `k ≤ j` before the cast's freeze `ts(a.slot - 1) + 3Δ`, and for `i = FULL`
with `b`'s payload ready at such a cut. Then the line of `⟨b, i⟩` is ready at every store and state
the cast can have read. Every FULL node of the line has a binding envelope and a sample received
before the freeze; it is at least two slots old, so the fresh gate asks nothing of it. -/
theorem castReady_of_early_cut (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {b : Beacon (Fintype.card V)}
    {i : Status} (hlt : b.slot < a.slot) (hi : i ≠ .pending → b.slot + 1 < a.slot)
    {k : Nat} (hkj : k ≤ j) (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hkt : r.2.cutTime k < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC)
    (hTop : i = .full → ∃ m ≤ j, r.2.cutTime m < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧
      ReadyPayload b (Reads.atCut r v m).node.ac.holds (Reads.atCut r v m).node.ac.sampled id)
    {st : Goldilocks.Store (params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    {A : State (Fintype.card V)} (hR : CastRead r v j q st A) :
    CastReady (params (Reads.atCut r v j)) st A q.time b i := by
  let sp := params (Reads.atCut r v j)
  let d := freeze sp (sp.slot q.time)
  obtain ⟨hslot, hfreeze, hdl⟩ := cast_times hv hq ha (by omega)
  have hjl := (head_cast_sends hv hq ha).1.2.1
  have hkt' : r.2.cutTime k < d := hkt.trans_eq hfreeze.symm
  have hroot := AC.erase_injOn hR.reachable
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ st hR.reachable).2.1.1
  have entry {B : Beacon _} (hB : B ∈ (Reads.atCut r v k).node.fg.tree) :
      ∃ u < d, (eraseBlock B, u) ∈ A.blocks := by
    obtain ⟨u, hut, hu⟩ := block_entry_of_early_cut hv hjl hkj hB
    refine ⟨u, hut.trans_lt hkt', (hR.blocks _ hu).elim id fun h => ?_⟩
    rwa [blocks_erased hv v j _ hu] at h
  -- a FULL node of the line: its block is old and stored, its payload received before the freeze
  have full (B : Beacon _) (hB : B ∈ (eraseFrame st.toFrame).tree)
      (hp : Extends (eraseFrame st.toFrame) ⟨B.root, .full⟩ ⟨b.root, i⟩) :
      B.slot + 1 < a.slot ∧ (∃ D ∈ (Reads.atCut r v k).node.fg.tree, eraseBlock D = B) ∧
        ∃ (P : Envelope _) (u τ : Time), P.Binds B id ∧ (P, u) ∈ A.envelopes ∧ u < d ∧
          (⟨P.slot, P.root, P.payload⟩, τ) ∈ A.observations ∧ τ < d := by
    rcases AC.extends_status_cases hp with he | hp
    · obtain ⟨hr, rfl⟩ := (Node.mk.injEq ..).mp he
      obtain ⟨D, hD, rfl⟩ := hB
      obtain rfl : D = b := hinj hD.1 (hR.lower (fg_blocks_mono hv v hkj hbk)) hr
      obtain ⟨m, hmj, hmt, P, ⟨u, hu⟩, hP, τ, hτ⟩ := hTop rfl
      have hml : m ≤ r.2.events.length := by omega
      have hmt' : r.2.cutTime m < d := hmt.trans_eq hfreeze.symm
      obtain ⟨n, hn, hnu, -⟩ := envelope_receipt_cut r.2 hv v hml hu
      have hum : u ≤ r.2.cutTime m := hnu.symm.trans_le
        (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono n m hn hml)
      exact ⟨hi nofun, ⟨D, hbk, rfl⟩, P, u, τ, hP,
        hR.envelopes _ (envelope_mono r.2 hv v hmj hjl.le hu), hum.trans_lt hmt',
        hR.observations _ (samples_mono r.2 v hmj hτ),
        (sample_time_le_cut r.2 hv v hml hτ).trans_lt hmt'⟩
    · obtain ⟨hBs, hD, P, u, τ, hP, hu, hut, hτ, hτt⟩ := full_line_observations hv hjl hkj hq hbk
        hR.envelopes hR.observations (hR.frame.symm ▸ hB) (hR.frame.symm ▸ hp)
      exact ⟨by omega, hD, P, u, τ, hP, hu, hut.trans_lt hkt', hτ, hτt.trans_lt hkt'⟩
  refine ⟨fun B hB hFB hBb => ?_, fun B hB hp => ?_, fun B hB hp => ?_⟩
  · exact cast_pending_stamp_of_early_cut hv hjl hkj
      (anc_stored hv v (show k ≤ j + 1 by omega) hbk (hBb.mono hR.upper)) hkt' hR.blocks
  · obtain ⟨hBs, ⟨D, hD, rfl⟩, P, u, τ, hP, hu, hut, hτ, -⟩ := full B hB hp
    obtain ⟨w, hw, hDb⟩ := entry hD
    refine ⟨⟨P, ⟨u, hu⟩, hP, τ, hτ⟩, ?_, fun C hC hCs hEq => ?_⟩
    · simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
      exact ⟨stamp_lt_of_entry hDb rfl hw,
        stamp_lt_of_entry hu ⟨eraseBlock D, w, hDb, rfl, hP⟩ hut⟩
    · rw [hroot hC hB (congrArg Node.root hEq).symm, hslot] at hCs
      omega
  · obtain ⟨-, -, P, u, τ, hP, hu, -, hτ, ht⟩ := full B hB hp
    exact ⟨P, ⟨u, hu⟩, hP, τ, ht.trans hdl, hτ⟩

end Consensus.EpbsGoldilocks

end
